import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s34749 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 90117) (lf 90117)) (node (lf 125355869642914) (lf 1035947767908483112) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964805) (lf 828743704423596040) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 8191264177221939052564) (lf 7315742765) (lf 7315742765))) (node (node (lf 1138699) (lf 136348770959400) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 8486457137089800208438) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 7674593206973476683784) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 6494019610548032061466) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 7114244107) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 9371981927318366765128) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215052822) (lf 666609717644263436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244303) (lf 828759099599880230) (lf 3244303) (lf 3244303))) (node (node (lf 14698111123) (lf 8486457122796149047324) (lf 14698111123) (lf 14698111123)) (node (lf 140200551833775) (lf 134702523580428) (lf 140200551833775) (lf 140200551833775)) (node (lf 14967054545) (lf 6125012668180596998164) (lf 14967054545) (lf 14967054545)) (node (lf 3309887) (lf 999907975907491910) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 8043600165833586163756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 7010438362724686807048) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773452495) (lf 999881586956828694) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 774698310208405636) (lf 954863185889493046) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702699) (lf 1035927976967716918) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 8191147077034557440008) (lf 16040845519) (lf 16040845519)) (node (lf 136905573990584) (lf 91266444738592) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5704491029) (lf 126453166194790) (lf 5704491029) (lf 5704491029)) (node (lf 136902151184567) (lf 9150621005030519259220) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354006204616) (lf 101164465258508) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277083) (lf 909818391173873702) (lf 3277083) (lf 3277083))) (node (node (lf 990878240020267148) (lf 125354795417628) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 134700241584150) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 855765297221861396) (lf 15504007331) (lf 15504007331)) (lf 3260747))) (node (node (node (lf 2483200005) (lf 864776894657298443) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331913224) (lf 9150539918246993887276) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 972891882211819716) (lf 7674539163777948139528) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1007699) (lf 972878684648833046) (lf 1007699) (lf 1007699))) (node (node (lf 1302667) (lf 1116998269764829248) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681310224) (lf 105560230510656) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295916739) (lf 7969876220142187741192) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 909835981346619424) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100615985488019) (lf 1144000075715117084) (lf 100615985488019) (lf 100615985488019)) (node (lf 104466222563482) (lf 1035953273251348570) (lf 104466222563482) (lf 104466222563482)) (node (lf 999920078253801626) (lf 7453250294686092181516) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227943) (lf 891817192172601406) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 900819985864507432) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692867) (lf 134702925938750) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118798918) (lf 7969732111551181389844) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359063))) (node (node (node (lf 581639) (lf 1116978478823964700) (lf 581639) (lf 581639)) (node (lf 59926403915789) (lf 1144008871808679980) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860392116362) (lf 6272631650169745866760) (lf 119860392116362) (lf 119860392116362)) (node (lf 1108019663920054450) (lf 891795196571336726) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288473609) (lf 1144024265575612488) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 9371900862525073948744) (lf 1466531) (lf 1466531)) (node (lf 119311307415701) (lf 1071931485487693832) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 828755800930730020) (lf 3350935) (lf 3350935))) (node (node (lf 1261056276323024916) (lf 819740901202378780) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 11732417495893667069982) (lf 9372063008604333998182) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1826911) (lf 909804097522712588) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 122058139566174) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 1035937872303685672) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 6124949611188743929864) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 101165002719252) (lf 66527500755017) (lf 66527500755017)) (lf 3359079)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 125355869642884) (lf 15301689384) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874311) (lf 7453151213295266594824) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676909) (lf 936830093333495828) (lf 15906676909) (lf 15906676909))) (node (node (lf 614411) (lf 94567060389932) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 125356540084278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 8781397851398063046664) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 101165405372442) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 125358956036107) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 981901273039814740) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 6051225687487578062860) (lf 5973401685) (lf 5973401685)) (node (lf 3211543) (lf 855785095410728998) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 981870486714236956) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 1103472078591655956) (lf 35738356162593) (lf 35738356162593)) (node (lf 14899970256) (lf 7305604288900155785236) (lf 14899970256) (lf 14899970256)) (node (lf 3473729) (lf 972891875701358672) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 7379562415175108132908) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 7674521149379438624776) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960177) (lf 7231862349700968775702) (lf 16040960177) (lf 16040960177))) (node (node (lf 253969) (lf 1035927976698888203) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 1144014369366818870) (lf 11745452199) (lf 11745452199)) (node (lf 14027448521) (lf 891813890416492552) (lf 14027448521) (lf 14027448521)) (node (lf 1007725) (lf 108863999754272) (lf 1007725) (lf 1007725))) (node (node (lf 117108525670547) (lf 136348770959466) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513974) (lf 125358956036182) (lf 16644513974) (lf 16644513974)) (node (lf 104576584825608357357961242) (lf 972854491231813644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391773) (lf 7453277332776530870314) (lf 3391773) (lf 3391773))) (node (node (lf 990895282651824268) (lf 9371981903129110954012) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 6644359235) (lf 16443179040) (lf 6644359235) (lf 6644359235)) (node (lf 130307497435301) (lf 936830091722489876) (lf 130307497435301) (lf 130307497435301)) (lf 3457357))) (node (node (node (lf 13221568645) (lf 954848891969896476) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 94565114232876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972891882211819656) (lf 738665108095631368) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 679987) (lf 7305766419586253045782) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 954873081225707592) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 9150566950839874437184) (lf 106114751766673) (lf 106114751766673)) (node (lf 981901281160872082) (lf 7674737322161552801800) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140204310388959) (lf 108858631045152) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 100066162565254) (lf 774704903586414620) (lf 100066162565254) (lf 100066162565254)) (node (lf 1581245) (lf 9150621008329054142554) (lf 1581245) (lf 1581245)) (node (lf 6241869909) (lf 882806691430170636) (lf 6241869909) (lf 6241869909)) (node (lf 3375401) (lf 936856486981271620) (lf 3375401) (lf 3375401))) (node (node (lf 14966579351) (lf 1035927976698888232) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 1103500669115629636) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 7453232284685629177876) (lf 131407143526567) (lf 131407143526567)) (lf 3359067))) (node (node (node (lf 1630343) (lf 105562444922920) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786243596) (lf 1026926280371077174) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5033730061) (lf 7305649318299359805448) (lf 5033730061) (lf 5033730061)) (node (lf 2023543) (lf 972859989864153110) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 125358553333771) (lf 5436219409) (lf 5436219409)) (node (lf 169328146415636) (lf 1117002666804428872) (lf 169328146415636) (lf 169328146415636)) (node (lf 9002984002601856041108) (lf 6051198665889813790732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3383707) (lf 7453277329477995986980) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 8486367050803601473564) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 1103464381204840456) (lf 12953575599) (lf 12953575599)) (node (lf 12913288357382577569822) (lf 675621310113693716) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3391797) (lf 7674737355146901635140) (lf 3391797) (lf 3391797))) (node (node (lf 11476983971) (lf 116554004594728) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 7305541231908302716936) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059530792) (lf 7305793440084505690132) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3309929)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1117019159478976552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 666607518621007880) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503516619794991923246) (lf 7969687076654419230742) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1663115) (lf 1035922479140667403) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 1144014369366655030) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 7453250292487068925960) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264484952) (lf 882795691481792544) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14161240211) (lf 1144034160575987723) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 1117009263874195540) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 7010456379322219577356) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326231) (lf 936849888703545382) (lf 3326231) (lf 3326231))) (node (node (lf 51129505521677) (lf 1116978477548617756) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691421873) (lf 1103486372243030036) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181492323) (lf 8191048004439824875540) (lf 7181492323) (lf 7181492323)) (lf 3162439))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 1026930677746565164) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 8781325793804024987656) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973843120) (lf 828753600967917590) (lf 15973843120) (lf 15973843120))) (node (node (lf 647199) (lf 1116992772475125814) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 8486403099391829803072) (lf 16040452263) (lf 16040452263)) (node (lf 14027399313) (lf 999900281473581064) (lf 14027399313) (lf 14027399313)) (node (lf 2007277) (lf 122058139484192) (lf 2007277) (lf 2007277))) (node (node (lf 116558702747794) (lf 900805692213231644) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819341467) (lf 126459138850902) (lf 12819341467) (lf 12819341467)) (node (lf 122610379350171) (lf 828752500785184780) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522845) (lf 101166881767472) (lf 3522845) (lf 3522845))) (node (node (lf 4228128799) (lf 819749693805658152) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1103489671851704356) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1071938082556870676) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293521))) (node (node (node (lf 11074183301) (lf 85771235803164) (lf 11074183301) (lf 11074183301)) (node (lf 783720904639398026) (lf 9150566939844758159404) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7181295691) (lf 882780298318970888) (lf 7181295691) (lf 7181295691)) (node (lf 2007251) (lf 7674728322658879438870) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 981894679258415176) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 1144039662563606592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544200349672429731908) (lf 8781541966586139164680) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204243271902) (lf 118754235842592) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5972877333) (lf 774704904928591900) (lf 5972877333) (lf 5972877333)) (node (lf 12953559197) (lf 126459138883686) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 7453340366678639755276) (lf 6241820701) (lf 6241820701)) (node (lf 3309867) (lf 108864000032838) (lf 3309867) (lf 3309867))) (node (node (lf 4362346513) (lf 954868679756480552) (lf 4362346513) (lf 4362346513)) (node (lf 954873085387358340) (lf 1103496271203270726) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407143297191) (lf 765693307493105684) (lf 131407143297191) (lf 131407143297191)) (lf 3490139))) (node (node (node (lf 4899282953) (lf 9060401192) (lf 4899282953) (lf 4899282953)) (node (lf 95119232770189) (lf 1026930678417653814) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249052440094292082700) (lf 738665112659066888) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8121147447) (lf 765696601867157530) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 116557561544788) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 981894677043822664) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 828743704692031500) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 101166076461092) (lf 3293449) (lf 3293449))) (node (node (lf 10404368998033136959498) (lf 1026930676672823324) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200686117047) (lf 1103496267042521096) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587355) (lf 828744804740546580) (lf 17114587355) (lf 17114587355)) (node (lf 3522869) (lf 936856481612562500) (lf 3522869) (lf 3522869))) (node (node (lf 15235113123) (lf 116555346772008) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 630578721601978376) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076604459) (lf 882786897804951572) (lf 61030076604459) (lf 61030076604459)) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 7084369473998944649260) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745221) (lf 6124994647185017716744) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911055) (lf 101165136347158) (lf 16040911055) (lf 16040911055))) (node (node (lf 80999653353768227677749252) (lf 900819985864507399) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1035953270835429430) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 828759097586614280) (lf 14966972619) (lf 14966972619)) (node (lf 136905775325369) (lf 792724797103849504) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1946329107) (lf 136354743648267) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 1035953272848695380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 8781343810401557757964) (lf 14564368585) (lf 14564368585)) (node (lf 3490073) (lf 1071957877524906022) (lf 3490073) (lf 3490073))) (node (node (lf 10478164980977407000588) (lf 981870487788011548) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115624304824) (lf 134700107366420) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504023779) (lf 747678904554356756) (lf 15504023779) (lf 15504023779)) (lf 3293511))) (node (node (node (lf 2483101701) (lf 126452897726475) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 9371846803936382615596) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311039013061) (lf 6272586614173472079880) (lf 119311039013061) (lf 119311039013061)) (node (lf 1007735) (lf 855785094336987158) (lf 1007735) (lf 1007735))) (node (node (lf 1187975) (lf 954868679756480523) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 8043735284817523802176) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 7453340364479616499720) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 909834881834975264) (lf 1941693) (lf 1941693))) (node (node (lf 1237015) (lf 125354794876956) (lf 1237015) (lf 1237015)) (node (lf 12819259547) (lf 126450951569494) (lf 12819259547) (lf 12819259547)) (node (lf 122610245066907) (lf 828753600296828940) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326241) (lf 7674737344151785357360) (lf 3326241) (lf 3326241))) (node (node (lf 6375596059) (lf 125355868651560) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 134704671424600) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 7231862348601457147924) (lf 61029942616135) (lf 61029942616135)) (lf 3424597))) (node (node (node (lf 1105927) (lf 125354795687964) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 1144039661221429292) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 972852292208558088) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 7453376400973216923670) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 1035937872303685643) (lf 2214731789) (lf 2214731789)) (node (lf 417811) (lf 1026937276695478344) (lf 417811) (lf 417811)) (node (lf 119311307530437) (lf 936823496263729160) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195139) (lf 7305658340891777351716) (lf 3195139) (lf 3195139))) (node (node (lf 2214764553) (lf 7822239228152575868956) (lf 2214764553) (lf 2214764553)) (node (lf 35738356211743) (lf 139653278580842) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832853149) (lf 882782499758440460) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 1071967774337515594) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 105560230330408) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276696404100) (lf 5534653800828964536328) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1071983720075411622) (lf 909828289731313684) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3277151))) (node (node (node (lf 900799099506311300) (lf 15301959720) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577741) (lf 9371846809433940754486) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 7010510420318724866056) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 972862187813208090) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 15301959766) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 1117018065336205384) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65426780905495) (lf 7453151215494289850380) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260685) (lf 7674737337554715590692) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 9371846795140289593372) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292319) (lf 1103463281961631756) (lf 12819292319) (lf 12819292319)) (node (lf 140202699612319) (lf 8191029990041315360788) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522871) (lf 8781560015069509140550) (lf 3522871) (lf 3522871))) (node (node (lf 10773096719422698307588) (lf 126450683002920) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035941177416278150) (lf 6051198663690790535176) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 109412288167125515646877738) (lf 8191246162823429537812) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3391859) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 1117012562409111592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 7010429355525432049672) (lf 57729259987013) (lf 57729259987013)) (node (lf 892973) (lf 909808495569223700) (lf 892973) (lf 892973))) (node (node (lf 106507) (lf 139647037456424) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 954863183674900534) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 7969741112153366380552) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 7231889373497756303386) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 136348502523990) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 1117002666804592712) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 8781316788803793485836) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 7305703377987562766374) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 954848890023739420) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551833759) (lf 1103464382010146836) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832836817) (lf 6272586620770541846548) (lf 14832836817) (lf 14832836817)) (node (lf 3350935) (lf 1071965570348154950) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 1026920782141767724) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874249) (lf 7231799291609604079624) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773452463) (lf 82470351667222) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 774704907479523466) (lf 100064618528822) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702695) (lf 9150620988537844842550) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 792708308187611144) (lf 1712209) (lf 1712209)) (node (lf 1040507) (lf 972874282441244704) (lf 1040507) (lf 1040507))) (node (node (lf 696341) (lf 1117019159478976523) (lf 696341) (lf 696341)) (node (lf 12886417590) (lf 9371981933915436531796) (lf 12886417590) (lf 12886417590)) (node (lf 1794139) (lf 855760899175350284) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 8781559997477323096102) (lf 3293467) (lf 3293467))) (node (node (lf 990895282651873428) (lf 1117018062383415324) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4765294659) (lf 1103475377529241626) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 882786895388737556) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3293515))) (node (node (node (lf 9463472261) (lf 900805692213133319) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 981879282807259180) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 7969687068957837836296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1007667) (lf 999900282413105174) (lf 1007667) (lf 1007667))) (node (node (lf 1433739) (lf 1116998270033264704) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 1116998268757917760) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 8191237149027105013768) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529118) (lf 936857579513495584) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 819742003734659206) (lf 6715389547731715719196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466222497946) (lf 125358956167258) (lf 104466222497946) (lf 104466222497946)) (node (lf 990912328639266970) (lf 828759097855049740) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260711) (lf 104465953521726) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 954863182198259752) (lf 12819095707) (lf 12819095707)) (node (lf 5704851525) (lf 1103490773510832196) (lf 5704851525) (lf 5704851525)) (node (lf 108203214782563847118798886) (lf 738671709728833556) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408215))) (node (node (node (lf 1122439) (lf 1144000075715018763) (lf 1122439) (lf 1122439)) (node (lf 11068532859376786292772) (lf 9372062976718496792620) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 981897982089117834) (lf 6493992579054663139336) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 7969903249436533407766) (lf 2040053) (lf 2040053))) (node (node (lf 5435957257) (lf 116557292945492) (lf 5435957257) (lf 5435957257)) (node (lf 1466515) (lf 125357748043848) (lf 1466515) (lf 1466515)) (node (lf 121510330671253) (lf 5534689831825006821388) (lf 121510330671253) (lf 121510330671253)) (node (lf 3449251) (lf 7453250307880231714852) (lf 3449251) (lf 3449251))) (node (node (lf 1261056275651919880) (lf 7379562406379015110684) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 96114251527134608588390430) (lf 134700107522068) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364451415) (lf 8781559983183671934988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309873) (lf 130854232637544) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 109958276907048) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 6272523563778688778248) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500754985) (lf 7305766418486741418004) (lf 66527500754985) (lf 66527500754985)) (lf 3424615)))) (node (node (node (node (lf 548875) (lf 3375481) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 136354743648296) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 7674512142180183867400) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 972858890352525332) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 125355869397036) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 1035927976699150390) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 6494019600652427411464) (lf 7449731143) (lf 7449731143)) (node (lf 1144050661371723958) (lf 8191210137324945391642) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12013723795) (lf 1035947767908483083) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 125358553350228) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 6125012663782550487052) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227927) (lf 882806693175001126) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 125354795253788) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 738671711003901972) (lf 175926223028272) (lf 175926223028272)) (node (lf 14899937488) (lf 7453178241490100633620) (lf 14899937488) (lf 14899937488)) (lf 3522881))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 57727112241189) (lf 1026926279699988524) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 7969669054559328321544) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040730801) (lf 7969732112650693017622) (lf 16040730801) (lf 16040730801))) (node (node (lf 385035) (lf 1035927979182309430) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 7822320312737077985344) (lf 12819226795) (lf 12819226795)) (node (lf 1712335) (lf 909828288926007304) (lf 1712335) (lf 1712335)) (node (lf 1007709) (lf 111063023042592) (lf 1007709) (lf 1007709))) (node (node (lf 117108525670533) (lf 1144050654123114616) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 1035947767908483158) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357895706) (lf 76972793528332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3440925) (lf 101166479114282) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 1116978477548781596) (lf 1302559) (lf 1302559)) (node (lf 97322144410151951708749891) (lf 16442523680) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099008066820260036) (lf 972858889278324756) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490125))) (node (node (node (lf 10000375941) (lf 954848888546885643) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 1116987273641639980) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 972891882211803272) (lf 747672307484590088) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13651140118577370775602) (lf 8191210135125922136086) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1695879) (lf 109960223178824) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 1035953271506518080) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 7969885227341442498568) (lf 1744981) (lf 1744981)) (node (lf 140204310388927) (lf 999910174259494944) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 819742003734659206) (lf 8043555121041219354652) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548461) (lf 9371981937213971415130) (lf 1548461) (lf 1548461)) (node (lf 761947) (lf 909828289194442764) (lf 761947) (lf 761947)) (node (lf 3457321) (lf 972885284000301124) (lf 3457321) (lf 3457321))) (node (node (lf 14966841503) (lf 100062672109608) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 1103503967650562116) (lf 125907571875973) (lf 125907571875973)) (node (lf 127008828350631) (lf 7969741118750436147220) (lf 127008828350631) (lf 127008828350631)) (lf 3391835))) (node (node (node (lf 1122313) (lf 109955994943495) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 864791191127326774) (lf 97318390292645) (lf 97318390292645)) (node (lf 6241738765) (lf 7453223270889304653832) (lf 6241738765) (lf 6241738765)) (node (lf 8523817079) (lf 8781623039076013375510) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 125358553784404) (lf 9731940489) (lf 9731940489)) (node (lf 20669825044) (lf 1144024264971305032) (lf 20669825044) (lf 20669825044)) (node (lf 9003002017000365523092) (lf 6124985642184786214924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 7969786163542802956324) (lf 3178761) (lf 3178761))) (node (node (lf 10404098780955983101962) (lf 7822320292945868685340) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953575583) (lf 1103472077786349576) (lf 12953575583) (lf 12953575583)) (node (lf 12913288357382309134366) (lf 6051207677487115059220) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3424565) (lf 7969885260326791331908) (lf 3424565) (lf 3424565))) (node (node (lf 12013854883) (lf 981901273039798312) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 7453115184498247565320) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196222757367775272) (lf 7453367392674450538516) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 1144040757645852712) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852101) (lf 5682272789415183171592) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503584176538181550126) (lf 8191048005539336503318) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1155085) (lf 94567328989228) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 1026940574022451254) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 7969759126551875895304) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 909817289648668704) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7748434236364146507923) (lf 126459138850827) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1026940576035717204) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 7305604284502109274124) (lf 5973385289) (lf 5973385289)) (node (lf 3375385) (lf 972878685722574886) (lf 3375385) (lf 3375385))) (node (node (lf 10477894764999764770828) (lf 1144000075715493916) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691389105) (lf 1103490770289606676) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913024067) (lf 693635713455046676) (lf 6913024067) (lf 6913024067)) (lf 3211591))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 8486403088396713525292) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013063) (lf 693629111553441800) (lf 119311039013063) (lf 119311039013063)) (node (lf 130857723101360) (lf 7010510428015306260502) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 647215) (lf 900825487650652224) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 900825485704495168) (lf 16040583343) (lf 16040583343)) (node (lf 1712273) (lf 101164197412872) (lf 1712273) (lf 1712273)) (node (lf 2007261) (lf 12348882976) (lf 2007261) (lf 2007261))) (node (node (lf 116558232961156) (lf 954848888546983964) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685041819) (lf 15301689430) (lf 12685041819) (lf 12685041819)) (node (lf 121510733439179) (lf 7453223273088327909388) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178785) (lf 7305793455477668479024) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 900814488306286632) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 134702523793446) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 6125057704176870785044) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3342673))) (node (node (node (lf 13221666949) (lf 981870486713761803) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1035953270164340780) (lf 1417261) (lf 1417261)) (node (lf 6107521091) (lf 891787497707929608) (lf 6107521091) (lf 6107521091)) (node (lf 2007219) (lf 7969876227838769135638) (lf 2007219) (lf 2007219))) (node (node (lf 7600842271574581133446) (lf 125357748445256) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 9150620994035402981440) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429731860) (lf 8191264170624869285896) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204243271870) (lf 130849266532384) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214780937) (lf 9371720694350722990108) (lf 2214780937) (lf 2214780937)) (node (lf 12684992669) (lf 1117019166726881382) (lf 12684992669) (lf 12684992669)) (node (lf 761885) (lf 7674701295563557027852) (lf 761885) (lf 761885)) (node (lf 3326251) (lf 1071965575314260038) (lf 3326251) (lf 3326251))) (node (node (lf 10625612834976808796176) (lf 105558888153128) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026930679425286276) (lf 134704133898320) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805189808295) (lf 8191147083631627206676) (lf 135805189808295) (lf 135805189808295)) (lf 3539291))) (node (node (node (lf 79791760605864921497911300) (lf 119855827861544) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460059277) (lf 8486403093894271664182) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124504285802479628) (lf 6272640657369000624136) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8523800679) (lf 101165404782618) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940553) (lf 1117009265149542484) (lf 14026940553) (lf 14026940553)) (node (lf 65424633159703) (lf 9150566955237920948296) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 7010429357724455305228) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 7305793448880598712356) (lf 3326217) (lf 3326217))) (node (node (lf 87421711769747) (lf 8486403079600620503068) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200686117039) (lf 1103500665089097736) (lf 140200686117039) (lf 140200686117039)) (node (lf 14967070879) (lf 7305586274501646270484) (lf 14967070879) (lf 14967070879)) (node (lf 3359031) (lf 972885278631592004) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 1144030862041055272) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 5534689829625983565832) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133265261609034) (lf 7453376399873705295892) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 7379517379178834346028) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 6272568599774962565128) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 882787994900365334) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720901) (lf 900819990092513334) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228243495) (lf 125356540248118) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 7305703361494888349704) (lf 16040714443) (lf 16040714443)) (node (lf 136905708437720) (lf 101166210138144) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5704425491) (lf 136354743804024) (lf 5704425491) (lf 5704425491)) (node (lf 9076626847213796245654) (lf 125358553514068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 738667307118886924) (lf 16711885013) (lf 16711885013)) (node (lf 3522841) (lf 7969876236634862157862) (lf 3522841) (lf 3522841))) (node (node (lf 10478164982626875768844) (lf 9150566931048665137180) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115624304816) (lf 1103472078725873686) (lf 106115624304816) (lf 106115624304816)) (node (lf 15369789635) (lf 765693303332274196) (lf 15369789635) (lf 15369789635)) (lf 3342663))) (node (node (node (lf 4630585349) (lf 85770966990876) (lf 4630585349) (lf 4630585349)) (node (lf 10920688686960707141640) (lf 954857684774584364) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 114912455598217) (lf 6493947543058389352456) (lf 114912455598217) (lf 114912455598217)) (node (lf 974947) (lf 891813891356016662) (lf 974947) (lf 974947))) (node (node (lf 1302673) (lf 105562176667712) (lf 1302673) (lf 1302673)) (node (lf 26941055115281) (lf 1026937276158607424) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107619411) (lf 7305793433487435923464) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 936856480001851424) (lf 1810621) (lf 1810621))) (node (node (lf 5838725143) (lf 1035913683047612444) (lf 5838725143) (lf 5838725143)) (node (lf 12819194011) (lf 1117019159478976598) (lf 12819194011) (lf 12819194011)) (node (lf 122610245001371) (lf 7453232280287582666764) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309861) (lf 891809490222497840) (lf 3309861) (lf 3309861))) (node (node (lf 4228112407) (lf 1035922479140667432) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 122058139721822) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 7305649324896429572116) (lf 61029942616103) (lf 61029942616103)) (lf 3473749))) (node (node (node (lf 73735) (lf 1035913683047514123) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 1035922479409578028) (lf 26941055082509) (lf 26941055082509)) (node (lf 981897982089117834) (lf 999873890375434248) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 7674737329858134196246) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 109958276907019) (lf 3288473613) (lf 3288473613)) (node (lf 1499315) (lf 8486457146985404858440) (lf 1499315) (lf 1499315)) (node (lf 121510330785941) (lf 8191327221019652587528) (lf 121510330785941) (lf 121510330785941)) (node (lf 3227907) (lf 7453232293481722200100) (lf 3227907) (lf 3227907))) (node (node (lf 5972959253) (lf 819740899860201500) (lf 5972959253) (lf 5972959253)) (node (lf 69823350956087) (lf 1144050660095803512) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 7674737324360576057356) (lf 1810645) (lf 1810645)) (node (lf 3506477) (lf 972891881070067792) (lf 3506477) (lf 3506477))) (node (node (lf 2886000675) (lf 954873077803057192) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 5682227753418909384712) (lf 1630279) (lf 1630279)) (node (lf 1108012517094375590) (lf 936849887495585812) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3318163))) (node (node (node (lf 109960357789828) (lf 126453166161960) (lf 109960357789828) (lf 109960357789828)) (node (lf 103915460010125) (lf 954863182332723254) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 7231871349203642138632) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 6272631660065350516762) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 126452897726550) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 1144039663100477512) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215151174) (lf 7674512144379207122956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293453) (lf 891802893152731172) (lf 3293453) (lf 3293453))) (node (node (lf 14698127515) (lf 954848888681562140) (lf 14698127515) (lf 14698127515)) (node (lf 17114325175) (lf 666609718919331852) (lf 17114325175) (lf 17114325175)) (node (lf 1144036915530023070) (lf 675621314945531924) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162431) (lf 7969930297422576746566) (lf 3162431) (lf 3162431))) (node (node (lf 125905692565667) (lf 136347495612456) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 6124985639985762959368) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176132714901618730) (lf 891794097059708948) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3424627) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 1144034160575987752) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 7231790284410349322248) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941733) (lf 8781559987581718446100) (lf 1941733) (lf 1941733))) (node (node (lf 221195) (lf 139647305891880) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 9150539923744552026166) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 8191102041038283653128) (lf 6375989323) (lf 6375989323)) (node (lf 17114783975) (lf 7305676349792728727578) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 136348770959446) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 1144024264971468872) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106603593) (lf 675616912067182604) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293455) (lf 7969786164642314584102) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 9150539909450900865052) (lf 1286173) (lf 1286173)) (node (lf 9371810785588483047582) (lf 675621316220600340) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122060556402896) (lf 828747003763834900) (lf 122060556402896) (lf 122060556402896)) (node (lf 3408193) (lf 999910174930747466) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 819749697295401004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 7305586267904576503816) (lf 57730333745161) (lf 57730333745161)) (node (lf 1144045712428351662) (lf 6125057705276382412822) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 774704907278172292) (lf 981884780365135883) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819243183) (lf 9371981917422762115126) (lf 12819243183) (lf 12819243183)) (node (lf 1513254010252492816) (lf 855785093397463048) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1007723) (lf 96764002959392) (lf 1007723) (lf 1007723))) (node (node (lf 1946329093) (lf 1117019160754192486) (lf 1946329093) (lf 1946329093)) (node (lf 136352328261814) (lf 1117009263874359380) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 891789696731185164) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 7969930279830390702118) (lf 3326235) (lf 3326235))) (node (node (lf 990895282651873420) (lf 1144039660147687452) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5033746499) (lf 1103492969715548186) (lf 5033746499) (lf 5033746499)) (node (lf 130307497681093) (lf 891794094777696276) (lf 130307497681093) (lf 130307497681093)) (lf 3342667))) (node (node (node (lf 10000343173) (lf 900805696441352220) (lf 10000343173) (lf 10000343173)) (node (lf 58826892337187) (lf 125355868995628) (lf 58826892337187) (lf 58826892337187)) (node (lf 936859236700815496) (lf 8191047997842755108872) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 811091) (lf 101165136936982) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 1144019867529101376) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 1026940574693539904) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 882780300735184904) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529086) (lf 972886377069330464) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 86871553228934) (lf 7379472334386467536924) (lf 86871553228934) (lf 86871553228934)) (node (lf 103366039781530) (lf 1117018066544164954) (lf 103366039781530) (lf 103366039781530)) (node (lf 999919527894007962) (lf 7453277316283856453644) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309863) (lf 891820490707484740) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 981884780365135912) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 1103492972534120516) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214755541699262988326) (lf 6494001592850987663380) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473751))) (node (node (node (lf 1237127) (lf 94567328481320) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292748) (lf 7379562420672666271798) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436432453) (lf 828752500516749320) (lf 5436432453) (lf 5436432453)) (node (lf 2007269) (lf 7969930271034297679894) (lf 2007269) (lf 2007269))) (node (node (lf 3288604689) (lf 116554004594699) (lf 3288604689) (lf 3288604689)) (node (lf 20669939748) (lf 1035937872303800392) (lf 20669939748) (lf 20669939748)) (node (lf 9003002018649834406084) (lf 5682263784414951669772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3514795) (lf 828759099465662500) (lf 3514795) (lf 3514795))) (node (node (lf 1261056276323024904) (lf 864776896133988380) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 11732696719070564040734) (lf 1103463281693196296) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364418639) (lf 936825695286984716) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326257) (lf 7674755366246876266558) (lf 3326257) (lf 3326257))) (node (node (lf 12013838499) (lf 1117002666804314152) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 6493884492663606050824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273269289) (lf 7453340371076686266388) (lf 57731273269289) (lf 57731273269289)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 139653278580776) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745223) (lf 7969660047360073564168) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438324327) (lf 999880488116797460) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1269899) (lf 125355868651531) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 100062672371766) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 828755799051681800) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 891797395594592282) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 119853881704459) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 1035944469373567060) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401673) (lf 6272586616372495335436) (lf 5973401673) (lf 5973401673)) (node (lf 3277079) (lf 891813892429758502) (lf 3277079) (lf 3277079))) (node (node (lf 51129237069837) (lf 1035913683047989276) (lf 51129237069837) (lf 51129237069837)) (node (lf 175926223028256) (lf 1103473178103300116) (lf 175926223028256) (lf 175926223028256)) (node (lf 14765719760) (lf 7674539170375017906196) (lf 14765719760) (lf 14765719760)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 7822320301741961707564) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 8191029983444245594120) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906513073) (lf 738672809240461334) (lf 15906513073) (lf 15906513073))) (node (node (lf 647179) (lf 100064618692662) (lf 647179) (lf 647179)) (node (lf 16040452267) (lf 900825484362317888) (lf 16040452267) (lf 16040452267)) (node (lf 1712329) (lf 936849886690279432) (lf 1712329) (lf 1712329)) (node (lf 893021) (lf 114361557975072) (lf 893021) (lf 893021))) (node (node (lf 85771907383428) (lf 819740897712603164) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 1117012562409111638) (lf 16644571321) (lf 16644571321)) (node (lf 104576584816600607743361050) (lf 6125057699778824273932) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3473693) (lf 891806191687614506) (lf 3473693) (lf 3473693))) (node (node (lf 2214846491) (lf 1144000075715657756) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 134702523777060) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260004) (lf 999880487445200916) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178833))) (node (node (node (lf 11074117765) (lf 954848892238331932) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 1026940573351362604) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 792708304429383688) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 855766399552307222) (lf 2023669) (lf 2023669))) (node (node (lf 1433759) (lf 109960491614280) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 125357211336768) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369429) (lf 8191246156226359771144) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204310257855) (lf 972891874627551264) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214780949) (lf 1026915283509805084) (lf 2214780949) (lf 2214780949)) (node (lf 1548445) (lf 1117012562409242714) (lf 1548445) (lf 1548445)) (node (lf 6241869853) (lf 999900281742016524) (lf 6241869853) (lf 6241869853)) (node (lf 3195179) (lf 107764488405060) (lf 3195179) (lf 3195179))) (node (node (lf 2214846493) (lf 1144014369366392872) (lf 2214846493) (lf 2214846493)) (node (lf 125908377182341) (lf 134703328591940) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941383) (lf 8781397857995132813332) (lf 135805726941383) (lf 135805726941383)) (lf 3440987))) (node (node (node (lf 4899020805) (lf 109960223064104) (lf 4899020805) (lf 4899020805)) (node (lf 97318390292621) (lf 7822320307239519846454) (lf 97318390292621) (lf 97318390292621)) (node (lf 6241787973) (lf 7969732104954111623176) (lf 6241787973) (lf 6241787973)) (node (lf 8121147495) (lf 738675003700281370) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 1035944471588290644) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 1026940575230410824) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 6272559594774731063308) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211529) (lf 792723701350400036) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 900805693153017884) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114341567) (lf 134702523547656) (lf 17114341567) (lf 17114341567)) (node (lf 105785658223678075989245982) (lf 6124994653782087483412) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3473717) (lf 891820485338775620) (lf 3473717) (lf 3473717))) (node (node (lf 15235080355) (lf 125358553333800) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 7969624018563054534664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361843598065704) (lf 7674728321559367811092) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3359083)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 136347495776296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 675614713043927048) (lf 57729796874309) (lf 57729796874309)) (node (lf 110621361574202983892762670) (lf 738672804677025814) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 24740957921293) (lf 1116987274916986924) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154468903) (lf 981884781439172662) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 8191120055436793167880) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161176) (lf 972867685371379744) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1220629) (lf 126459139154022) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 981901274113589332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 7453178237092054122508) (lf 8120901717) (lf 8120901717)) (node (lf 3408153) (lf 999900283486847014) (lf 3408153) (lf 3408153))) (node (node (lf 10478164982626875818004) (lf 1026940572277620764) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115557171377) (lf 1103500665894404116) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024035) (lf 8781343814799604269076) (lf 6913024035) (lf 6913024035)) (lf 3227975))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 900814490588217388) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614601) (lf 6051225685288554807304) (lf 114912455614601) (lf 114912455614601)) (node (lf 15973613744) (lf 7969741119849947774998) (lf 15973613744) (lf 15973613744))) (node (node (lf 81605370723245044590002182) (lf 900825483422728203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 9150485886046581620800) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1071957875511640072) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 130854232637472) (lf 2007229) (lf 2007229))) (node (node (lf 954848892909928580) (lf 85767678656540) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684976283) (lf 136354743648342) (lf 12684976283) (lf 12684976283)) (node (lf 121510733373595) (lf 8781388846397831544844) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211553) (lf 7674728336952530599984) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 94563771711528) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 1103489672254357546) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 6493992585651732906004) (lf 1892455) (lf 1892455)) (lf 3375445))) (node (node (node (lf 13221798021) (lf 981870490002604060) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 125355869159468) (lf 26941055131685) (lf 26941055131685)) (node (lf 7181262915) (lf 909801896485847048) (lf 7181262915) (lf 7181262915)) (node (lf 2023651) (lf 8191237156723686408214) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 125357748478024) (lf 1187857) (lf 1187857)) (node (lf 450611) (lf 1116998268758081600) (lf 450611) (lf 450611)) (node (lf 12544200348022960848916) (lf 909801898499457032) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204243140798) (lf 6494001601647080685604) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5972959255) (lf 7084369465202851627036) (lf 5972959255) (lf 5972959255)) (node (lf 1564735) (lf 1144040764491153510) (lf 1564735) (lf 1564735)) (node (lf 1810651) (lf 7305793435686459179020) (lf 1810651) (lf 1810651)) (node (lf 3391789) (lf 936859785516154954) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 981890277923356712) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 134704670769240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846534) (lf 882806691967041556) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3162463))) (node (node (node (lf 79174032212100) (lf 15301148679) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915728511141) (lf 900819988146356278) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124504285399777292) (lf 6494001586253917896712) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 8523800663) (lf 855768595756744730) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 119855827861590) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 1035953272043389000) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 47834326425623) (lf 7231790286609372577804) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178765) (lf 7674728330355460833316) (lf 3178765) (lf 3178765))) (node (node (lf 10671595675) (lf 900805694495195164) (lf 10671595675) (lf 10671595675)) (node (lf 140200686117023) (lf 134699302060040) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587343) (lf 7674521155976508391444) (lf 17114587343) (lf 17114587343)) (node (lf 3408183) (lf 7969903275824812474438) (lf 3408183) (lf 3408183))) (node (node (lf 3020202019) (lf 119852807929896) (lf 3020202019) (lf 3020202019)) (node (lf 8486430125394151096454) (lf 5682263782215928414216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261609002) (lf 7674737328758622568468) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506539)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 7822239236948668891180) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 6493929528659879837704) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718415) (lf 891795194289324054) (lf 17114718415) (lf 17114718415))) (node (node (lf 95118293082253) (lf 900819985864507403) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 1117018064128245814) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 7453277314084833198088) (lf 14966972615) (lf 14966972615)) (node (lf 136905708437688) (lf 909818389160312864) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1946329093) (lf 139653278580747) (lf 1946329093) (lf 1946329093)) (node (lf 9076653869361651826838) (lf 1117018066141511764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762026697) (lf 747674506507845644) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195163) (lf 7453376409769309945894) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 9371927859933582409756) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272048) (lf 134702523662358) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789603) (lf 792714901499150356) (lf 15369789603) (lf 15369789603)) (lf 3457353))) (node (node (node (lf 1409392645) (lf 85771235426332) (lf 1409392645) (lf 1409392645)) (node (lf 10920940892388331929636) (lf 1026937274816430124) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 119310502109321) (lf 7305604282303086018568) (lf 119310502109321) (lf 119310502109321)) (node (lf 974931) (lf 909828289865531414) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 125357210992651) (lf 1433745) (lf 1433745)) (node (lf 11215841098488869093392) (lf 9150539929242110165056) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839151171) (lf 7453367386077380771848) (lf 5839151171) (lf 5839151171)) (node (lf 134156258083004) (lf 999906875724562464) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 5838921751) (lf 85769020833820) (lf 5838921751) (lf 5838921751)) (node (lf 12013887643) (lf 1144040757645852758) (lf 12013887643) (lf 12013887643)) (node (lf 999920078253867210) (lf 747674510937079820) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162407) (lf 936845486496284720) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 1116987273641295912) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 16443179112) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 7453223277486374420500) (lf 57731273252903) (lf 57731273252903)) (lf 3490133))) (node (node (node (lf 188423) (lf 1035913685531148316) (lf 188423) (lf 188423)) (node (lf 59926672416805) (lf 9150620983040286703660) (lf 59926672416805) (lf 59926672416805)) (node (lf 113263322349706) (lf 74773770272776) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859763) (lf 7969885235038023893014) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 1117002667811340360) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 954873079279550536) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237829) (lf 972852293282758664) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293443) (lf 7969741127546529169444) (lf 3293443) (lf 3293443))) (node (node (lf 5972860937) (lf 1026920781068025884) (lf 5972860937) (lf 5972860937)) (node (lf 69823350956079) (lf 1117019159479009382) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810589) (lf 7969885229540465754124) (lf 1810589) (lf 1810589)) (node (lf 3522861) (lf 114361558171728) (lf 3522861) (lf 3522861))) (node (node (lf 3422871587) (lf 109956934729768) (lf 3422871587) (lf 3422871587)) (node (lf 47833655337027) (lf 630578716770140168) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108016365720617126) (lf 972878684514615316) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342687))) (node (node (node (lf 109960827576454) (lf 9329000488) (lf 109960827576454) (lf 109960827576454)) (node (lf 130303739076749) (lf 8043735279319965663286) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 7305658325498614562824) (lf 5436465223) (lf 5436465223)) (node (lf 7986667575) (lf 828753601236353050) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 126450683002891) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 1035937872572366920) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 7969660049559096819724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 936838889426518052) (lf 3162383) (lf 3162383))) (node (node (lf 10671579283) (lf 8043735265026314502172) (lf 10671579283) (lf 10671579283)) (node (lf 17114325167) (lf 1103466580496564236) (lf 17114325167) (lf 17114325167)) (node (lf 14967087321) (lf 693635708623208468) (lf 14967087321) (lf 14967087321)) (node (lf 3244351) (lf 936857581124190278) (lf 3244351) (lf 3244351))) (node (node (lf 125905692565637) (lf 139646433148968) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 6272559592575707807752) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 7674755343157132083220) (lf 1941613) (lf 1941613)) (lf 3342703))))) (node (node (node (node (node (lf 155659) (lf 3506547) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 126459138850856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 7305577260705321746440) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941677) (lf 8191291198819703324692) (lf 1941677) (lf 1941677))) (node (node (lf 352267) (lf 900814492534374444) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 9371900852629469298742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 747672311913824264) (lf 7449731147) (lf 7449731147)) (node (lf 17114783927) (lf 7674611231267590848538) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 139646433148939) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 9372062992111659581512) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 7969669056758351577100) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 792724800862027814) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 9371900838335818137628) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 693635714730115092) (lf 1581121) (lf 1581121)) (node (lf 14899970264) (lf 7010456383720266088468) (lf 14899970264) (lf 14899970264)) (node (lf 3440961) (lf 1071967769371410506) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 9371765739143089799212) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877828) (lf 7453160220494521352200) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960209) (lf 6493992586751244533782) (lf 16040960209) (lf 16040960209))) (node (node (lf 139275) (lf 125356539822091) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 1116992771199942710) (lf 16040468655) (lf 16040468655)) (node (lf 14027448521) (lf 882806691161735176) (lf 14027448521) (lf 14027448521)) (node (lf 1007707) (lf 104465953177632) (lf 1007707) (lf 1007707))) (node (node (lf 5704491029) (lf 1144040757645852683) (lf 5704491029) (lf 5704491029)) (node (lf 136352328261814) (lf 1144030862041235540) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961290) (lf 909804095509102604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375389) (lf 828759099868315690) (lf 3375389) (lf 3375389))) (node (node (lf 8117414155484147122316) (lf 9150620974244193681436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5570617411) (lf 134701180551200) (lf 5570617411) (lf 5570617411)) (node (lf 125909316706469) (lf 909808493555613716) (lf 125909316706469) (lf 125909316706469)) (lf 3440973))) (node (node (node (lf 11074084997) (lf 900805696709787676) (lf 11074084997) (lf 11074084997)) (node (lf 10994466657705893576714) (lf 1035922479141011500) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 972888033719779464) (lf 693629116385280008) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811059) (lf 1071957876451164182) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 1144019866924613643) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 981890278997311552) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 7453376393276635529224) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902398014) (lf 999907975236206624) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100065692762246) (lf 7822194192156302082076) (lf 100065692762246) (lf 100065692762246)) (node (lf 104465551409306) (lf 1144039664308437082) (lf 104465551409306) (lf 104465551409306)) (node (lf 1810525) (lf 792710507210866700) (lf 1810525) (lf 1810525)) (node (lf 3326247) (lf 909834889216999492) (lf 3326247) (lf 3326247))) (node (node (lf 12819095703) (lf 125356539822120) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 1103496271069052996) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 828753600833699860) (lf 131407143526599) (lf 131407143526599)) (lf 3490135))) (node (node (node (lf 1368199) (lf 105562176487464) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 7822284278442500816950) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436432397) (lf 7231862342004387381256) (lf 5436432397) (lf 5436432397)) (node (lf 2007253) (lf 936831192845123606) (lf 2007253) (lf 2007253))) (node (node (lf 5436088337) (lf 981901273039798283) (lf 5436088337) (lf 5436088337)) (node (lf 20669939732) (lf 109958277021768) (lf 20669939732) (lf 20669939732)) (node (lf 9003002018649834406036) (lf 666609712812425228) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3547567) (lf 7305703376888051138596) (lf 3547567) (lf 3547567))) (node (node (lf 1261056276323008520) (lf 1026926278626246684) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 12953575607) (lf 666607519896076296) (lf 12953575607) (lf 12953575607)) (node (lf 12913148743045081579550) (lf 5682272796012252938260) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375413) (lf 7453376426261984362564) (lf 3375413) (lf 3375413))) (node (node (lf 15235063971) (lf 1144024264971190312) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 7010393326728413020168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 855765300040679444) (lf 66527500509225) (lf 66527500509225)) (lf 3228009)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 126450951569448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 8191020976244990836744) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324303) (lf 7010456384819777716246) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1400971) (lf 125355869429804) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 1116992771199778870) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 7305676339897124077576) (lf 14027448523) (lf 14027448523)) (node (lf 66528440295513) (lf 747687700647411744) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013756563) (lf 1117012563684425818) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 116555346788436) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901719) (lf 828747003226963980) (lf 8120901719) (lf 8120901719)) (node (lf 3293463) (lf 909828290939273254) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 85769021210652) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 134702523645972) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 7969687075554907602964) (lf 1859683) (lf 1859683)) (lf 3359043))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 900814489246040108) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502125765) (lf 675614717875765256) (lf 119310502125765) (lf 119310502125765)) (node (lf 15973843152) (lf 6494001593950499291158) (lf 15973843152) (lf 15973843152))) (node (node (lf 385031) (lf 100064887128118) (lf 385031) (lf 385031)) (node (lf 12819226791) (lf 1026930679088742464) (lf 12819226791) (lf 12819226791)) (node (lf 14027399313) (lf 972878683709308936) (lf 14027399313) (lf 14027399313)) (node (lf 208915397443676) (lf 118759604551712) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 954848892909928580) (lf 864776894657396764) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819341483) (lf 1144034160575987798) (lf 12819341483) (lf 12819341483)) (node (lf 104576584825607806998102042) (lf 6272631652368769122316) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3490077) (lf 909820590197129258) (lf 3490077) (lf 3490077))) (node (node (lf 2214846487) (lf 9372062967922403770396) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 101166076616740) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 81370840039444) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244369))) (node (node (node (lf 13221601413) (lf 85767678558219) (lf 13221601413) (lf 13221601413)) (node (lf 11611234467) (lf 981879283881033772) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 101164196823048) (lf 6107553867) (lf 6107553867)) (node (lf 2007267) (lf 7305793441184017317910) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 981894678989979720) (lf 1695903) (lf 1695903)) (node (lf 12953460881) (lf 1117018064799334464) (lf 12953460881) (lf 12953460881)) (node (lf 51132995624981) (lf 891787499989942280) (lf 51132995624981) (lf 51132995624981)) (node (lf 140203773386943) (lf 999913472794427424) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1543675913) (lf 8486276978811053899804) (lf 1543675913) (lf 1543675913)) (node (lf 12953559213) (lf 1144034160576118874) (lf 12953559213) (lf 12953559213)) (node (lf 761941) (lf 101164465848332) (lf 761941) (lf 761941)) (node (lf 3244331) (lf 936857586492899398) (lf 3244331) (lf 3244331))) (node (node (lf 4362346525) (lf 900825483422728232) (lf 4362346525) (lf 4362346525)) (node (lf 1026937276696404162) (lf 1103512763743715396) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 135805726941351) (lf 7305676346494193844244) (lf 135805726941351) (lf 135805726941351)) (lf 3473755))) (node (node (node (lf 4899086345) (lf 116557292929064) (lf 4899086345) (lf 4899086345)) (node (lf 103915460059301) (lf 900819986804178998) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436383245) (lf 8191093033839028895752) (lf 5436383245) (lf 5436383245)) (node (lf 8121147479) (lf 747682203089240090) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 1035944469373550603) (lf 14026940557) (lf 14026940557)) (node (lf 30239992635415) (lf 8486484168583169130568) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775721031) (lf 6493920523659648335884) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 999900283352629284) (lf 3227913) (lf 3227913))) (node (node (lf 10404368998033204142090) (lf 8043681221830785957916) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 106115691372703) (lf 1103489669972656136) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070927) (lf 6493929535256949604372) (lf 14967070927) (lf 14967070927)) (node (lf 3506485) (lf 7969930296323065118788) (lf 3506485) (lf 3506485))) (node (node (lf 12013887651) (lf 1035944469373550632) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 8190984947447971807240) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930564976683) (lf 7969876226739257507860) (lf 59930564976683) (lf 59930564976683)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 100617059360931) (lf 139646433312808) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535120437257) (lf 6051207670890045292552) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718439) (lf 747680004065984534) (lf 17114718439) (lf 17114718439))) (node (node (lf 3020136461) (lf 864791193073483830) (lf 3020136461) (lf 3020136461)) (node (lf 4228243499) (lf 9150566945342316298294) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 765686710423339016) (lf 13893198023) (lf 13893198023)) (node (lf 206716307046488) (lf 90166933094432) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 172051) (lf 15301689355) (lf 172051) (lf 172051)) (node (lf 9076653869361651925158) (lf 9150566961834990714964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 7969687071156861091852) (lf 8120901705) (lf 8120901705)) (node (lf 3424537) (lf 101166210678822) (lf 3424537) (lf 3424537))) (node (node (lf 10478164982626875817996) (lf 8486484144393913319452) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 869299194305118384) (lf 1103503964429336596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181459523) (lf 738671705165398036) (lf 7181459523) (lf 7181459523)) (lf 3260743))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 9150485875051465343020) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 6125012661583527231496) (lf 119310502125705) (lf 119310502125705)) (node (lf 15839396016) (lf 7969786155846221561878) (lf 15839396016) (lf 15839396016))) (node (node (lf 1187979) (lf 954868683179196480) (lf 1187979) (lf 1187979)) (node (lf 26941189365801) (lf 954868679890862144) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 7231979435594699227144) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 891820483057057824) (lf 1941725) (lf 1941725))) (node (node (lf 116558702747780) (lf 981870486713860124) (lf 116558702747780) (lf 116558702747780)) (node (lf 12819259563) (lf 139653278580822) (lf 12819259563) (lf 12819259563)) (node (lf 122610245066955) (lf 6494001588452941152268) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 882802290967740464) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 981879282806915112) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 108864000188486) (lf 14161600707) (lf 14161600707)) (node (lf 57731273482279) (lf 828752501322055700) (lf 57731273482279) (lf 57731273482279)) (lf 3391829))) (node (node (node (lf 7231862348606289805445) (lf 125354794778635) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 1117018063457157164) (lf 26941055131661) (lf 26941055131661)) (node (lf 7181393995) (lf 936823494652723208) (lf 7181393995) (lf 7181393995)) (node (lf 2023635) (lf 882787997316579350) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 1035937874518523976) (lf 1140957193) (lf 1140957193)) (node (lf 417827) (lf 954873077937373256) (lf 417827) (lf 417827)) (node (lf 12544200349672429617172) (lf 7969930263337716285448) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 140203706269886) (lf 828753601907441700) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5972877321) (lf 7379517370382741323804) (lf 5972877321) (lf 5972877321)) (node (lf 35738356211759) (lf 136354743648362) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853205) (lf 7674728317161321299980) (lf 14832853205) (lf 14832853205)) (node (lf 3440941) (lf 111063023288394) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 125357210992680) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 5460866824533992112136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720846502) (lf 891813891221798932) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244383))) (node (node (node (lf 900799099506311300) (lf 15301148683) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 9150485880549023481910) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124504285802430476) (lf 828753600028393480) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8523800631) (lf 891797393312579610) (lf 8523800631) (lf 8523800631))) (node (node (lf 936845489248239752) (lf 119856096297046) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11437512784544503578646) (lf 125357748207688) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641372183) (lf 7305577262904345001996) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 882795693897973796) (lf 3195149) (lf 3195149))) (node (node (lf 10537361555) (lf 9150485866255372320796) (lf 10537361555) (lf 10537361555)) (node (lf 12819292335) (lf 74775045931016) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 7969669061156398088212) (lf 17114587295) (lf 17114587295)) (node (lf 3424567) (lf 909835983359918150) (lf 3424567) (lf 3424567))) (node (node (lf 3020234789) (lf 15301525544) (lf 3020234789) (lf 3020234789)) (node (lf 1035937878814244998) (lf 666607513789169672) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176133265261412394) (lf 7969885233938512265236) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3244399)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 819749695953223724) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 828744803935240200) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718383) (lf 972859988789952534) (lf 17114718383) (lf 17114718383))) (node (node (lf 702640716170477700) (lf 954863185621057590) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449600047) (lf 1144039661892517942) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 7969786148149640167432) (lf 16040714439) (lf 16040714439)) (node (lf 1121531563521802424) (lf 972868784883023904) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 237589) (lf 126450951569419) (lf 237589) (lf 237589)) (node (lf 9076653868811560468630) (lf 1144039663905783892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 765688905285763084) (lf 16711885001) (lf 16711885001)) (node (lf 3244315) (lf 7969885243834116915238) (lf 3244315) (lf 3244315))) (node (node (lf 846763051944411276) (lf 1035953269090598940) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115490054320) (lf 101165137092630) (lf 106115490054320) (lf 106115490054320)) (node (lf 15504007363) (lf 101165002129428) (lf 15504007363) (lf 15504007363)) (lf 3195211))) (node (node (node (lf 2483134469) (lf 819740897712504843) (lf 2483134469) (lf 2483134469)) (node (lf 10920940888539839889416) (lf 954857686116761644) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 119311039013001) (lf 7453178234893030866952) (lf 119311039013001) (lf 119311039013001)) (node (lf 974899) (lf 936849887629803542) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 1035933476472012864) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 125357211172928) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 7674728314962298044424) (lf 14698586323) (lf 14698586323)) (node (lf 2089087) (lf 107759119400992) (lf 2089087) (lf 2089087))) (node (node (lf 84023517546408279781031942) (lf 1116978477548240924) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466222563498) (lf 136347495776342) (lf 104466222563498) (lf 104466222563498)) (node (lf 999920078253867162) (lf 828755799320117260) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211559) (lf 882809992917844030) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 864791188308672552) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 1103489673596534846) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7674584206371291693076) (lf 61029808136231) (lf 61029808136231)) (lf 3539285))) (node (node (node (lf 319495) (lf 85771235967004) (lf 319495) (lf 319495)) (node (lf 59926672416781) (lf 1116987273641803820) (lf 59926672416781) (lf 59926672416781)) (node (lf 119860593516682) (lf 6125057697579801018376) (lf 119860593516682) (lf 119860593516682)) (node (lf 1728691) (lf 8191246163922941165590) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 1117002668079775816) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 9150539933640156676168) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 999873891047030792) (lf 121510599237781) (lf 121510599237781)) (node (lf 3318163) (lf 747687705076613156) (lf 3318163) (lf 3318163))) (node (node (lf 5972959241) (lf 8486322014807327686684) (lf 5972959241) (lf 5972959241)) (node (lf 69823350956063) (lf 1144040757645885542) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832803997) (lf 891789699013197836) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 118759604682840) (lf 3178801) (lf 3178801))) (node (node (lf 6644097059) (lf 125357747929128) (lf 6644097059) (lf 6644097059)) (node (lf 47834058006599) (lf 6051162634893771505672) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 999900282278887444) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795))) (node (node (node (lf 109960827576452) (lf 136348502523944) (lf 109960827576452) (lf 109960827576452)) (node (lf 6936768500368374268044) (lf 1026937275487518774) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376005711) (lf 7453232278088559411208) (lf 6376005711) (lf 6376005711)) (node (lf 17114800375) (lf 7453232287984164061210) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812127763) (lf 126453166162006) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 9150620998433449492552) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511405016791359471638) (lf 8191020978444014092300) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211535) (lf 828755801064947750) (lf 3211535) (lf 3211535))) (node (node (lf 14698143899) (lf 1026937273742688284) (lf 14698143899) (lf 14698143899)) (node (lf 17114325151) (lf 738667312957390860) (lf 17114325151) (lf 17114325151)) (node (lf 14967087313) (lf 6051225691885624573972) (lf 14967087313) (lf 14967087313)) (node (lf 3277119) (lf 972886378143219782) (lf 3277119) (lf 3277119))) (node (node (lf 94569074278532) (lf 125358956036136) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 6493920521460625080328) (lf 44535120453701) (lf 44535120453701)) (node (lf 893035) (lf 7969903248337021779988) (lf 893035) (lf 893035)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p34749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f1a7dcc0471f713e2e0338f8aa20330240c58beaa0a3019482850ff810a03f40c3816a8eb31ffc3ac41a1869e0a020cfc1a10d76067a87ed0fd0312061c67c50fd9a4e062c6d350fb844e0af21fdc06907f5428e385877c8f031f6c3c04745a1461d123d2c7830f4943e601783d6a1ef02340e290e4a1eb078410250f3817602fc2bd5069881241a2878c2ad0c4943be031804700f11c0e2498632816b1c0c05a50538086018c82950ed808e3f8a875c0431fc543a607a849101a5439e25d8faca1cb03d4871c49301a501d6011801b00e901fe024807ea1c3034c0138144a1bf12842c450dd810e417a370c05b01121b8486050db8e3a1e4a86cc4950b1142de1d290b68ec71d8c05a5047852a411a86bc0f521a543563c9879f90361e7a869c08f0542034a37ec05b016a1bf440c86eb00e6001485c50d1859a034a867c0ed2199118e0488462a19b019c15180d2a1970e244b150c9892615ea863c4a10af54316178905e8e0b02d438287db0ff6184a860c47b00b60e9486050c380b6430620583e68e0302d438086ef00e51c1e38380b4a17f1b041b250b78be2116204fc0bb0182027a3c8d0b70f2142f637e80b4a177108c25250b984120842401c8211006192a85bc8190f5a129285ac051025942ce165839aa1630e2416047638ec6084a3bfc7f90efd1d463ed8750a15f040485550ad854e18920a3c065028d42ae03281c9028942a60f18284a14f0404825479b8f061e6a852c31f0651428e3ed8722a143078c0ff46ff8dfe02d282bc0b520ae05aa7dbc0b5094a3edc37e509f854e18ba84ed093071d41760f0905ca1371a34194414380ca071c0a150998d1a0cb2820c0672081091e0438246a12f0ae41c74fe180c601147f05095859607fa1f9c06909220eb41f946fb8ea21f6c37d5093901e1e1a848c11f0246260a847c2a304394236349908b8d5e2034410881e8e971ffc3a5508980ca04040a350878c16177a842c4b90a2a152481646e58dca1ef2820c2a32081420e3358692a10320bc3e5c8210f9541fe338869305ea08bc1c5507d8c1618c2407c811101d41ee38280b4a0f312b42c650778a06161a3dbc8210f6d20ae416882b204d40d681a8a50a0eb1254069504b80ca071c825474190121d02839c1c706060522377c8090ddd05260328148a0bf017405a905f027d117e048845ea0e30b94822d0230d25028604580a08def206c37b4fa7a08a0af2374c64b0d5e3e9c40046c78dd21b1a837c6e9204d41b639f874d90361d323b1c7630e81419602f90648dc31e6c05a86e10e0d41ae38080b4a0d302d41f387010f2b20243ca50678e8a1f6c3cc506583b60842831c3a509ee0fb2830c04500e91c2e404870aa0bf1c2c3b1c8090e011b7e36f8762a0bb0abc82dc06706020872390c7f90e41413e045809e8e7b413c39e471d90361c7282cc8190f21415e38e881b0dfd415605d82d0a0a703ac03a50518202050a386c70d0ff21d0a827c8190dd5413636f87448fdf20843f7504b8606050a104c745016a1b7c38242018402006c1045049887a01ea823c1db041d411605a875f10321bf2821c067055e41060f0821c80f7018c03d503f89c204ca81ec66b0d8a3e6c348503b80d20eb41fb5039803a40de01881fe80ef012403b50358ac6292a819c6c50dd320ac374881d903a1aba7cec66b1f3940c633585030d291de630b86d28dcf1b9c3bc502f83d607b4330469b8cc6147434d502d89a640ae3de86950dcb1b9440a50298cce1af2813c66b0ed540961739023901a1da64108768a0430ad41c5501f8d06198c190869ca03b19e41f084faa0371a0c33183210d3d40660f38032a02f19dc3634773905a1dca3b5c6a30d8d1b8e3b5838d0dc61e1a80ac82b105a1d9a809c2e71f931abc7e4876aa02304f417b4805900a192a3dcc8110f711f263e4882d0e4d403e33f86d28e331b9438c500d872618d2805c82d0f91402635c839aa00f198c34d50058dc61ddc17b500389f61ed43e0c82d0f8140061a0834305c209427ffc72b1ffb20443b54ffb859e0b1c0694ff983e20ab41284ff786a21af27fac2a904a13fce32a864f0a361a6a7f8c6650b561adc2724fef8cee0d6c17a4fed8a0a3fae25b84d09fd3006401783d09fcf0d041a2808f03c60aac1284fe586da0d027f1c0631fc303c403a4fdf820a04b27eec091092e0ed42314fdb9fb6335c2048cca9fb73f4c66c840d19913f66096802d04093f5e1a583448ef720643bd4fd5869e1af27e9c41f080e333a7e8c06907e53f3e3cb8fcd8ff21c327e5c0c5019600ca7e4c8111045079e0f281e70cc13f1e034849707e53f163178637054e3f0e25080d29f83041c2644fbf80c601d23eac8190fa91a8628f86a09f7b198c3504fbb8cc619fc34f4fb980c603c403c4fb790321eb27dac57f0d79116e04883af08b53ece0318491086a0fd203bc06301e610ec03b445b891e116a7d8c491086a0fca7d7c6af0716207c41087849f5b152c35384570bfe3eae2938fa98d5e1f247d3c82d10393e9635385ff08ae17da7d1c2631f431abc3ac87ff10493e7e353854b08ae14b2253c4a7095e034a7cec6930d8a3e6e4058f99905a20aa7cbc66f0a1e1a527cac11103053e4e32d86570bb61754158821c9f2319c434a4f8f8982130c0194f8d8c7e0b927c5c1e905520892213c3e1084d) (ReplayFast.packedGroup 6 0x463c32886570d7a1b448c68839923e18041a5889088e3021423884b5123e20e47cf890a907346b423886570da218748d1883901021314454845d0a8122a632b86d10c3a187c36a81c3236511c60428089115223bc8c584711215462e2a4918a88e311c442d91ad234646de0bd853ea36b187c30e91b381a64696259858888e322a44778089010615448d284a3095a23641e184710f4f1e9c3dc8fed11f946be30f80d2a34b468c8d68588915346b48d188a90b11424e849838c915346bc42d91ad11521b4430e861f0daa468c41c80810966034c0e185530a7e469448551afa35a199c45486d123461624313919a915319fc4918687115223f48d691a3235e216c8d08589095a46cc46c87a70a16203c7c851b38112020c251855308e546c623984a30b1146be333834d231e1af28d6c085011215842b8890b11fa12ec29751ab824e06623aec75d04cd46a62839194a34f1fcc40051a5810a022429684bb11f9468e04280890a8e15542ad890b231623ba8d0c5ff123d467e35786390d2946768458690a3370d3435e5199859618ca8cbc1e304a146568458694a3271b341a05191892612cc069518d8112021c305918ca31f1814489518d8bee247a8c5c4b90a591cb63d4872ca313017c3cc8795209a41ac0048210a30f0224243878c9d1700640ff4e4b875a10bc7e84e13809e413a707ce0f036a392a707ce131c1e06f47454e13837606dc0df8e129c9706e40db8e4aa30b017427b88231f9e04fa1b0c29107120d828c1c6650409460601d80e104721074039517f85220e248bed07b0f020d828bdc55d0351349e8bd8c5501ae349a8bdc0df01b22faa8bcc5391f2945de02780a0a2eb10fc03e51738c521af2185c433028e0c2c8925171838e05128b7c5c70b9a1982325c64b09fd45b635c862ea2d7157c35e5169a0a6067a8b3c51f06590c2e17f830b22cb0ee41db8660a0af021c14b90568e7b1cf4108516387660f428b0c49107e9457e099855f0349457630e86d0a2b701940e380d2a2b3201c8abc02d025945561ca86bca2a71ecc2525151809602828a7d04b00323efa8a1c385069a450a8a6c2a705a1452e31686bca293148c0b851478096413a89dc0ed009a44ea8a2c38522870b6c1a2514186a6181c143513f86d6034a89ec2a50396439289dc27701413f0e0e58fc2a27301541e85137828a00bc7e851358a9e1aba899c21100220f9a898c49d07f544be14785bb0c213f0e1598fc2a25b12741fc512b838e0c72894c3ad224f12747e8512589223f4213ec2e50ed21e141c5427b84fa09ec35e5123875a3f42890c3ad07a1447e33186bca23b13dc09f511b875a0fea88cc02303fd445e2da83faa22b1b3c2bd5113809a413a888c0471f7d443e2de910d87460f9a885c49107f54426021904ea1d312b431b42838566127c069427f85061ae413f50c38d9e0acc1c2464b8f8e192a85ec1c7029142e602690b781de413a858c0ef014141be1d683d4a0cf012c05250638d5e1e2c1c643b387660ec4330506183721e3281ec2e505ea405e3b987669fb3152c3f34fd3808a3efa18ec10102890c5618a865906393e7683383e6905b017c85c476380be1d8a363c6a30d8d1b8624186e0905311fc2524827852242c2412c089216d208e242906290431a8c837481b8d463e7240cc0511fb1204603490e8901311f4861480780a207fa402c6a320791ffe35190168ffb10847e946a18cc61a82039c05b00e517ee35285fa8bef1a942fb45f98d4a17e22fac6a50be917ce35285f28a5f1a9c297452b8d4e14aa293c6a70a4d05ae042816a841f017c1074249810e09220b6c08502d905c6042817087d301841f443e780c20f9a04cc08301310f9603083e487db01841f643eb80c20faa0b7c08502dd085602f82148423017c108421380be084a09fc05d027d092e043824a88b3022422c46c38d461b0a296c6a70a5914a635385288d8b1a8c36247fb80ca41823fcc81110091f8e40887e28eef20443bb471790221c5a3f3c821100d1d5641087548e53208439446db90121b6a3efc8090fcd1e3640c90bc8f171e343c547718f1a1dc23aec78d0eb91cc63c687308e371e3438d47d18fbe1f423e3c7df0f8d1ef63ef87bc8f571f7c3d5472f8fbe1cba3f9c7ff0fe51f963ff87e48f531ffc3d4479d8ffe1e7236ec82d0db90eae41683aa8fdb20b43f647e1905a1f823c1c7830ff91fae3c187ea8fbb1e0c3ee47b38f061eca3edc7db0ff51fa63ed87e88e771f6c39d47d98ff21f6236cc81b0db11abe41486ae903f209c3574807903e1aba400c8250d5d1e3e41186ae8c97201c32546dd9002192a1d5c78f0755004e36e80128db71b6c00946d98db2004a883c1b7052e0d82823c05f208d43fe0d690fea11f019c84751058d021a6a7fcc08f1ff13fd60478ff49f6301a47d840a5811602922d6c6650b590876033821c88bb024422e446181221182112c067044908860338220843f019c10f422380ce088a128c08f04a1139e33384e687eb01a41fa414b80ca052a03ec06300f9028e04580a2828b01940a245ab8cca16aa2d9c6650b6516be33285ae8b6319942d844ed8cce13b2274c66709d1139633384e489d7199c275407980c601e234ec6630d391a7e331869e9f2b02347ca4183811a060a1fbc06907ed0fe603483f8a2071a048034fc7876a)) (q (ReplayFast.packedGroup 6 0x49d62cc85aaa3cb16b42d5805523c949ce301809710021ea423b5271878a0f2c01950f9803243e2937c04f014949b61068f168e7b1cf4039526b8f8213f2934c551024248ea3bcc6850ef134fe12d8d3ea4cf0a543c652658cfe1a72931c6810d394986061925f8052087292ec3c31b0d069e09981a6a4b7153c8ca52599b3e36140c48cf09b0715546c15257824649561738771102e1a52449c5ff1125494e0458017011e00a4928c205050d493e28c84e49ce30d3c045808f059639c2926c2d5023e0b9a925c2d505cd49262438704a48f1f6c83d52459b2e0624674483990721aba6cdc1f710f1360e048808d0ae2150268fc08f1b06347c0c4818b1b35347e6c1808b011e33b40c38d1ea4870d448af52418972134a91fc091011a155c918523d823e048c42650118cfa404291dc4b70a12134a91cc4570bf148de269923585ce48ce3b887bea2bf022c0138017011a457c0cf5231897e150a917c017005207fa915c4bb1f3d469e0608027029540168c182869ce3181c1424d838116023c0468d0d1ce2063c6c14da1802e00a41024d23a34e17d2688cd11245636840c58d229ceb40144184d119a2239d217bc2f70dce205a372c6e509a548b625c91bfa37e1e3a6c3d1e109a134466c3818f1a2148ae0c3818919e548a60c58d28a44f0aa40f4821ea44b0a8c91042618ed21f9c13082ea83df07bc0f88660a447021c146907aa443078410f521fa1620d4c82750d589060e941f690d508b1487624383a50b7e0fb290dc2391e2d486606d80e517b93546232846f1aa1485e33986c4a42b116c2c1853ea427127c1fc521185420942415c82b1015483e8fb80d3011a0d12906c4672417119467a5209a1163e42903c5911535481667e815719c542068408528a4070c8c34f51fd84ae47f2900c421082e394a8ffc051026547f604c86fb048d47ee0da80ff02d547e615282d0a3ef023c15580d2a3eb0abc10e40fb81f603fc67251f38c0e02828f8c6d90dd947b602a8032a3c7076412c8246a3b7167c8e7c6890cc146ee24585b907cd468e06880bf043e006c03c51a1838204240a54891892e2242396c553012e11dc3968198a33717d48c7c35504860cfa13cc27901da0282493c6b90d6e068a491cffd0f0d23be1b382db067d216e1cf913d0b1920862ad86bc88e3156c27241378d061a72098c137003204c21ecc4710fa220841ec91a320f120868cd872f0106463c42d80850332463c42d88211246146c09388ee88e346848cd8471124e1a8c40f519ba39e463e8c7855d1042248c331919a9227196c2d5490b85560e1247ec56f08b9236628d91d891230ed41fa48398e620662282c66320610f6648988d90a0a0f6441089230f4f198c8f545058ab6242c47743d987b220e408a88d90d721aec8ed865709ca23f447784b70a0a1e9c2a784d31122180c8f147a7921646ea1ecc83907b2138c3d3855310b647b448951ef8c0a18da8f6c8211246198c1a691eb8c0a1af28f4c66323cf0d4c818c6070d791e9e1df80830112468423a87a908e2249c351880087b30efc46c8089010623bc2a787a720610f3e1e7801d07b147961d783d0a3bf401c32a85aca3bb0b543b882e4907323648ee88ef12162084491866323be1af441c8821124623648ee88ef1216198c8ef86bd0a9e23f425b850523c6134c1a6812710b5478e23889270d4647863de881ea3bf23648ee88ef0112153c04185fd07861e9c23a490b8a8e468c2aa855d0f9a242c42d87b9078612e409384d4a3bb156c273865723b720848038922a3b3155c25f84e690432084489452f8ac614ba8dec4bf09d52086410880d0c0a1f2c8d18665237a154c8cd885aa37b20844078471124e1a8c8d0878ea063468423a502983e60b9241ac6010bef20743f685f69043208481488352062475c47785152379475e1e484eca06311c48188926906b40a435b91a30fa220d48de850308e2249c33584ad0c5e162c30585610d85475616a835b05ed40a623889270cd623648148694a3a720043f985f88763196c2d685ab00aa0ec41e850298a1623f2410c8212052153c47751d18ac2409a814c8212052473e2a9885aa05340a448584bf1042151c08a8471124e19ac1a6817b0a7e158447e8f97101a202c3b48f99238a472c3b55029822a11c44938085011240a440687690f960b9c324852f0ac623f2814cf9711f9208608a80850106208448591d1239e066442d855d0bfa0d348e9902911dd474e2fe80850112462c25c87cd1ffa1ee417584d503e60efc2d98912a39f20844858115010a022439591cf0e4d4746410890b022a11c449386a3010a022440e878f239f402c7fe852d239b19241734821a31e473c8d0811508e2249c351881f0e5e15542388927010a020c0cc885b239a05ec41085610a7d473e08a8471124e19ac25a84bf11de23f4816c507205947361aa8555069a05ec1a086530d79472e1aa8340a39315648db51c78e5e207a7f8c3c91fe1471616982e6a3870214044918b097247063e691bf8f72134a8dec471124e46363358694923f16742cd8032915312fc29e4471923e463c238890b0aaa15c4454918d0a7e1b4436b864d06621af2868c6570a793ea616290d088e311c4353854b23423ea28c6c4710f9e1fcc8c7918d0c0222448ddc913237319948d6c34b0d7922a623887cf0fe6) (ReplayFast.packedGroup 6 0x4c5e3b882ea9bdf4c5c1fe8025004200542ae855b07a24c9c09a8deea65319bc34a53278042005409a806900c64c9c603841b1bd14c9e2078401180937be0348063181a37dc2028deea04b40943495325881a106465d5323981a103460853218822103c705531785de4b162b08586a0cb41947b584251ed9419620d841d1efd22262028411081e3dca271c1db10590bbe44482ef09c6103c20880651da2054c734503f804200541a9812ca0630a548f14e5b881e10442058f8889c72224177806900ca138c72e81531d89336e14a906489c70bbc21283df80d2019476481531cc10bbe44482ef07fa01a403183df19b6332c664841309c632ea66dc06307fa336c66b83ff09c6330266dc06307fa101c20084e3197d328e415908289c7138c2c643df9112019403183df183e32bc0aa8c4e87bf222466d806900ca018c1ef8ca3081a30940aa8c5299470f7c0328063185e055462e4c93999e100466243df80c615fc5b98fb517da33742bf90310696018c2bf90310d7231645b980c901720f7c72d82d119450f7e0338063190601a466580d90106019461581af0192008c147822f07be095c1288c9287bf01641ef8fa6a063018c5b9806919960ff435e8cdd2622100c6604fb58172005490f903121613b1e11392b6994701a40318ca29cb701a40318fb5072a328e6518c9b081a327a728c025002a199c33283d489c7009400a84e307a1336e0318069199a336c2068cde91130bbc03480631ca222242c08ccd19be100c75e8cc291130bbc7288e5b1d8e22241ff8021002a40fc0318cc491130bbc7288e5b1d8e018c66c43df87be2222920c17b05b60d02763c0630812100c75e8cbe9cb73944177806900c6332472d84151d7a32ea761c6872589397e2a492409cb739440318069199d394603480651ca2105c2028e5f1cb6054c7614e5f80d201942c08e5f02a63b1a728ce5105dd3af627092da9ca3008400a903f00d20194728840b1cab4c5c7274e519caa39440a98eba9cab160472a81531d794c266598403194d0ea631f82e6874f20343b4924a85e70bcc21084231efd0bce7bd84251ef90bbe034806305de301c1798df5084637ea179c2ef00c601a46038df91bf610942c08df685df0bbc2058411081e382c70485811c190bbe0318c0f00c601945f98bf702aa30342c093091815077e29d929e83bb077c0ee86dc801f16fc14e906b0f2a0fb400783a9074e417c17982ef0d221b74405423f8eda1d2c11f531f880632fa98ec5990b594b5e96b8c86a6370d4419653198ed20baa2eec5dd0caa17627a4c4051e9139de98c8e770316349298cc18f030e344a98bc1531d6d47ae33291eaa62b01a40328e1d029e3692989c66b0d854c4601280150c0a0f4a95fc685257d4c3e065802508b94c36406876905c930ce6198bf717ae06245fa4c33a61a2f740c58c32a61b063c0c38bdaa6174bec654530980d2018c983cc110812301a982c06900ca018c617840918494c0e034806318ba102462952d5869a4b52980c6050b554bfe1a782cb073d4bf603492fd0816105c6f452fd80d2018c60383ff18094b86032806325c14b9e973886ea5f7102c20b8f44a5f3081497bc6090d794bd609184d6a5e7019c0328f0382ae057c70b427d85aa09f2712c4f31c493b6676c82331e054bc61138229193d4bbe1aa831ea5db38ac63681531d294bae71a81531d3d4ba6033806500c64ba460c815d1ad94ba6033806302ae05445fd52e791da083444f48a391f6228c1068870a5cb32bc0aa8c1ea5c335c49708c0100ca018c971c14d183d4b860328d7100c6313a6b8d2e102a605646b852e19b3e053c70c52df842a1c3409f52dd9852053460552db804200540994eb182a63ac262dc06500c630b462d814d181d4b661ad87ff106f0e2c3c58836a5af089c65152d58ab205ec0d152d38ed20b9a6bac15302b235d2733c4111ccd4b461178c62a59f312c1178c4c9d3308c411c8e98a59b0db4965c3490735222e0fb888aa593156435e52c780ce018c6d78d9904622fda962c06700ca0dec16d831ea58701a403280631c7632a40a98ea8a58308b41148ee4a57f01a403386170bb94af60348067257716642ed50058d6a401295ccfbf003608721b0c1b106c14ade147882ca56b0944959c2db25630d2c1a052af83820512956c55903514aae0eb92a9853a0842953c55f09c90aee02182baa093012482452a5803a009401580311f1e13a2951c49f07e93a96752822d1d414a8605f80bd0d9e189294fc3af08c547f607e818b02d91be634386d282d740bc10e400384ae1be40b58003001a47f237cc7230e421d4437c8247000a026294ec52502e142fe0df829f217d47f614691fca53706d407f813ea53301740de907aa52f0ef433052958a763f72923c29504291d4e02983d307ae138422442bb81d601e2124c0890be2076c1248211248e1d1a124c2bb04921d4c923c7830c210aee15d92470c214a4e330929189360ef422e528f90021fcc2f9528d8fe61f3a945c7ed0ecd4a260a2831e91df0d244775287823e048c4bf4849823e048c42450e180ca43823e4c7c9032d4a1633f9006a5070d2435e52818c2e1a14368510b8cda1a42223c4472216112a93fc04500f549f631e863f246d49ee2ae8588a4f31a1c1b886d4a4ef19ac34851518d721adc0d291510345))) (q (q (ReplayFast.packedGroup 6 0x3a06322852c9b7b181c30280a10096013402186eb011231ac6de81591d2539fe0538d459a8a358e077875c9a8b181c050801d08ba123c3ae4d3b8d721adc686c17b193b14fc32f83448ebb1adc2c446eb90ee07dc44645d9817a02fc128803108b9029e05382798c0a245a053c5fd0106021c35280a70bb209e40f986af0eba4d5213cc089010e020c6a086051dc61bac13c8f2f0086324411b88768dd7021c0448ee30106350430286071e52327407586ea993b020c04380891a82028402186eb992208cc43b45d9814e181430380890106399c2ec80bd04a2006c0f186eb01da358469d8d33045621da375c6050112020c3758d3b1a8a34ca375c605010a022407580a5193a067437545d98c0e399c05386051a1a17641008e7e8bb3021404180891a2a07147338d3b0c520a846b08d6304a216ec01181f107b2434c24e85d89cff020c0448d331a7618146a2cd45044e21da73dc4a1055a034a686ce670c0a028400d8043009a012c12882a10dd5327664e8e7e8dd702243758c9d90ee3274635822d1dd13276113822919391bae6e48e9d02b231fa053c6050c0e1a9435c85fd014e002c00080ad010a022404180870932117422f8031003a0ebc1de83b50a76081c9ac8d0d1cf63a0c74280a1216209e40758e871d0230e41ff823300e61bac82c83e726b716448e95359810a020c7338251017a0aac15680a1068234646898d0b0cb2177e2df85df07b14d5e24e8e4aa6ab181c302888ca6a7196419f5351822a0baa9a7c5190b0944660bd9118a69b078410e534b85b60c5a9a4c12324754d1e32b9006a68b12fc238534386e21be29a0c2a304454cfe016801904094cf61a0834706963fe299dc2fd04414ce60f08220a66b19742ed532f87460fa2982c0ef0145491e0ed9246a453014409a4e799eae3d8c2f88f2a9a2f345c9148e78a607156c27352fd8cf219bc33a8b60a5b703d42c552a98ac6439a90fc40b1d793f6e34485990ba90bce1798fda9fcf0d141358fe68ffb0bcc66c87fd19b9396e56c812712e10bce72d82f2a21303ac88451e78aaa446625f853e9feb16840194ed9870a0d241a24e6783d23fd272aced9045a3952728c93903ee253262bc60705a12da62ae91e6920717742ea8313029523ee151821e8dd30a440748fb689bb01f403d80bf081f00747e8433585aa1ba202cc5bf2551003e032800f00b2240c19a840f082239a219ac06500c630ac2068c2e801f0164481800f066a104403281591c450cd626e806500c601644818b6911f64c6c90f833517b20194031805909ba2da448188fb26361604616932f182a0364617834b18ad37be2928c2698af018c02c806500ce306448185bd091237bc60b822b03ae3b1c4168c1d053a18ac61848fb87fa4c4496d44dd80b213740328063260a30a226ec90300b201942058e6680b3003c0a784dd001e240c0a6805891db152425c84d089bb4c0c97e91191206003c08a806700c64cd40a7933909ba312c62b85bd0b0223ec27b8c5a89bb0ff4988814f07fa23b428d84dd1ca2009400a86bd07a64af43448349064d23b6012801507aa23b495e86990a4123b60338063267223b42de8c4a91db048c476533980c6317299bc3930c6d4cd60a6800ea6671b0c7cd8694a607003c0a693029d8f075c76353039206102c981531f8a76060a98dc5830d794c560ff85b0866b0214041808700c6487c5ed833517c5487e05c8015243d2d96309839316c934ee04180891a754c263db84d0a5fb003c0a792fc9a2f063c0c38d16a5fb003c0a88063001e053462c5119801e04549704fb58e7607e275ed333082e10747be4e5784ea37ba643c0b9002a0282481c00f190e045498a89029cab08a47734def802a4462643c90302b2003a5b2c6bf0709240e0318069001e019426fcc25029a314a1efd0070cae139a177c65b09d5092631585dc801f0f7c75e806900c6003c629805980c63144031840318b9003e1ef8ebd00d2018c00793091951003e64383df1d7a37bc177806900c6137c481800f1976301c667806300d2105466481b300b2395435e4059819201a40318059004618b43038627261e326c1288cd1198e0a3c647848d0b760922007cdef1d7a0f7c48182ef190e1584034806716ca162400792db0b7a13dc47d86270bb9003e6f783df09be3af448182ef0ac216247da8e57036601940318c2f17e203640074903804200542c1855b0aba04bc4814b7788124c7a5b2cebd07be37bc26f8e570d79240e03192fd1815137e0318021002a199c0998b64801f020c6f78ebd07be0bbc27b931b0912321c281806300b22dd46088b77198a137c1ff8cd90d7a240c007862719c14c6e031851b198a0f0c47152db80ca018c6118403185d395e98d80630806301472ace571caa4b6a98dc06318220d3472b4c8787be3af4034806700c631f463d8403190d395e01080150259395628d931a89bf008400a84df0aba04ba1efce55083a395c1ef53339ed2108c7b64e5580d23af472b80651ca94cc630292749caf10442028ebd00ca395c0a98ebe9d7b37bc17783fd00ca009400a8ebd07a2138499884111af6054c6d7533180c60ff4012801507a213840328bf3182213dc28d89030bce21c2997c06500c606cc0de8c14a65b1e2c1c54ebd9bde3af4034806300ca4cae6038d7302a63692993c34d0305) (ReplayFast.packedGroup 6 0x6545c8924b0366036414d917ca7c3180c52a53df824e090c35285ff103e474c3de86450a2a134a0d3c34d02f6069a9edd0770bb24f6c22e803124db0944150926ca7b703449b4c2d126d14f562478588a6c33e841334dbd805a00bc6de5315812e207c3d5847483e339fc0f8803125270ef41d7931483e311740f88fcaa0ef4d8483b854f25254f462a98984a6f7154c4c152938aa64f44332897ea0ef0d2c048936125264f8483b911f0a6a0d0c1a2865d05c20b6c9bd93d50ffa11740128fa901a64f6c14253d5a7c24f7c1c2537b8176033c22e801d075e413c14385ab040940a616a9028a0ef41dc9bd93d516354dee9b0907706964a4c9ef937b27a2199455d537b8d4a0d2c226855527a2194c19f83550bfe207c7d787ab056a0a1404991b0a4a33ebc30591b3856a18c283bc34b26c24a4c9f0907726a60dfc048855526d6117401291b2a0ef4a4c9b0907724a24f4433289a0a4a34d841a593e10aaa4f4464e86530cca05fc19f812727c62d5a83bd36124a21a942aa93d10cca17fc4d1907727b14946352834b252602442aa93d1193a19940b4817f0bfe20e4049828524a24dea9f1d3950a06141c2888585091e12b425988cb241d4e5693e9394a6f716242478fa892d34dec4b453e1817a0344162845d050a007482753df85964f761408285009a413c9edc0ef0c6d1b8e1ad86e2a7b3465433589a4a7af440c28191cca5274a4c9eac66527a1408e8118690a7a711749cec48f093618ba6d8d39d08b936566ca8db10312340a9e8c55523594da62479368a79f131c0c0853ea78b141c4c5536d86da4db436a853511271964449535f891e1172949c24326c20d2c22693c5279a4a4c9af53c38ede1dc43de86af0c8213529afd28126be4f0c58d535fa6be4de458c535f8d4a4de42ff899f26be2a62949c6630cfe493c88f86d1066e14cc94953cd86f64f2e34386d4a78b090c9df9361089a4f1458f8b1b16164de435186750bfe2c6435791d30bee1dc42c786470c164dfc58e919505ce140c2858e5b095a15542c253c586964f149e4c555223d4de62ff9378a78f140c28385110aaa16142568ae6a3c3478426b53c5a6c2155483b93c30d4a4f1409389a3131617fc8db53c58d4a4f1459a85ff096e46fa9e2c6a524fa17fc8ca53c396ae2ccc81689a0a7830b6c8ed53bf876a125c22e53bd8882012422453618ab205ec9b05145830645129a9d3530da94eee25c84b716514ee616d8379067d494600a802324a14ede16a930ca76b179c2f08a06a7674ddc34a4d13812200cc0968d12a763033c1c253af820604b246ec00f11b922ce00788b2a1270d6c84953ad805e007409953ab822a0b9a9d4c12305cd427684e8694a10b048c84253a7865a2eb29d2c67706b61b129d1c6710d254e861de8462a7173ea431948038d4a1644336880327154e7e946852c9d0320748e9900b1d014e761de83af0b5507c60f881e30b594d769ae8830a737141c2888ae6a7330c649cbc1c10212060a9cac695272720349c8c7690f6e47329c7c64909a51b8e371924aa71b1a8c99e538b901a1a4a1d4c7e70f1e20347fe83a90d254e261aa938782d24ac29c2c59926fd471e8e3819aa707478426a5381844e170a9bfc6810ba94df63b382e4a6f7083417c53798b22474a9bbd31910191ff633f915c85e70bcc3fe5375824e26629b5d36b22b940b625b902ca6e73ff43e65371824242129b7c01d04094db636a936b8c9a1af29b4c49b0c654d9e1648288905720ac34a45c187c217029b2c5910c1a17ea816c12720594d8e1f08df6a6c314fc32891aca05b19bc816535f824e4d521d3c3a71f21424e8498f90a6bb203c841535b8d5e474c3b8864705cd4d667fe82e6a6ab1e3c7fe924aa67b1f9c4069082a3a71a948e94fff9ffe0baa99dc127255d4c7e0078844a55f135c94ed23305d549ce00788c8a4db0ab4318524f8cfe1b5290fc103026947368e684d29073049c41c52198d4647ce3359194a387422c34b51b78cde46522fbc6a50bed000e1488002a0af154c9395005836e415a752c6b120093a6674c8ea4a30b178c936517981d20b02396c6030e5944660de91848dc3038c37050c38cba4cf2832c4a3243d416615192b896ef10445bb4889911241927f2c1b925393ca607791f28a5f12ec2974247852e091a414c0e71051209e0728826904b120c412482380c2208a774c55b249d3b8e2ab911883d707ac99d4e9d838a4c7a749c109255d3a1e07092189d070d6c3ff4d338396430a697c5492385224e1a48fe48dd7180c44945df838a45e2236c0a70106021c30386050aa6215c2ef8d2f0c0e029c302855310ae177c04280871a8a126422f845d0a7600741d78e83216211b474345df8d721adc73f82790bbe126422f845d0a7600c41de83b526b109e62ec8e7f0141029e05382790106022430386050dd6080469946eb8c0a181c3754d1988be117425f8d13875e13aa2efc0850106399c74280d10936125c128803103e211840bd853f1a16346468986570bbd3a1622f845d077646da13cc279014e020c04386070c0a34be10086eb1a5d39fe00d801d1b7b0944068845c84f3181c73382791cfe0344156845d076a36f273fce6704a200c422e849b092e36f635285fd0112021c2ee935b07b1358e35b86d10dae195c19d853e814f029c73f8d631b79)) (q (ReplayFast.packedGroup 6 0x69e22681f10d621adc3038605277e09940d393cd08da1ff458d897f26d62c720d3c26503e2181c35b85fd089a069c4008b2726f61a8c4c18a3f012e421a400c1f10c0e069c13288010c0a25fa400cb8b03e2181c0d382650c0a1ae42fe844d0d4a28f458e85530f1e3ff44008abb27be29fc6b1d287249520063528553103a1fb404b88010f5211cc25190211a8b07dc4f64b8b84ca07c430286070bfa2e2a69dc80d023e4c625c5d3bf089a2c7c51e866b0aa64f6219ac0f120b109960f886050d6e1ac45c5846d0ffa09944d093c716ad09960f88b8b0ffa1adc358846d04ca18144d1930f01220cd23fec6b71a763a1424d8d62866b4f3494086050bfa0cd435b93691a7646d46b1446d8cfe493c3fe86d108ba4a441dd853f06721982132c551030a1a940f88b8b0c0a351423686070d721adc2fe878f1ffa099409393cd26d92e2e0f886050c0e11340d38b8b1342181430386b70bfa15445ac8a55012e1a8c843c8010f5246c264ed23509ad2e2e0f886050c0e069c64e854f0bfa2e2a73fc2d51ca20b9264ed08703e2181c0d38d4508da1ae435b85fd04c920e63f4879884cb025c093854f0d4a4f3c2268801103e20e43ac87a90e5e05a4239819b0a7e32740d680e70776090c7338e7f08ba4de41328267026a11e47638ceaa10f07c430381a7276e1a9435b86050bfa29644a6854f0f1e3ff440f87bd024e421c9eb8a56a10f153c3359086a76f11349db53df85b623bc1b386830642399c18b53b78d4a181430385fd14b24edc52953db8036423a9dbc54f26b5069e35b81a71a754da60bf837f0a7e195c36a533785aa19ec36e45c18b2218342e051d38c8e17ca810c6af0f161dc4172864705a6474c2f982430c160cfc31a83552041427e84f8636a15b42b431b507785b61a2418d47178f0e1c5c0b34b8b9ca208049438b8a9a1b4edc7c84b8b85d61dc435781311715248e49182ea972f48d49a444cd8a0646520f8d07703e24cdc9b48b97099a34344bf53c58cfe1b42686d07703e24cdc5cb84cd16364f349df844d26d617fc3529281089a2c6458e85531a194dae94085ff0d4a28f458c8a7f0aa6025c33d881f0f564f125cbcdbd252513360f89369172e268422693cd26d24a0426685ff25021a944cf89a30a9e3432266c5ff066b1a944cf895d0a9e164433d82d50f1e0cd48ca8ffd099a0b9a9b4c559069a4dac7424b9783e24cdc9e6907726d2049c2a893e1030a295454d809724962e5c3b8845d0d5e00bc00e80a5026a2dea9e3c1270aa24f1c9ca5369a0ee07c49e6844d26d217fc35285510d5e207c3b887ab024e15449b6809708ea0f0c9258a9d14e24f4e33f937f8a3e401a9b6d24b14454da62ff86a5024e1544357877124964e542838a88a66f0d249b64d0d8b22200433f87f30a671b4430585f283e341dc2998547266e07c468693690a66153c4bf53698aa614ca99bc6651b7a4a0c949453383e2343483b8533266e261c3518983128e18049df844d10021fcc5c9898112fe36f422e848f0936477299bd07726d214cc58d907726d214cc0f89077089a4efc9ed85ff0d4a2c7c40f88010f561fcc5c98a3d26fe0d242268b1d1632447c04b86810a6a11cc34e834309464cda9bfc44d0bfe1a9440087f317261f9c41793bf163a2c6455d8663172e11741dd83bd27824dfc9e98a7ea7b717fc58f866b147a4f66352881f0f56025c9e2c47508e6128c9e2517d8c1645f29e2c3bf0fce20348ca86930a0610642208ad8a2fb0ad431a453383e2343483b917d0a664da44d04533a0ee4da483b81f11a1a45f49e285ff0d4a4efc22688010fe64f644778349134a268c5c98663223e267c29985350d020d141a1865d06d205ac2ed53d98d4a17fc40087f30fce20bc9df844d134a259c4d18b930cc62e5c4cf845d0d020eec1de93c10baa25749e9c60b27494f1668693c4a7930b5417253c58d4a17fc9e293d89a1b15641a68d0ca2fb41dc9b4907722fa4f8409393bf089a295404b8b590d46207c3d587bd08ea11cc1df83c309462bdc2208b330a0612dc269529787764a5a98bd3170d5d45f683b917d26d336f49e9535b90021fcc5c951dda63a177431a8fdb208145f60f8907722f947161a4911ea2fb17fc09386a50d5e1dc48be91dd0d7614d48e28344a3bb477435285ff012e20e40b48c9d0a7e0d241dd9293972e11728eec1270d4a17fc40087f3103e1ef43578771089a296452b8b9327ae294a8bec5550bfe45f4352881f0f56113404b91b0a2fb296433586a50bfe421e8ca85030a2216142568a309b7b00c400e9292972f034405f93689727164430685f2906b45b431882a301ea0b422fbc4ad0c5d07c683b8dbd03e217dc2a388350aa625fc0d3cdbd1cfe09e40d348358a9e17da328c34d02f614fc32886bc8bef17dc83b8dbd03e22c6c7338243277e11343528a3d26f220d458c860b0bb92d8e8ee86ae8bef4f6c5c98b6320ee36f40f88e67277e17dc4d04b938ab205ec94186510a7d17de121844d0aaa4a0c328864d0c9e14fc0bd85ff26f217dc843899e96c74f6c83b8dbd03e239fc0c2813516c62e4c1a493c916ad2e4e121844d0d4a049c2ff935a96c711349ef93e1024e09e473393bf0aaa2d8a5c6c34905b60d9c1a04b63870e4a0c3288b6317262e345cb8b790a7e1abc0308489010605a419d87310ee2) (q (ReplayFast.packedGroup 6 0x108c6545523954a4652a90c2dd2a4142c602790b0aa1702f405f8624957b2af4a85552185be00caa8fc6250c69547661784f7199d546e007886caa330ac410f54798cd651e2a8bc0cd0c494cce3359332942f178c50b55158ac254020b9c17303452af6119822718ed2ade55b8abcaa2732cca88cf31045a3c5aa87c4bb0ac64072a86c55f1f1e00cc09484e6aa173c049608c98aa13014c09955078eee20c2a82c55d223d540e16f8316a9f353e47808231193154062ac853ca9ff2304a7ec8670bc622fa80ad015274953ee04e81a4a8670cb4a194b3d8cda2cf2a7cc22f047231da92dc50724b553c62ae86bca6bb4d74989513f86d244fa55ed4f115792ade28a8ab6a9e71454a7954f7898a1172a7ac49d089128ee28a8a3a956f143c55b54f38a1e2c2256fcadf0a26142457454f18a122b0aa77c50b149128ee2878b0e945b28b42888507145d28b651d850b14594e6e9cd8add0a162c3a588caab0a162ada56fcb110a1a2b7aa76c13d1c794ef622493bd1f7d53aea3a81a6a9d3152c3c74ee3869a12fc0bd93d900623b8aa73c67316753b8e2ae8ee311fb23f42a154e582f6249aa71c32d0629538605e80bb0709483e25584b3241d537e2568448a9bb04f472054db8ac249eaa6cc54b2329535e1bd8778a9ab0dec37c54d38d461a9459354d186b60e2aa67c17b29095336191869ca99720c49d254c989561632a63c51f20f15316341937ea9871a049bf50818cea158c25d90810d8553062a5854f162d52fe1a6837f02ea0d02a5ec5750dad46d62ae91b50da1416625c9058a84b0df4a12833ea97716442fa528d85aa4a3490453cf9ff60e7a946c503279e139a295c5f3251a14aaa0fc6a50a96507a7fac59f1fe952e609c92eea397158c8e554b78f661ce2a5ac4b92397203440587cb1f32472c294482b8cd620aa935d26b10154f7e1bd868727bd52ce2fe9282a963399c0ba94148ff30b5433b87f8a95f1d543c254ad8c2e4a04318913d0c5d52ae07482931f4d52a63528b62a94f48cc26a53f385ce4fcc27e53df85b64f7c9a554a5864649929d4c2d52751528e0b482d306814e3e3c790130f724e3aa50c67528bd405680a93c8a93f1a9c3528b42a93b0ab4807549b8ed21c52a4cc20d0b85525e80784a1249d525694685f2a9274f240fb8a08a463157c0bd9230a92307dc4ef548f82464d52a46c13d1489522e33f9202a7c317fc9f054898c6e43b42225487a2ca0feaa42c1a3034a520e0258132a9030ac40b5547f82463272a3ec5ab28f701540ff4e858d4a3a12a3cc6951f361b12a3bc10d028d51d624c845ea8e705a4a225471803600b4099546f8c92504aa36c055206f40dc1e8546b9cce51a6180833e92170d144858340a8cf19cc5725465805a00c42644b9782462e5aa31c2b925b151860f085daa8bf1f9c41786c2a0030db4800545d893211727f6c3c31fd914ce2b08532a8b71874254862ea8b30ac410e545783c64842a2ac5150ff946a633791a8a8a7181498e54518cb21b4aa27c3bf289b18142d9544b8c0617fc5125449878623b2a23c6030bfe28faa22c4b91f3d510e00d803107a1473e3328599239d2d3e3528b4ea84f467c3b8942705c951062b08b8aa87f50fc2f085e313b550fe56d85e713dd50f635386a516292a06338866d150150ee16a867105e950e615c838aa86f023400f942ea86b0b8419f540785a619aca034aa58cd619c43368aa4a867051418a543188be126424d93c4a85f0d041a1808f05c30b841718032a0030d0c1a0808f0cb24002449c893284150b61b68398a8571a9c3528b4ca8531a9c3528a94a33f205c8cf54278c8618fc8ca500186da40041a19425855a1b4aa11c33f1ff21982a10c36d0da9507e40e900b1f3d50761d7845ca83719ac92a52178cca0b842ce866094c317fc3018a60a3371644306919b242d50662ff860314bd501625a86492809505e32b84d9200d20de41b86c4a82b0d9c16d9288a82707dc17254118ac64c4aa07c219281b176c2eb940b893e3f42a04d3a506b620daa03c11524a950169d584eaa80707cc8384b4f8d461a9c5a7540185b60dec1a053ff85b60dec19f53fd83ee4f22400c6a710014fee3c2838ea7f316642d753f7823e0baa9fac25b05d54fce3b487c2a7e30ebc2305359a6b218e43219254a7df4ddc34b53ed823e4eca9f5c55323294fa69268a24a7cf181c8d653e58e561cc47fe86af0c860b9a9f1c6051b63123c6d85319a63220ba810c4bb0a4d1b8e08f81cf0dc5344e1518630834f069c689855b20414f7e733833ea7b30d141a093d7855609429eac2d524a94f3e08a9012a78f0d2c0f84b2f8cd619bc5974f69883e10642068f68a76f155c25f84e523b20ebc9cec05307a54dee1d793d508b94d668ca878f0c7e4d62689c1a71dc612fc2ab93cf27aa11740188025003a344a9bcc0e51d8d4db62ab84bf00aa014427551cba04e05a48e54dbd8c0a36f29b5c35b1f5d4c3e302862ea46b198c16d86830cc14666302845f08c2123c24d91991b7946c632c85daa28b18bc62b8634a10f0b6c1a3427d86b609f282cc4bb16211d7625b8b2c88db1d7431741a7834e11b435b9021a7aa117a7c6c7711f193a16300881e9b0f19b48ca4b8b8c1a19cc36148018972361a3fec123272911b60d3939d08bd0996326864f0ba907c60c191450685) (ReplayFast.packedGroup 6 0x5647104eb18cb2195c0bd91c9069a464a721ce431d6232c2a24c355286550a60bd93fb869a0d029fac00f119549ae1aa882aa4934f848ca51f1824e492a8bfc4b709f545e69359328a10b10147b84ff78abe3fda80ec55109ad3f669d295071fdd3e760a7814d18b93e068f880729d9f35b403280631af608c45f946e58dca1a42766c607059618c275dc80d0f6e3faa75cc06900ce019434495610cba0c7a177c2ef0b613a3630283c924e907be15681ef25692a9e2e89518952b0a4c8bc41fb8c1207ea457c089249122b60d8917e8c4716fc7ce805884bf188c354825f04c24fea311c7e70f1e1e147fe93f5071d0b2616482c301a5109e456855b1506188c553842710022a542ae89612b1a4dc2456c427100250a454a8623154e16342818a8d0cde22bc4b0854d115a0d241a58a6b144a073c8ca811f2766097484e48ad884e200454a88af12c215345468623154e19bc2c6850328524dc454186670a321af453a85fd115a1e3a457c42710022a545468623154e19bc4579085150522be1a6842710022a54546858d0a0650a43118aa70cce146435e8a750bfa53a4456c66f101e564434848018aaa55e2311c67f100229aca10880114d6188c456851b15062a342b08571152a152425b834906da4d2409194a2900320044b081cf1d19200631188ad0a362a0c21388af0b1215c454a85490a3e29d428183c31d72447c1a9944b10013ae62a485fd10013a3631188ad0a362a0c21388af0b1215c454a85490ac22a3425b851f0a06198c09084d30f6a1efc80587310a4e066c5418a750786119c04b8ebb144a0f3c30491ac915f188c4568a8d0a362a0c25b851f14ea140c21385470aaa15742be9587152a2584a1887bf0242073c1e18731032a066c45785251b4e3ae4550c0531fd204ba457cecf08ce3b2a456c427115e22b42c6858b0d76151c2aa855b0aba15842bb8575152a2a0c4b08a8d01a612ec284812109a61ed43df900b0e6214a42938169154229ac0e78ecd08ce066a550c36d07360b2480046238cfe109c06684290ae23a3436786230b1a1aec2ae95828c473a343118aa108522a342b88a950976158421385030a3e146c53a8a832b121f0c80e4e8d86fa403a730c59f1fa110a633f86d10566493a213c4ab094622bc4568a8d096612b453a84290a1a46bc30b857715420fe41f08e610cfe401c28d8a8307863fb43dd879d084e17944e54e61951a29d42868aa72b223dfc7c08ec90a423a348d08e6102a60534a8e8dfb008a01e2746cf811d1a479c54a845f0a4a3dda762c5870ab6157409847c58a32161a214ca8d095622bc45684b32b2a2a9c21485810b06148436b866706aa55ec5358f9727ce205c512878b2872272a214ca8d115a22bc2559595154e19bc21485770b0e15542ad855d152a2a0c9b88960885329d445688af09562a342869595154e564433784a302923f6436b87790ac215c455083f9152a0f8425d8ec51cba13ec0a987c50f3a10a27ecc4b30a1a12ac45788ad06aa55ec5358f97101a205c3db878b1fda51241c68a830b0e073c3338fd912c217f4a25959786a653c2acac4b30cfe403c9e2957b0b02480aac9c6850c461b4aa24c5550ab62a54a248a829fb315c454a94291fb1564645788ad0bc22a6c550958f8c0a52b43bc558d8cde2a327f6c54f1fd9562e02983d0a9471ed43df900b0ee214a4a5182e6ab131edcac385890ae2512454a55878a8e0f0c26855858aee1622ac1c6d3055a50941a1810f0305560608f9254a35f18748d7557f8c3a034aabec57522b955ee1ba837301a555e62b88588a85b0d24a1650ada15a18ba9b3c09d26cd55de0278053033d55d604680910a85332e4448cc119963372ab9c6570cb2044aa1bd14b05e5450e1a6808d011e03040619143286d55c607580a0aadf166c1e385aa9573152c2a78ab88007036c0015535aa6a16ca558cab10c1a2acaab6c159029a3072ab5c65d0caa0c62ab4c50f0a2e2332a73c66b29cd559e2e78660aacb0d448bd556389721352ab0c6890bb507ee2ce81fb0b59557e0d481a5020647fa8dcc605237155762ce9548a5fb00cc0bb942e967b4bf459e555b91fa479aaacc5e315614b8e2f18ae496232c442838511155935c66b88c4f25c63002aabc6052a613c9e1e384c109d53b86046808f068934fe7938d3f1dc15556a858634aa830244aa0555383960d02aa8c04700f5553e05b80c305a1284e2f385e1142536f66de845caa8f0344aa3546d8c0a4cc4a36931caa9b012403d5055819a4152aa5d50b2299552630285acaa8f02fc168547d86a253c20f2c65d03ca51f2745c02d1d1555165968457167d550e02a85aaaa830ebc019553f88c2166c1d785b09c3f387c6d58c0d02a635daa9ec2cb0511387e62c8c2b02b2387a62cc14d029e3162a9dc32925fd54e6318953789565402a9ac3d10b3616b28b8c31b22e20c5aa99c6050cca54c61a694f0aa5f196c2a154e7a5fa539aa96c2af043d54061598624a3ab19dc8ea5059a73618049c64ccb8806332a7e5c32d1ebd05e62ac84c702f223f42ac95010a7e11740bc8fca8ebb41643ae8b16a57b196495e82e0aa57178c51942f78cd60bdc8c65319a6321b12a94c6892a421982960c5ff164d2c06301826893cf2c042f189e6957b2af463292c11dad08f60fb823caa4f043433055258812))))) (q (q (q (ReplayFast.packedGroup 6 0x140614b825718420e4c8e4444f985a05a4a2592151bdd07d628c855b0b120fcc26c81cd01b206441c38e93242a07d40d681d30e6a1c7487f41f581b256ec74981cd056e00f40c88083070e156c3338c45187a30fc0d98061074a074c39b87350dee026412981170db607540fa8c352b3616a494142b782b20736add81910ab607342c685190a360adc22785890b1a4d5c2d184539d262e34ab6444f8ab656ec0c881cd0b1a146428d82b70b12302c9ab9306856f16242c693570a061584049956501b20e1c4b68977056e302c603847d089e2fcc0d781d322a61ce2227c0d91d2642ac5fa80f9035a074c39a871d02da148c2338c090857126494f42b78cde210c06c8083006a054c15b81d30e6e1ccc3ca86ef00e610ac4bc880112de12ec2a584fd0f861f1c3e5881520421a44233844f08a6178c1f38df4885719bc4159333231a0a7c405878d0f82122c28042b78cde06c44158979100225bc25d9178839b56ec049956503220734215856b056e06b40d993af1d26364215bc0d92b7606440499565039a10ac2ad80350ad6161c28c896d07e613641c3815300b6020c33381d30e6e1cd439986ef0dee01cc04c879d1d26479c90a896f0faa377c7008b85089e374c15b878c8fab158c44989788f3b35e46b98d7109122e143c682b71add15ae0a98581099a057c6bb442b8856160426693208857156c2c38c0f0a3213641f9896d180e13dc5f98e9317ea479c90a8d6712dd073625180d92b76024cab28191070e0efc0e68e931a22140c28d858118864ebc0e98df90e6e1ccc5f98c0f0f2a1f5424484f70ad626442b3866b0a461a5422d881318121e7441185e1085537e662184111d2636160a98d7a98873a4c1fe83f3180e11ae0a98d72839b0ff41f980d92b76024cab28191070e156c0e681ad03a61cd4399871d0dee1f546218c07006a02643018d850b0e479c6fc85030a36116c6f9848508d5361626691fb1ae5310e1c380d9032256ec0e681ad03a61cd438e8d8518854c866068e1182aa2fca621ce1101fe05b4291845b1886160499093229c2338445f94d85870e03640c895bb039a06b40e987350e3a13348f3845b02de310e6218411181e359e2928c08988738342928e02899b156c2c081c909ce130c0a2446b8a4a11ac4cd92190ad107361fe83f31b09064662181cd03220ff426683f30312063c9d08d66a75f06cc0d78d78a743063c74983fd07e6054c6b98e11882235ea621c1cd03221334add8c430312063c5fa800f011a12ac259913e9a23156c68844cd988656ec0c4819107fa07342ad866709c2161c0e58e1106924a0c1b4839f262213340469190899b429c2664e118722452a621cc4306920e626c2cbf51acf36242088d929a23161c2ef84e69887199c2ad81cd170a4b2a5c3c3d3005e04b25c2c39522951b8683c9310832306442708053030a56ec9d780530dc110b621683f296cf156c4fec66725051b860c48185025a0404266c4cd02be055460944cd9886054c70841918ab6199c94181cd13fa4c0c2c085190a0656ec37085fd031e06440c48b670c0e48642669279232a19c43378a6e93fb56ec0c78189030a156c26c85870bbe2fd40af8d8e8dc3063c0c481852b76156c370851b2036161c273956d0bbe359a2d2c48f283907362ad86670b1a146428d81cd25061694370c607012e28da2d2d5bb0ab616342c4935709c206240c795c91d26168c6038c0b081230422d1c1531aea102c6b941cd8ab6199c0e69282899b025c51c41cdab8e156c2c684e109b214642c4818f032206240c295bb0126199c5b384cd100215dc2ba81cd03060084ae141cd9b0a07349ab8d891b1a2fd46b390ab2ada00b4017810b06e21a1c1838661274234446c085a50b46362c14d85b50dc113362ad858d09c21464266866f15d627f42f38071182113362fe855b099a16325b3cb67170e054c7498b84ab8715d42bb88010d72060c1b695c5005a0b8c19f808d2422570aae4cd891b1a102c5fa4d859ae23a4c6c255c78ab6163428185890ac2064433392190bfa1af4999860b22d957160e2808d0c12571c1e98025005e5712ae3c1c5011a005400c95c5830615bc16495c381ee44fc1cd556d839205228e4d1c92ada2ffaae0c6df104d56fe04b89ba9acf359c0a98bf4ab77156c02495bb01e6163428c807aab7b053467855bb8ab6012403b8079087a16328bac0f322e956e6023820503fe56de30485aaab6b07a4154821cab674d3402380bd1f7d56c611180cd029156be0228132ab5b125c1da83faab5746241f395a98016004441655a7846e2feaad2c05d00be0be20d0c6070341568e2aa85710a7d56861588222a5a7048c969559f824e15449ca559d8c2e1752acdc055040d405e80b93c8ab331664a2993312072565602a940d043207fa3e2c55b0f891b0e336860d0d85564632d853f0a860ef4a2e558d9f1e1392419c7e51065562635d8588a1670d3c859558780aa5502abcc60725053aee2838ebb2319544603594f92a215476032942f021200ca73ac5bf0b763d423ffc6771cea1ffa380c05b0e01438e07980630396438aa83c08f0552034aa51c483074a0f92894c42d2251512e07e81ad02d93a760848e9ca23b06f488e51c982b2054c6b74eb986aa3ae28c9c60924e9388679481a898b7019462d8e211b5a054c6bc4e21829e) (ReplayFast.packedGroup 6 0x5bc06c8095187a16d443c80c3018202dc00b808f0052023406d865d1db204a480f869d040a323c7eb82d118c2116427b88f888b30244040808d19a631146378c851942120c0da8ec6825302444878929120a13dc22b8cd281b7025406180290bb604a42ed8095187a036a124c095187a024404685550a86195c32d865f0bb6036e647869d12350366048808b0056005c06c80db17b2309c0b7923f08d2308c92f83d482df30f481840db812a30f406280c10122009c046814b0af60c442aa952f2ac1036604a8091011e023406c8c391922306c64a852502dd036606d80d882df0304013814b0122023434483030622558432d85450d3a243a06dc0c1004e051206cc879185a036414c828d186230740488c2701162f64233862b185103660488c27074a023460984890a4a022c5ec808101b2116423480db25ca308a06cc1b9091201843d2870701b2305206dc6810122309c0458bd90056005c2348c2307a61a6c1eb4095987a16d443c80610122022c040802b002e023c04690db22f2469c5f382491c1e036c6098bd9183630b46138525052e12241d28bdb185202544128c3108d243fc611843907a5025614b85250f461e843d287510e421c1c7f2816f012a00341234bdb80c2037483448238f2a0f9a124d0310122023c04685550a86197c1a340dba2f2469c5f385b50116009c047808d01b62fbc6228c95052e09243c9874d0e3a478c8fd8c6f030a062c85a8c0e8493024466983a5090600ac00b83e707fa100c1e98cc281b71a042da80910056005c047848909ee036c648829704920fb41f583a307fa32f43ea83d4849302340488c3f011e32440458beb0f261d3438e91e323f631ac0c288192201036e2da808b011a208c3c9871d0492036c5ed80ff1fc90926047808d187203fc74340db8b6a208c3ca848903760184040808d052e472483580db01ba30ec620926104912f9e0488cb901162f9c340802b002e530c3ea83d508d232da8e4c0ff1915436e86d9179811a023c84350dba1b641b419250db987a24ac047808d210e22c486d906d1185436e1ad8ca4a0db023c0468c8c987b30f43bc505b811e02341a58342991b0d241a14c3d987a49944948091011e323465586170be232d2743c08f011a30e460d8c951917208c86d8fe498c3022c6308e8717c9318606d80d9189930f630b80c30052416c2ee4be397c6318412d8c8a90f321e461e891aa0630314060857a991f030c060808f011a0c0476c4c3d811a30f40458be9018602dc00b808f005240c480f820518d2323c13f8c57050e314c1a9818910b1323e0458be9011e323c12c954f10ca08d464d50318b6a030c014821d18fa005c8bc808f191e08ac818906d19b540c60478c8f011640c45f448798186005c01491c910f14b96015801707ae115c96bd23f121d497e0158017095a112490acd8f088947f666885bb18f9472610f8c7d045645e61028c68a1ff0314061928522061892837c08f191e02446638cd10be224a49c28920847f08fc17450458abe40861a891eaa0071a942ff85530fcd3c8e1a98f229f4b03b4827411985b204641734f878ce241149e44f7982f62e32791c2c907353c86332866720dd261609189849e3b12c431b4f078c3618c2776c689063d14ae29584571f4a19149cf452b8bfe115c2a5852a9dbf19eca4c4e738c0a4c3c69e86309c8356849a086309c6f3c5c72282f11e8538b619e85df28451f8616a867b041a504c2e187e10ecd37e604e82889beb15448094def8cce0d4c8b54501855e05aa1edc3db0a0104a6186821c814b012c01981290149377e157830102d5374e30485ac9b230714aa94c719b224b5c6384d919b2208b41148eec9b233b7c1198f069b1f0f5c28c83d29b130b5c1734d818d6e1ae40d24d79806200a4011801b069a50d26b9ce971adf38b40a98c709acf199c2ab86bc9a7b4f1489e900e9a4315542ae81829a23157cac64043808655c2687c05309c914067f584b72005133668784cd0a0114fe08181070a7d343e0c785009a17063c0c38d0a993f3d042de8f0898872cec2848b20986b035c0394c2589220fe2610cc211de23cc41138f169843308411a822b1e013086772822f1dad2e16abd86d4908715443f347d58a36401a3e3c7c71e423ddc2df8f868f8f1f1c78e85b91e451f1e2de85bb1ef11cd639a8cf68b47168c675479d99de33ac6728ce719ee33e402f9047035a0394241904d24451ce600e80788e6f33f46c781891b551cd66d281891b11168e6c081891b3115ae67a8ceb19ee122c0eb83a30802188a280cd21030e343a266c18b1ce5114e0fb8a22889f497c0694309845a34f215bd2e502be054c72041f583ea057c0a98e3683eb30740aa8c9e83bf088c10f8309205d06460c88b66839b156c9414191839a156c0c884e10b1a161c02986670d72452c1cd81cb06d24c44302919100560f4a0e6c19109c2156c83c4191ab76156c0e6815b032216342c384cd1c3d06460e695bb0322053415b81f50b02114c1c38c29089e06b460981df08ce309a0efc49903bd113e06c81d30e6a1c742338c2709324a7c291853b23fa304a0fac4d90a32073406c95bb032200f41c3814d056e020c2ad86670b120fcc0fa8c2d184a35c40d980610912074c39a87330e3a1bdc3c68099089e304c2808c1b067630841488b852391)) (q (ReplayFast.packedGroup 6 0x22c00b80270266067c91e873709aa005c0138133011602340cf923d10fa007c346802b1b1e1484256920d011602346d48d8d031233ea26ac87b003e005c0138133011602340cf923d0bde135428a884c8bdf145447844d590fa347c30280c50186022c04686a50be217bc40f8d9520261e3c3de864905aa3ff417581f328a616cc31283bf09aa0374450487d8122022c04690fd1b1521ee045808d002e009c099819f247a007c43d88f10bfe4d6243dd395003d21e608f935890d30f244898ee890cb145447547eb8fe6474a3ebc55b0a32475a3d5c08b011e45023ced23f004e005c099447388ae17fca4a8526840f4cc430291290c5d07c6211841d1bd9007e00f80c5005607c47e894c307f507c600f80c500561eac0f8890f0aaa55d47e8865f095a45b477041f1803e1e7443288950f561f5c103808f1252030c060802b004e005c29184570fd6450c23981f111be12b48b647eb8fd6181448d47d7818600a40468b8d10d2196432e87d68f57081c3d5486986923b82103c54f0a96081a3d5c79d0c2e182c434892888e717fc01580172286218404b8e850f5611cc20a847490d324ac2ff86a5120a19d443492a9121d21a6048808d0aaa15042b0945e90cb1e7449485ff0d4a007c048808d1ce2181c3f5892b10ca182c434923f0aaa150447989050ac2153ca504869818603040158027002e023c8a193c690cb181c00f802b0c5e12b489247eb818a00ac30b862f095a3f423ebc21d0bad1e7600f80c500560fea1c8c6590cba17520c6c0350bda30d406dc7eb0de5036675381531c7102562088ebc803f025406c818d01b61a0c00f83910d3919ee9228d7e889f346c736818b1b2d0e461c8808f011a113c1809086831b036c176801f018602dc048808b004e005c04688690cf604dc18082fb1dc20d3406e8391107a04b444282d110ca073c08f8d1f0d461e746be818d04bd1e8698d86368cf745e406dc0db003e0c8a227c0c3016e005c01482d103fe05ba06dc0c10186007c047808d24ca0e1434e8659068d007e00f80c1018a02dc061901f089e022c0138017011e00a4046906d06da0d2476c86590f421a741c9862522be04b406d81ff02de21f4442887b107a183408f8d9482df08c411c82371da9036e0458017011e00a413f89210409036604a8881046e08e411880c3016e005c0478029011a036406d908707220b440ff8ed506023b9206dc095110208c411b80d9018a030c060801f016e005c014844f064a544476b8c5705a2081433d891520b503660468b8d20da0db4458835512560b5433b903c812b025406c80db02de1814062808f011a421c06e95010c611e262de8cd088b30d4c8af4391811e02341c8416f81b2030c05b808f011a05bc168839185b63f5a11dc18b1a3905be06c808d1719036e04a80170052514c0ff809528a607cc06c85992ac2036c15a816f0416023c0468e7107222204461823b0e961e241c58355210d0e46a2982751fb618ac99885992ac21a242da8091011602040138017011e023434e830105fa473ca0b915f026648f46018bd717fa301c6048bf5181606dc14b8483074a2f6a06dd453124248ba06cc09501b2031406180c1003e02dc227891508b1036606c809501b6030c05b8017011e00a404682d10c0a41b41c8834503fe19742d640db81b205bc047808d01b6416c1b68fd7072621e432c869d1249036e04a860902de0314061867b299a19fc06d862510f241ba33dc08b011e22c449288810cf6083416a905b06960d5414382f503e6405a06cc16f01b11cd673b873481b302543eb892101b20db447f49218116023c30487a291ff005c01481ff11fe529444a40d992421f5c04a80c501860304045808d070a540443c834920de036443d915f045e21745f28c3b03123132490c7d7012a030c014821d122b030c060808f011a4aec3d086851db123fe045808f17c623fc5ef825517c923fe12b825918c51f5e3eb809512521a94458808f011a0d1c1a1905b0cbe197435c86bb069a2254aba85ad10c2180448781f30a9a2d8a3ebc0950fae493c94286051157160431b47d7812a031406187d70c4a223e302863090f3030c06286250052089443c91fc8faf030c30287d690f316f406c47d78b321a042ed934d26391e8e1a582848f43196499a44598bba023c0468347218646c2124c5550a8502560b78094840f4b5c479416f816e005c7df40dd811e02341bd9086812b037404a88790186005c0478029011a0b6c7eb8207122a16f44478d9b043e317a094d2d118bd037604a88790182009c00b802901ba03642de88ab029621ec102816f027a08ac60b40d98186031431280c3005208940488c7f011e036206ec0c300520894048808f01ba04a463f80d981b232242dc892082df16f447f40dd81ba04a62de891481bb009c06080c30052089406e814b183103760618029044a024463f848301162f840468c37011e31cc35f806101fe04a464286cf18f223e42798c830b02320462580dd03124012094c08d186e06d40488c7f074a120c015801709ee14942b687d70f2a0f941fe840307a631ea06dc0c300520894060802701b619fc492814b120a16f42dc8c19191213dc3648c8481b7196406180c1011e023476c834681b331cc2f88c88812b030c060808f011a30f404a80d90cb21a2476c40d98492) (q (ReplayFast.packedGroup 6 0x31261d991ec80eb0f9c8dd85b50b7a340c67580752a3131161ff8cf500920ff403d4c4187ce30fe2de8d00987b078467481ed00e930ee6768ce919de09fc12a8c3c83db07b40f48ced03e602fc0788cef04fe095461d84311a0216bc61ec235137130ee0188fd098733f4405f8078980712246018cfe986f038c039483990720f9a614c0e9094914d6156849b08ba117c018853527ce09425fec25521f52f961838cf0907320e42f447f7a7b601e2311c30119e1138e19b832f1fcd0b0604384e2800b03cc00283fd21dd00165f78d01053a122c2df8c2d18521fdc309876101e6018c15a95ab058206ac1af8cf317ca001467f862309260e948fb8bfd19f130b61178d00985316fc24587950e820f9c008805897fb33bc676829503b616fc10887410ec234045fe8c1b99e6209c6734bfd89162ff467f8ce7182703940d98a9497fb123c5fe8ce7035a339429d845e9807120c23e8cf919f602448714bfd8b7a08bc043848b0e7a2fbe0728ce697cf0cec6768cdb0e8e1e0c30885f1252a33e25f2c48d152a2f8e0d98ce6800b16ec117801f051e017c0ea8009000a076c67682ab04a2094c19d82bd19ca1d84377807317ae2f8c67f848d03721cf25f1c2ab21c633ec24094ab17c306b46734a958b7608bc39e8087010a33b4478c33b19c91cf6147805f105a3e9c0ea81db04a64f5c67640018b7623c400080090e791d967e38cf88dd3340415fc47d00c210243b28be3152a08bc11a8cf119d633a482e8ce719e606c415f91bb00161ba215fc76517c62a5411a8ce919e2339c1178ceb20ba33cc0d880e905260afc129847d00c21e54835808717c12f8e5f1822f046a33c46758ce920ba339c1c48cf28f231e441f54be381d2102423e8be30f5e12925f1c5b908121f7c2f44be19cce33b23b2c40901d211f48a9876497a7122c9488d0297a306ac0a44bcf9a022f2e11590ed19d12f1e2df83a309160fb25e2c353013a06a2381c0d3235e1c0c8ae44cd899a49625e1ceaf189e055c70c4bb582ae05740af8d6891870d2c4614bb1823e048c4a34b81a41a37b25b8cb631bfa11a467d4b6388de119467c46ed806207b4aa483d684db198c165832d17521bb41658bdb04da199cad782cb16e22d8c5ce814d171d2d8e5b186ed04da0b2c5c08bda96c70b345b186b320f201f25c0c6b3215645d42c44b718cc60cb25b1c6ed05962f6a490c47d080e1292479c01d07e91bb633182cb065a1bb237bc01b209d1bb6376826d0cce0b2ca418ba902b224aa376c8f3124200e433186670596094c1968b7101ae2ef411b8c350dda1bdc04c818502622d8c4954b718cc60cb45c04135809604d25b7c663274d2486165892104da0b2c33193a70cce05648ff892a9243198c49048f1853a08c437e426d91e2040c35986530d6a199c09881a504da3f5a47fc153175123c647f82cb0cc623c25b1c2cb0cc60cb40ac8ba89257198c1968b8e91ff006416682cb11fd245624f83fa9227141c57148ff9f7e2f6a479c2cd07fa23fc5f0891311e62f4c5e38bd1082201fc5b848f397c2244c4798bcd178610342088bc922ea2dba479c3fd11e5244e4898be111fe0ff43328667079e2f1a489cbe3122a2f841fe86650c5624ac136827712262ed45d88b6f179e3f1c11b8bc50be22822495c91517c20ff449583f316dd24ae24883fd1fa224ac5e58b6292572f8c162801f09220b34165915b12552f2e1358be3084a18ac5f083fd17960fcc5e74bcb8c9a1b4c3328667079e2f245d88bbf0b0208dc5e586c114192f8e5f083fd0cca199c1e78bcc97c3198c165832d17c210745de4be1859624545edc663065a2db25b1c031003a3a92495c66312560cb45ce492b8cc6054c490c32d175124561fe885491ff0ff447f8415082e21545ba4913809e3c8247fc3fd0cca199c1e783fd179a108c42a8b6e91e7199433383ce91e30cb45d48159171d23464688ef11e2e08a465948d191a208c41158c6491a33b5c11b8c7691873f5c0e1833e9143048c4c04309861222845f2822f17c1228611882391a6d0c266a3830917e12216a7c951290fb3a649678c5c90cb079410045278a4e3a3c1188c488a4f08dc1158c4a82df12e48e08526825331c4432816f025121966388235046e08ac63a485f8cea519a42ec40b07fe331242cc4151ef52156078807c90a3006c01883d4909b17fca0f42078b32185c9408685040e1752423c66f24b520f632d86572b39207e04b81270335134e25b850709a51cde0938df489ab12e409084d288b3345c39b401f8116009c00b808d08b2151c00f84d50f3a067c43d81328f3b154c2a5885489ab022c046923f0f3a067c2a9854f1099007e22c808b011a007c2a588d10f3a067c2a98846803f116400f8027002e179c26a885102591356045808d033e154c41e4459802e02dc26a808d004e11640c2812d103e022c08f87370a3201e400f80c1028a35c49ac801f0d1a1bac738832c903f007c281855b20f255a222cc01f08b2207c428c34d22bd207e287885088b3135491f801f0116023442c8459033e215442f86a70bfe509c6c381f328a6217222cc01f004e005c08a812d08b2207a42cc08b011a21640cf8459022a219243dc51920f1219600f881f8dd64d6226ac01f0116009c00b808d0266067c91e84d5109a17be28a939489ab135400f8865011a) (ReplayFast.packedGroup 6 0x33dc23d8c9080770c2c67d84330076339c1f98bd7154e33cc0e38ce30dfa0c2c67d843307d233dc3bd8ceb035602ec0aa8cfd086e43bc42a8ce91d8e33ba553c30b19f610cc01d83f317ae1bf4673877b19d6017c0d5829b154e338c0e48c7f19fd2a9e1f48cf71cda345a37ec30b19f610cc1f48cf70ef633ac0678089010a02ac67c8ce5076a07040e181c519c633cc67f800d09e23f4421b8cfc87e7339c1f9808519ca070465b43f3861633ec219803b0ef633ac0d58d0104620fcc37e489184623402219c0e719cd00ee2da83e919ee00ec5eb8433086233d41f48cf72b5a0c2c5b8443387d233dc06783f8807716d41f48cf7061633ec067843300760fd444883ad0877483467c44338ef60fcc675403b8b6a37b41f48cf70ef633ac0d5842f1a0233d4118803b0e02022455343e9861633ec3bd8ceb00be06ac1f48ce3038e07040e48cf319ca33fc673829b010a039c2198bd7081631fa219c433061633ec1f48ce30382339404281ab0ef633ac02f8ce701ce071c679829b039233fc1fe8c7e87d30c2c67d847d0ef633ac02f81ab07d233f467380e7087613dc67f81cb038a33cc672829b010a41ac3ca815317ae10cc3c8c3fd087a34048878cf488770c2c67d8ce701ce11f43bd8ceb00be06ac05d815317ae10ec67981c319ca02145e5879120d61e541f583fd00f91e465e5830b19f6339c23e80e70ef633ac1478cef1a6e0ff43c84d3799ce054c42a8bd697971dec61f8cea88770c2c67d8ce708fa039c3bd8ceb053630fc00643e982aa339a185c77b19d60c2c5eb8d0107d233bc5e58ce71a6e33f421d815519c510ee1f48cef06162f5c21d8d010ef633ac05d81c721da33cc6748fbf0536075c00e8e87042134de1f48cef06162f5c21f885488770fa4677830b17ae1d1c3cd88551a020c2c5eb877b19d60ff421f8435087633f467b8cf50b7a4cbc27784f31bea33fa1f4cd0106162f5c673877b19d606ac117828f01ca38641fe843f086a10ec67e8cf719ea16f41d195ab1a6e12243a38cff0f3607241f484f319c53a1e2da85bd1f6633da70cc77b19d63404117830b17ae02ec03b807921de33d400e944d13be100c7d88cf69beb07246714433817601f2185cd010616037c673430b9bea1dec675823103560c2c67b85bd082256ac1f9c29b1d0e33ca185c77b19d608c46fa81ab16f2386467c808908660fcc6f68d031d0e33cc7478ce3281600bc1858cf09d1f0a6c17887630b6a484a743c1c71b1939de7258cf49c333f1c219c4331bd90006118829d000137d60678df519fe12242428cf719f20ed422e4df5839236366c68ce29a6f02cc3bd8ceb0b7a12241098cff0392072c67182f119e530f68a48462954f56b467c48398d6e18da3bdc77b019a34dc678477b9cee2a9c6818df5017634043bd8cf70b7220e23bdce19154e338c02e80cd187a087c03a86890b9633bc6788d030526339c07282ed1bea06ac5bc830105fa33cc3308389104e1d7c3bd918706c633e43608cff0a6e3f72742c62319e539de5538d0307e62f5a553cce31bea02ec0668e77043e2a9c2da8cf71c7220e66808ce31f7e01f4673804907fa055467a8cfd22ea0e8c67d847d107139de05d801b1f7e339c65b8bd69cdb033c05d8437081f103c03c4e198176033495c4e0f895a162a6face0f19c602ec0668df517ae3efc00d8be5043937d67078ce3019a33c46fa83072699383e70c8e0f1c7336345eb4e198176033410e801b03c23efc6fa8bd69c1f02ec09c8d0100ea33bc11a911119d137d667482371a0137b667e815f19cd366e2ad84ea87e73404673815f19e233f46ca80cd07e633ac6c68ce31a6f0c1c69b4d95891612042438cf719f633e42198fc687e708c414e81ab19ce037c00083fd082210742118cf719ea0fcc67d4d8d82a6339a6c5c4f707d535fe0058ced07da16d49134d6985da0872141c069003e034c8fb828b055e0a946768ceb19de076c14182110e8e1e0c8978d478be232469df8cf881c7038c38047d9895243323cbcfbf17ad07a60f48ced006200a401182991a061e5c7e18cff09ee33dc2e889148f2f0a346488cee8acf126467f407581e23efc6718ce7198600740248d4719ea340467d841501e201f468d843719ee11f41d180750f2e1f645b8945d08c233fc29184f70acd351e67391751a2d34de10e802d028d34ce21a87391f65347e17890470e8e1e6c279932e8507007c2de85bb19ee0a0c6814d1d8b6a03ec67d82a919da0a8c67782b11a06017414592230fb6184c3608cff0b02346e6738d1782aa33f207dc2a919da021c1518cef0562340c02e828b01a2033407484810e0e1bfc3c1871d0c22184c2f886bf0d8233e467f857b0a4614ec67280fb02e100360dd805d05e2001c835905f0e82003410a4007800e002496f4cd385160a8c1528ceb19e6076c1788cd1842a1c3494d4cc3835e06c4671831119e532e612a82bc996f054c6714ca18622052c64ac10b2a4d324667380f102a62f5a647ccf92b5a33da642c3931a65320615a84a318e603da63fc47f1f6d31ee67d80f30866339c5eb815f19f931e62408cfa98eb09242bd4c7381e603c421b86370d6e41e2638cfb119f531be00f8d0098d7018c07880d298c73a741a6917a98c306c4148878c98bf021c14b906a989f0a3c14a8cef21ae33b2626c3b51f61)))) (q (q (ReplayFast.packedGroup 6 0x16d47ee8cf90be21842391d05f0bd30bb41104283805e11e414184878ba20fea141cd03090e313a107c0af19c606ec043805d01561c8405a81b919d6083c1588d03090233ec6ca80af005e3ec49028bd6841f11e40178021004e00ec06983fb0ba2340c2408c7b1fa106e639187810ea21c7c3a081db05e2091c10782b9220d02be01781b91a0617a473680af0372340c1588ceb05060ab46768019017a0a9c6778745208e0bb46204745845a1e5a141c0af0372340c1588ceb00be042467282a719de2fbc14180d1010a02ac07c802f0e7e1d0438e8e8f20d517a605781b91a060ac467582ad19da076c1538cef17de0acc67980d102123394086810b01562de42da916f19ee34041178e990e8a08420dcc0af037233bc08482a50542042c1a34545805e0fea0dcc1b919d633c41838c40837330b414180af0212339404280ab037233fc2468cb719ce017c5f7907b0dbe0b0467682ab104e33ca181cbef0b7e3b1c67486e9000a33ea000c0011a0106e601781b90902122c2438c8f19f633dc67c85b5224a44a462683fd19ea2f5c68091810de21fa42f441b980be2fbc14180af0212339404280ab20f61b7c8268c1b01a202f41558ced03b601640dc8cf6850704245f08ce4837300ec1418d00815f339c4578cf70372340c013802100760c0c069802f015e120467d84b1224902be0848ce5035a151467c8027004200ec18180d301aa02bc675805f010a02ac07c802f016a1c8461e4a018a46118a457c1b91a0639dc013802100760c0c06980d517ca33cc0578ceb0212339405585bf091628022a2c1b91a0639dc013802100760c0c06980d517ca33cc0578ceb0212339405584870a8a33dc2df8a008a8b151435f81b91a06009c010803b0606034c06a80af19d6017c0848ce5015600bc1fd85b517c222ba2a2c1b91a06121c2268027004200ec18180d301aa02bc675810919ca043405580f90a8a31d467f41b983720c0c5f28cf3021a042c0178b792a0216d48b78cf71d3a117467c4e9d9cee009c010803b0606034c06a8be519e602bc675810919ca02ac2418a0197c202143b182ed2179151602f8085140106e6013802100760c0c06980d517ca33cc0578ceb00be04246728085015603e401786cf19fe06e422e8cf9090a151273bc027060602bc6758bd19d0a3402500c1b90a8b02d43908fe486070c0c05f8be519e602bc6758109021a10cc70c8cfb0926123c2a28bd119ca10cc67d848f19f2124c67f85250922340c2ee8ceb086633ec2488cf70b7e28025e8c89117ae453c678430397ca33cc73b8cf106062f4273bce770932069a73bc10919ca02140558479015e33ac02f80b50e4239dc681906b0f2a02fc07c801919f23f9467f849d092633dc67d85bf074a43041f38bd707fa01e273bc0f90942126c73b8cfe9d3306dc05580f9005e0b04747c1710906148c743c46319f13a1601d822f046233bc6358bd69cef3f9467c4e6d922a33da70cc021004e00ec06a843301a6125467d4cb78b763402647c48b090e323a5f2c10906aa042c0168be5068d313e7ee8cf897cb4ac412840af97ca02ba2e9c5cb0ba61982620c03b02910c4e67d81ef81e638e2059c02d043d02be016821c815702ac145802d043a02ac0578d03053e3a12057c0ab051603e401680af092a127c250849b19f633dc67f8cf901660894176879303de338c27b911d1f9e528a0f7c02d01560a2c059822516f204240868313062233cc0f78cb68f27102c6228bd6816702bc24f8cf7093633e41d284a119fe125467d80ab016603e401780190042009c5bc85b51a0210241f387930e3a0b847f2829d02223392057c02705160084055802f003200b45bc82e1015e0cbe10f829d8b92559a057c02f004e008400c82e101560a2c07c802d00760434263811119c6118c6728cf9015e16d42e88cf7052a322c88a8cfe852b4ac47338346815f0894312837b256a421a055c28b0042009c016803b19d60a3c14a8cef19da02ac7d48250815733ac14e8d03093633e424f8cf7074a128467f8021189e33ec14a8ced051e33bc14d8cf3016602bc05580f9005e006401382e106760cbc6728fe50e3e1e547f38ce903ae1b6c01c8bd7188a3102627c29d1a0600ec24a8c4e9beb05146714ded836631fa69bcc6b1c71184e1c286bf0c25345e0d78ce699a30a7427b85bf19a132de14b8cec992333dc64885b91a01324667b83a308fa0ff4637c3e70f2a1ebc41447df99ea33dc1d1847d00c202441fe8433007612643ef8d0319ce31bc03180f118d6433486982a519d633b467985bf0362208c62f4c6f894611123efc499094600ec15385cd98d6111229bc3b507fa140c2518b79089630a42408d0325223f743ef853719d224542e681e72b711f7e6378d01046a007c1fe8069086233d43ef8cf319023f0a3efc4a3104e1d843ef85e90b6a56b45b84c6f82be2f5a5e5c49f00760a9c6378c6a8ecb0a3c07281d7042241345e58cff08fe4a64044876497973f1c9ab843a954f0acc031803b01e20e4c637957f07091dee15390748dfb03cc03e440fa24e0ed41d68cf516e2449c079873887e700ec145829318d633ba1f4d04d248d0c2e42a8cee80770c2c5eb803b07fa0fa467b80cf0176103a185c03b061633ec1f48cf7019e108420b8e7719f906ae21b8fc680770c2c67d803b07d2) (ReplayFast.packedGroup 6 0x55345eb40598626083c05980af02d255cc0008cf700b2120c67c8bd30bb5016602c8d0303ba33cc3678027062633bc0dc802100762fbc18180d3015e338c0da808500ba02ac07c86ff0e3a05c429190f283bb0c4c67780b319d602bc67182f103b90c4e02c8d03015e338c013803b054e386469b830380b2340c0578ce3036a02140008cf700ba02ac23c849b094212543838cf919fe33ec3cd8312841f016468180af19c606d4042800119ee01740558cef17de0c0c383879b041e126c250849519f233fc67d8313874a13dc3c983e4841f000467b80af19c600ec02c8d0319de06e410780b319d60bc4679831319fe13dc013802101a62fbc0da80ab010a017418187070fba00bca8586bf0ada148c2928e868627009c01092a101a50c0e0578ce3016633ac10782f119e633bc0dc80591a06000467b8021004e00ec23c848901a64a8467f420f99de06e40008cf7015e338c0ee8cf3041e300c71c420f99de07746798bef00b2340c0578ce3036a02140008cf7015603e4010802720be13dc67f92a11f8507760dc8bef041e000467b80af19c60084013803b062506e65f780591a0602cc67580af19c606d40008cf7015603e401780d105660ab46798ced05e206e4747820e80b302cc67580af19c606d4042800119ee02ac2df848b00b2121c6778bef060607745eb82f10c2233ca243c059000233dc0598ceb0b7e02bc67182a1054a33b467981db19a60bc466884f303ba33fc67e81138866160467d4059800233dc0598ceb0b7e02bc67180f90042009c01d805901aa10cc0698cfb0926123c67f8c8b19f101660008cf7091602cc67585bf015e338c0da808500ba02ac83d8707209a1e6c0ee811319de30b402c8011027a0fb2089c0af19c602cc67581dd19e20bc4679800119ee122c0da80ab010a017483d87db022616fc01d8b6483bb000467b848b015e338c0da80ab010a0174383879b20f641340598ceb0b7e1d8c10a8c2d0022075c67783e719d20ff40388fb917ad044e0008cf7091602cc67585bf015e05a467181b5010a017405580f90042009c01d8b7b05da0b7c08984b501f641ec383905f0ec641343cd84f709f230b410a8cff19de00440eb81dd21ca0f9c3a48cfb00e2102412040fb800233dc0578ce301f20084013803b01aa10cc0698cfb0926123c67f911919f102ce01680fb01662fbc47d8cee816703ec243802d01660abc1518cf319de17a410740b381f602ca243c00119ee02bc6718021004e00ec23c848b08fa340c67d82b103df07bc06940fb805a03ec157862304390d9636790f2841f02bc671808500ba22b467340fb99e605a40008cf7015e338c0108027007603ec158820f062711e423e831301a5083e057800102d203ec1588e190b92338c0da808519ee017405580f9005e00640108027005a00ec5bc907b016a1e047e68545223a33fc25083650d7e15ec2639529043903eeab983910baa196c0894001815e338c68b820f19d603ec5eb8891004e02bc671848705e233cc05580010b6a13c407d8bd70c2200ec30a8cef102233ec21982c119da0cec6728085105a075c2718ce88c2b02ac5f784f1000216d407d8bd7045a0b0467680af19c6121c1788cf30e7a02144784611854a0aac6778ced17de08b4160420f890e0bb4016908f2b6a08746778ced055e2fbc1078cf281f700042da848705da02bc671802d19ce06bc30a8cf305e233ac308821d086a03ec67d46158c2202bc6718ce7035e13c40008021004e00ec1f8843518e633ec68080d308660acc15282af1a0633bc54a8cea8c2300bc00c8c388c1f02fc7e844f189e2183c67944f189e22f5c05880010b6a121c17680af19c600bc01682f119d6087407d8c708c1f13c45eb8479005e0084013803b0c1e034c1598d031f6231e2307cc7301e6103c67d847f19fd13c60578d8c886f02bc6718021004e00ec21b4001805e00041fd4437a27a03d467990cd05e233aa000c48705da02bc671802f005a034423c849d0922127c1128cff19f6340c67581bd08660fdc67183fd086e00045eb4487815e338c05580f9005e121c23c849d092e124467f8cf919f606f4044843320be13c467e860f07ee10bc905460f890e127467f80af19c611e40de849119f610cc055849719f2022402e87070f6602fc00c83f100f22f5c85d8d00890f00bc7e880af19c638e421bc4371a350a0e3869246841f02bc67180270076083c677828319d60a8c2438d368ba70a8c2a2c02d1ad1121e1078cef050633ac15180af19c606ec043805d015600b423c849d092e127c05a907b19fe33e4681877f0fb617c485f86c105da18542da8224850702bc67181bb010e017405582f1050611e424e849f016a33fc681877f217d0a0e0578ce305e2076c1078cef0376021c02e80ab005e0a0c3a7877d20d6092c1b2860f1a062f2c71c420f815e338c0dd805d005e083c67582f10c2211e424e849f244633fc2a28d02841f083c6728111021e02bc67181bb00ba00b45bc85d3090e034423c849d093e08949118cff1a060bb42a2c781217d121e5bc820f19ca043c08885d30a890a0e3a09117248d083e07c80af19c606ec10781710a46121c1418ceb05e200bc308c3fb0b6a491c3a1877f06c2339a243c49d092e33fc2928cf8850702ac0578ce30376017414192230fb600bc2438d030a8a)) (q (ReplayFast.packedGroup 6 0x2bc680801f007603c48668bcf19d502be680801f007602bc67580b119de03c486640b1a2fa03cc21a807c815f340400f83f319ce02c467f81b301f633cc0578cef17de02cc41340fb891a340400f8ce70076304c67782a518d502c6680801f07e6339c07d80b1036206b46798be719c903ee680801f07e6339c0578cef17de02cc4138cf3152a120467d8435081d02ce02f8d01003e018c00087610ebe1d048c38211255633e40ea8ce9076a011c01940af9a02007c1f98063007603c48698ced19b61cfc3a681db1a8e092a056cce70002209c679904b19e102ae147847d081216f461487af0f2a1d0489940098012339c0d7828f00be34045f7801f00c6107c63f8cff081e31cc21880ab090211ec6818cf91f8614dc67995c10f6102ae147805f1f6d00261478d01011202b40048cf9076a125c0558cfd083e30a43d78741222e0842055c089035633e2054c49b054e31aa03acce7036606b467f8c6319c9017623e83ff2219016623e8c451851004667b8ceb051e10cc23c86e91a06128467f879317c630fcad5400d875a0ed421d400781ea1dea000c02f000233dc02c8ce5000e11e4244848303de33fa003cce7001a004468181b5000e33fc07d807519d6000467b80af19c601740558019035e054c8358bd702aa1e541074011815e338c00c801119de339c0a98fe317ad00460008cf700ea33ac2df800719fe003407d8011015e338c0558c2d1a2e02ca006c01100ea33ac0008cf7015e338c05581110152044c68185bf001a33cc15282ab19de33b461686e919b633ec3a3879b243a2f1c67c845b19e902a6068801100ea33ac0038cff000233dc0578ce301f202a42198bef19f633bc21b82a7054204fc6818ced0e1e16fc1f44113802201d467580af19c602ac07c82b3055a33cc67681bb05e24372088c01100ea33ac0038cff00b233940578ce3015603e429d8cf9011204440898d03056633cc0dd90c48227044402c8ce5000e33fc29d8cf90a46004403a8ceb000233dc0578ce3015616fc00690d519e617c41558cec82230344008800719fe02bc67180f9015210cc5f78cfb19de10dc15382a1027e340c67687090f3e0442008c00719fe000467b80af19c613cc67e8113015e338c68b807519d6000467b81b919e6004415282ab056633bc6768d03010e076c2df8c2d256d004614180af19c601d4675801119e20bb40dc8cf3000233dc0038cff00ba02ac01d87070f0630fc0ee8c2d19de32141c986131a05077603a8ceb00b2339405582c103b900460008cf700ea33ac003801119fd06e60008cf7015e338c03a8ceb000e33fc17880118372004468181b5094230fc055807519d6009c5e88762802306e403a8ceb000e33fc02c8ce5000233dc0578ce300ba02ac01085bf050641ac3b187950e8230b410a8cef0022075c87b83e719d233ec20590ed17ad06e60038cff00b2339401780d1037202240f7c1ef19f106e60dc8cef017a01d467580af19c60174055801920d61d041048d03055a33b43a290468413000467b80ab0b7e30b410941b980ea33ac0008cf7015e338c02e80ab054e0a846818ced0b7e021c104924680eb01d40dc82a319de2fbc0578ce3055e33cc0dd8d1c8373001c67f8075055233b41588d03010e02ac1518cef17de02bc671805d055e33cc0dd87070f4a044483d878101a203e4016803b19ce0e2439181bb0af61afc09e836282230164672800119ee148c29d882519f101d60dc80af19c6044468180751c71044602c8ce50222043c0168b79065d01d60008cf7015e00b410e8d0100ea0afc6774283800e33fc02c8ce5005e022467c8225893207be29d84628373001c67f80af19c60084013803b19f6124c0f740fb8042009c01d80d50866034c2498cfa800f00b40038ceb03720abc6b4800719d606e415780af19c606f40008cf709ee016467280ab01f203ec82f808703bb0cec67640fb805a03ea0dcc00719d600b467981b903ba2fbc67782a301f703ec2da821e83bb33cc0ee800119ee03e40578ce303724474388879b0e16001c67581bd09ee0164672810f00ba02ac016905f18be002c67683ed055216d40da82251a060c6434386c1120d07760008cf701f202bc67181b9223a1c443cd870b000e33ac0de84f700ba02ac0ee905f18be35fa0eec05919ca04445bc8bef19de0a8c0ef85b501f506e60038ceb0ba633bc5f782ed015e338c0de802d0442347410e4007815e338c00382f1060633ca003c1b919de000467b81dd1a0616fc14180af19c606f427b80ab01f203ec003905e860706e4677800119ee077468185bf0506158401d82ed19e20e4c1c293c506550a0e0008cf7015e338c07c82a1054a33b467982f1050644720eec1b503ba339a0dac05919ca00bc04481b519f107760dc8cef054e38640578ce3037a000467b84f7015603e482f81532b7a0bb41788bd7154e33ca0dcc0af19c606f40008cf700ba02ac00c8bef03722f5c67381dd0e0e05543cd820f99fa1e4403d41dd810e33b402c8ce5000233dc0578ce301f20cec67982f1223a428c1b041b997de02bc67181bd000233dc27b80ab045a30fc05941b58936060423140b3a31256a41f64059800233dc0578ce300ba02ac04281b5016633ac1898cef041e2fbc2da805919fe13dc24487070f36362c1f683fd00220e8c4168cf5045a) (q (ReplayFast.packedGroup 6 0xf9e7fd803a87cb0804102860721510ef628788ca8747072c367855d074612841ddc17b0af50ee62509500874b054c0aa8bec87470d340d242dd8cba0b7c16e927126010d8e34285750c421b421b0c09304ae34fa197d1651fa10c4e4f683c313bd0c2e23784691ec90c0e08f88a085ef154499d42f1891e118a160c1a50096068a15fd0f12a020cfa055c34f01550af669584691d7d0ade02590b68557047c0b0949b24950aa68b283f68533180c526428f8c0e4542145c3bd08c10a0e1b6949682132e3447783670212489c18f424b8c0e0b2c31b4215965e19bc33688f5165623dcac78b2884270d2c14041ef8aa207ba107ce671dd90826993833e83f3181c31b41ef824246fa0f6c02f003a04b20f4c123023e25f20eec3510731076e165839683ab3a4c18c41bb856e2f0a0dcc2d52b0106d630193148357180c04b855326c104fe32d9300822712ec8e541119f924ff207dc13d0a1e0bda059c35528f102c6050819e815f40a4a2940ad85aa4b4c4068f968157181c6b340a980ee43b431b4075869a199c8b5405d8cba195418b4059826235c201dc351073500160f09225040251ec9984001800200ec0a28004802356d48208286801b102c61b400b8452075c01c8c3703f21cec378400599c6001471c4009a05e087a002c03b00c6340400f80051a060034005800919de0a9c30c80d28013002c00685b5001233dc0028d031a02007c03180010076004467d849500ee034c67a82b1055a0acc2018ceb19da33cc8ba822f19fa347c6fa4011801600342da800919ee00146818d01003e018c01d847d0812004415880d30936016467c87af074a208a005c00d000a340c680801f00c600045bc80bd01e203cc6778cfb00ea33ac2e7800b046a33a46788047269a078417e8033053a31241dd843a801700340028d0300ea33ac2e785c91a0203c467780f319f6002467b840908fa339c01d8b790016338c61487b10dbe209c6508cf2801701d46758d0101e233bc0798cfb001233dc204847d01aa00342da806119ce018c00081af18521ebc3d887ad0f2a1b7c1f3805d07d6209c00583a519ea33cc3c68cf9009207a4aa04075801233dc68080f319f603c467780bf017a007c74280aa801b002467b8d01003e00346758075017a02fc07880f31d0a33bc0558cfa80eb002467b8d01001a33ac2de80051a06007c6738063007600446778007054e02a467d80d319f211f420484a1074a31bc67f401199d600240028d031a02007c031803b045e01d40698495002233ea03acd01045e002467b85bd000a340c67382ad056633b4679807519b5017e0248fbe801b00146818ce70562568491395192442330c676801b19d23efc043800919ee018468080d501e203cc6778cfb051a095411a847d1f4d002600480051a06017c24f8c7307f1002668080051a062f2c677805f01e633ec00f8063000216d42e88ceb051e08bc00487610e8208440ea81d719d2011c0064009815e33b40028d03179633bc68085d119d608bc14785b500be03cc67d8bef19ce02b415e8ce304a632040588ce90eca002467e40b1808e4282057c0051a062f2c6778d010ba233ac117828f0b6a017c5f78cdb0e821d845fe8ce9008e31cc03d405f800a340c5e58cef093e340400f8ce700c600ec069828b05620ab41598ceb19da33cc11781db00be16d410880758e821d84413405f99ce001468182b319e606c41568ced010e2f2c6778d01056233ac117805f05162fbc03a8cfb104e1d7c3c6847b19f20ed448a40059a02007c0318001000a16d42dd85b919d633dc03a8cfb015e33a402381e1001b003401940af9a0200142dc8cf70b7633ac2da80af017a07b410f40af9a0200142da85b919ee01d467d8481086616ec675922719da0a6400f803b015e0ff42188cf5094a2d8c3d884970dbe43346778235197102be03c91a311e501d60798d32800b3404057807519f601dc8ba8cfd016633ac0028ce9045615aa002c07519f602bc67b848b1a0201dc67a840307460f9c3cc904d016202cc67580f300c600ec0028cef01f633b45e78cda81f712a486940b381660f6405880af19ee122c680807519f601dc67a840307460f9c3cd80f300c2007c673803b244e33b414c80fb19861c1c5f787d919dd03ee9138ced1a024d0499c8cef04fe33a411a8255137502ce0578cf70916340403a8cfb00ee33d420183a307ce1e54030860b003e339c031800100761774059804703c200cc2cf85d512061a2467190412b6a410c0d78cef19da33cc5f78c5e8167182c05785dd016201d467d807701e6018c01d93f9016612a4a8340b39a0201d467d80b101e6007c01d87d9187502c603a86fd19f501d60578cf71a020afc677885500ea33f40578cf71a020afc6778ce7087a33d46488cff0fbe2d8a03ac0b107b202bc67b8d01081210cc2458061003e24843d787b30f2a0f9c1f583a509de13cc67c8cff19c601d424c83f30e0d02c60578cf71a020afc67780f1081210cc245860b003e00ec2ee90cd016202cc67a843d19fa24843d7879507ce0fac1d284ef0ace33e2059c0af19ee182c2ee80b11a02007c01d82bf19de03c48668ce7192233fc24c8b628163340415f830a815f182c057849d092211b2057cd01003e018c00080af016233bc117823519d633a402381e100660eb41dc95b88163) (ReplayFast.packedGroup 6 0x9400a91ef1b1d0ef62ab91bc840b08a471740c98046005410283bd00ce018c05c80c905a207fc09444ef8faa146c32b9302840b13bc422826d0c0e53c4277860709f208141de8021002a04bc42492c689df081442283bd00ce0194031903f1cae4b1c29387b0840b13bc10281cf10fa1aec1a9931f298e0cb243ec205039e2114136860709de53c498f91670fed211630383bd001e08140338063002a008c094918321d221f40e795971089220e1a6924090db0d54a1443bd801e21b445b83bd0a3e21fa1dec8bf001e0ef495f88c0877b22fc4628883117e003c3fb88dd11ae0ef403380690bba182c007820514ce51e475c889a918b003c88188c18fee235a45fc8bf250a220c06480c7117e4a148038683070a003c102806900ce01943fb889b11960d6c09e8e331c9216f472648bf916e21fa45dc2d5172d22de84c84ee916717fc84648978d4e53a2433c3530c125412224c06900c61122070c0df01c242723fbc06900c6537a277c4ef00ca018c2df8519037516fe0328063004200540998d7089df13bc46e92e1022a003c033806500c606ec20792c30a06232c337925505aa226c18a90771d860d5446b88e10b7e51e2277c1370d4203240639265070a0814932806900ce003c44d88e106b6230434e8681193e235a102c8b3112e22fc43392bf118a1fdc00a8023040a3a3499888b711760efc27748679806019c03188d110cd225e2da87f70d1a53fc601889700d2019c47b489780ca300c0338c2d06aa0c5444b8c1b0fed30b63058c2d112e30d47618c369873156c9a74c378fee206c4624c358b6a53f43fb4c2d8fee300c0338c1ba30a219a460c06700ca38da3fbc8b30fee2302609c2331905300e19688b30fef12b4031851f0fed21ee2ad887a97fb0cf43304bef94162d4c2f28af88f071e0c66c90851ef90e4632e86590cbe176ca4083908f0741943c18cce83a3074484e80e102cd2fb6913934a97cf4f0c17386430c924e0a5f2c60b20292f8e2af84ec8a3b195432b851d1fe119ee2ce81e10b59113e227867a97c31ac4317444f889e063c0c38d08800706240014bd78aaa156c2644bd3816e01e25e8c2551a61183e1d684310c1d21662018858979f3dcc7bf83ff1f110ba624b812705d12f2e04180891a292f1e4d7899b0ac626425e1c34b067d135633784d496f3021c04180891a812d9630390e8898f156c27644c58cc2131c26280328b53011c7df80bd244216a40f08b650b9256e25b2cb652b66011c7df80bd16f248825b2c0471f7e02f491085a903c2172cadc45a996ca16a40544b7b8da615ea5bcc1e11fb60812240c48109492d9602390f496c73b4c76485bf1d412cf6259863282af1384098407382ae3a7a01bc0730eca00dc0004b2f8aa2049c98b420984120d1a56fc49b08b92a9e0478e7a952b02148304a9186da2a161a4833e94cf3e447cd93a4930b42ac18f4921834e1d82481c5530a9e25aa47dc55312e10aae5178a1b0556251247bcf631cea3c5a47ac54f27a123ce47985090a2a2a3a479ca7b0a1e2a12478c1c70732415206bc0df01ae3492457c36d00751fe630487f903f649c2182c39f060a00ea456c6590cba175a454ca570c022d5a450c1ed1a3122462b8928090bb1ae4a2982750c6d216e1c09592905b0cb46cf48278cda178c349482592e6178c498447b8ebe11ea411c08b04fd1fe63fc85aa9043048c08f89869023275c2f38aae8ff3247c0fe85b28fef01a422488b28fbf047c4c247db9b5e2fdc11c8d9c8fb336bc3d8cf9d1c451e9632e84328f3f567c533479b85360a5c77f4799865a10ca3cbd2910a790ba691982e88287042c0a147938cba19642eb830d0da51356338866b1521120e2a484d485bf19cc241410985be04223c8c0e7124105be2a4816e8f07102442e4179805a05e23c0c35126cd1dfe35187f88e9b1d343bc41b78aa246aa001c1b700051df6116921a8553193c154477b81e21fda3bbc08b219d068616581a08ecb00d461a47638d7e539a3a3c02b0e8d1d1634687448e87181c3a147618aae22a23afc0ef1c250df61be95828ea31a9c740474f869a4bf20bcc01902f11d3695f94ac8e93054462c4747802e450a3a2c66b16791d0e1a7953c8e8311b456f473d869240022bcc57926d119462ac86508e770eb41db84ea8e470d24a17471d80a24062388c12d0262014c9a24705837e1b04382470f8952181430c83f123b91c369858f4e8553195432e82a88e170abc11147098c0e37ba383c77705e91bfe1aa90108dd3087c912859d0b591b7e318862f2082188e21685dc8c430b3c30ac6051e39184e30b93428c23181c16583e52a7917a6340938525764c74158934c8ba7112c88d84488b9f146c0a28101021a4c0a2e1c55d06a2216c0ee456d8d0e500416d837b273115ae2ae85868acf199497b45458a1e537229dc6d70c560e6a29bc551205913e6333882089e3177c0ef44ef8a9e3aea271c5770aea3fec367839c83b70d3c0ed4497824e407206cc0d91949121e75a8e4702a632d2241c5910c1a170a134c0970aa63e84134447b86960a2223cc4ad0a4111b628b850f0a2a2b5a22dce8b24510aae09e82aa8877014c2708fe9026510de34187d4886b15742c6443386320c6c1578008881f3a6c718815318ed0fce28d8fbc87db1f8c76f43eb8c1a52ea1f4c34d0351)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x465484e880d0ed2047c17593e704ba28c246acc3512e223545cf86ad0a6a2e1261bc603146130d661a897094ef29dc2878a6e986b04743338b69173e28c4301806715f246dc571484586da41b42c3857706da16341a4839b01ea1b844228a9106f930b608f83a8983714fc3884c039806119c2328d4898073d1c2378d4a97ff15dc36a4bbba76e48c25cfcaf90a1e2b8a5c2c06715f22b8c576866f29b107d60fa8ea29567146ca4548bf8cfa22fa08ec11d06920db48368ab3249e2c162bb839b154f0b3c5534ab3823a50b41b6877915660ca4578c0650d0e2e3493c81090aee060a56ec62b0dad2ace1b6906d06920e6c1638521123d2a9e354888b297907be25b81ee95231964548497592ee141c4b6491f8ad610d42bb86e080cb15c403248e38cde4232470c0ed0145047608e8ad8801f003c55344c5801e131238ec00f0e391fe600787f88e47003c39145c3801e170a271c00f09c50b7600782dc91bb003c7fa43e7801e0f9a46dc00f2b0d001e00780068e07003c38148d7801e3c8a469c00f2a51233e007891e9197003c5c248c9801e563a460c00f1a79228e0078e72814b003c052489f801e344244dc00f28690b2600782c89127003cabd488b801e46ba3a7c00f0e9d221e007913e90ff003ca86487d801e483a439c00f2a4121c600793ce85c3003c170486f801e50ba424c00f24e1211600790d29077003c8fb481f801e3ea23fbc00f23211bee0078fc28dcf003c89e46e5801e43da370c00f21c91aa60078ffa8cd3003c7e240d3801e034a253c00f094d00ce00780328bdf003c7c745bf801e3e4a0b7c5ff15ed0476557811d02de396c0b78971039e2b8c2a8923b172e1efc16982d50e6229c440f819506f64e1c518416f8cfe23542a78ae315ee14d45768457001e048c284816f172e158416994bf236915e62a794548a6b003c2ae85711d6215e48da45278ae24f3227ed29d269112260e7838e86b315c4ad194f70a810d5e0339194848f43440644165801e1a1c36a83832369047657c8af70a9e17fc033811c825f0b5499b937c823b46a457140e1801e55f48c8938a8197003c34386f9227a1b42033c6a30d4a019c5824069876214f2033c0670d4a2b743558643172e2b9a033c06701961a941238069160619fc0974069848e1a940348ab311b6019c06591d90a061aac32186410c721aa48cf86950e361b9c405812f0f821a1c3428eb114ea2b9c57e8975027a40441ac81cf02c213f417c84ff02ca0d5c08e8489041a038438042ab94520aac0e789448893158449042478d4a2bda097c00f097e155c275923f0cce3c9c1e6921705c200cc33081812b21032e033812f019507660c08710825f155c28d8062819704540338557097e01a435586a901963f1c2b895a3279a3a4c2c38503064e2edc5dd8b9f09ee4d6457440cb80ce15c43b040c98ae21b42034c6a50d4e01a42b88af081730db43bc406980ca019e35286a715e10196a10864d0cae0db436b834926a6224c2aa85350a79018e2b88586807f1a9c7d54023807e09640ec80990df6091a010c0f52199005664a8144801f003c064802300d20c840108015200e1a040328133108a018c451812310f90196011800f0192401c32b8021002a156c2389303025a0d44370950480c7003c03280630042005426585090a4d003e034800f0192008c190806700ca008400a851f0a362324a8d93f5113604cc091813d1d9d01a62df80230a363ef4011c0cb004601a443785190fed01a60348021002a132c0994069a5c2008c43f951b025e03240338065072601a42f7886f089202e432990a48bdf0194031851910e2143c70f4449804621fc26585ee80d30324097802310fe546c3268669017220ec22491550c0a01a2224c55b0aaa21bc9b88872860b18e432086e4825f008c032806301960c1409781bb0192146401285ee860b032c011887f06521fdc28c85ef01920d4418284488bdf212441d886f0aa217ba097c02310fd032e011951a804b0d441cf4023825e2374011802500420054194889e8047156c012806700c60ca401188d0804b3b0c01240c7869e159a012c12f1116003c47088cb1f2e20343b480cb018e019c032855b11ae0c54012857b1106008c00780c90042005498f812d023e0bac46081f711a60e542b38886804b156c333800f0042005401288cf0ac6238c0968c5a91c703241a8927b0d7a18b401d40258196009422e876091af0d9c064488ba4e61454290806500c6008400a85278266387a224c0c900ce019416d8367063d080e31688848047005401188d703fd04be06484ad049612b400a802311c61adc224857d025e149c0ff80c90196019c031954928a6234432a90ad07261b52097c8e3095a156c2ae8c87002a00941eb8023040600840978849111636e46df846f0001230603380631182300c5fd822717fd300e11482331b8901a6256806900c6009400a92150fed238e25680c900d2019c0318025002a008c0ff85270fee2344222839523d6363a46bc0c9069e0054011918325f1231608f90249183019c0318db317f208b46da40b9819202e400a956516d2028245fc13d05aa4fca45bc36d2165227e09992e0908b4b9c4718845113d21f603392e91b9521160338065027a38d4033806500c604f49798c188f630dc418f452780c601a425684450fee) (ReplayFast.packedGroup 6 0x2ca2620c6a5108d2d46343838317fd1c0628785151615112e93780430895159628a850f161913ee2ff845726b50f8e3528d868543182c37c41d1839e3e5c40b878b071a0d7c1ae88150e32202c3e0880d0ed2143c336811f2b0204640b381d12766362432480391f021c041f1856509f5015e02b82a1279a15842b88cf71872178c5a890e7168130e650490e713fd0a8602b8cff1872178c02b8cef0cd6310467d8d01133e2e141a6855d095a0b6c2c4856110564ccc1aa860b067e220c31a862f21e60a8462b4d01970a178c68081cf213a145443d8b189a030ad415c8b6514a530e602b8c4119de2e142568a071a123404a9885fd1412183467f866b0d464654999854f0ac230e44f64d0999f633bc5c28939039e33fc2a9866b213a486415a85fd21d1340e2aa86bc9a032f841f7826d2a9533fe2878cf699fb140c21a4cfb9596178c4eb4c4186ce2e344778057003e2e142568cfb188249ec0ba84a107cd31064778057171a2e149138cfb055a12b41258c41019e128424d8251005a34840c190d12829310602b8af119de19ac35188ef171a2e1467d860b095a092c0b482db069231040bf8d911872162c41a850319ee420414c919499f712b412585f70c6a1adc16382cf04a2006c0188fbf10f616241eb91310889310612588ef055a2e3400f86a907de31043124cf793ee178c5984cef941a178c5aa4b85a76a2e144ef405780ae1a2416d8367171a23bc6778b8d11de0d9c16d8689049633da67cc01f0d523c1c0694cef896612ac6778cf79cce3212677c01f1d9a186c069836f216533a6766860b18c651e266dd589073132d6673858891fb269404b8a588f272e3447781811cce1e4a456c351255920d62a785530a9625f23c9cb8d02fe5052308c34f0c21083e16d8367171a23bc9cb820e8eef0e0c1c084a68b97199c25f866087a7007c40f81f880af0f4c43d80568b93199c2f788d28b430e0406945398d7218c21bbc37706f2034a1f7c6b10c6d0d961f7916f021a2f5a02bc3d300ae186c30c86890d1a0cb42e582190b92168400f82db03aa0c440e586fb06ca14e463587770746016229cc4ad16ca18dc12886b10d72198429c83448ea712b466893bc8b43007c02b86190c360f4c256927b0b96172410c868d065a185c305868905b607542d083790d6e1aec359855501a643a433082cd1f2a4f622d0c355095a16842c241d585b607522e5c2db0d1a0cb402b861b0c32185c30583d30d12007c18b831b1d26071c8ad8145005e04342e583650aaa23f22e5c355095a334493d85a18a0651e42cfccb5166d015e1e985f70c0e12b431a954720aa1a24346801f065a168410d8c6b00ae1754222859f21f21d4c0a28d7080af0f4c2fb86b7095a2f84303863520aa168410d858920f2140c00f954718d61ddc10c820122da1a241f785cb085e20d4169879310e6015c08a941b24aa19bc59b4835a0aa0054346832d0cc20c641bd954720aa15ec29c93d88b430f4c2fb86070d1a0cb4256916d0d1222b42eb831b0b423a4c9ec44c18d6e15fc31743d38d1a0f4c19684c105b6185c67685030c1651e41aa8689062e0c6430b8ced0a06182ca3c83551d260a52327c11f039e367a260c2db07a613042c086890c9e18bc303916d1cce1584281883498b738fc0a98cac906b4ffc19f926b19d91306344864f0436130405f84ab2289130666d855b0cce1a24327821b27ce399c674883527710f4e66d83d319de130430b8cec8983336c1e984c119de18643058c5b0ac2156c00f86bf262620bc3b48cf70cbe0b4c9d584e699ef199c344829d097e43cc2bd86fb0b9d1306344940d09825582677c6890c9e086c2ea8cef098313041d6847087a7156c32d859f19a60f4c2384cf585b64d2c0eac1d5052933ce0698d21234917762ee85d7093a3982489c71d122533c64ee850713b533be8928cef1fa1193e2ee88ad0bae193c2cf832f224a0344677c0bf2289336e34687410a42336a41ac6b9106933b657d85e7141933ae136905499d3007c8d280d299cf1adc2c1862e99cb400c44b897c99c717fc58d4cdb879e1a341968f4b0626179c2bc8ad899a7343c2734cd1a5b612cc41c85868e3b179c28889ec89d71c742754cc38a2e2baa65cc55d20f132de2a89454996b2c7c29b89a4994318641f885dc892312441974c9f8396034a643c4a70b19216e42d8c86992b49e425093429923180c1344c8f85b60dec9e6831f0aee3a4c0a28347005a4ad2645c5510a922652643c55d086a161c2bb84a6990b3a4c18f4c818d4640ca63fc6a30d4a2d6263dc10108b131e6080831a98eb154c4ab496f8aa6152c4b74c7385aa500a638c54b15d931be96286c698c70d548594c5b8ab6161a489c91315b1316635b8630989f162423c8586989b4dec3b04c49827a158c3ff4c45824e40922e1d2430b8615aa4bac97512d52286450945c8b9f0b6c0e481c5052a0c7a278c2db06f619fc333851b0aee3eec2e7831f09e20a5246ad397063d047608e88d50cfe1f5246ac11d187e2352620c36d06921a1c93c93431c5a23ba61fc36d20da0d24333855b0d7a30fc5539008987f0db41a485770dae45cc1cd4c3d8c0e13e261dc6671fed2e162f18af491ab047446a8b850a9a2bb461ac57112411f263e4852c970b04742ad88d50cce019c5578af9173e2b8c0e7866f1f2e)) (q (ReplayFast.packedGroup 6 0x15c02e86050196187400f8687288607fc2e486d50706222c25983d28b9305942668055003e017402b944303fe1814065861d07022d443fb83d2899b017402b8605019618741c0801f11921a1c332868d260219742ce94871a26133437c85c907061ddc2e686368b93175c98044cd80ae01740b286050196133438786cf0b91032e00f862f019618c2387c05d02ca007c02b84cd0b920e0c343868d0da2222c2908cd08b93007c02e805711924c041c0868d0bad133600f88c90c0a1a1c332837124f20ec40f38d13099a34748599038899b19744c290b31d15059602e868d00ae1a1c00f88c907025524302859d1a26172432e945b0df2175c3bb862f0d9e18dc1c180d301e203b432d86650b1205943cc832d1d26151c09888d1099a515449946f987021a1c310837124f2034c0e4831e8baf0cb469b45c980ae0174a26954916a23fa40a2805d003e1a1c02b860511921674689865d06f60c7a1f1d35906060f8c84844d78d0e1ec43cc43818702187c37c41d1878e074223dc6a30d4a2d7a219c55312650f2e4ec89d11882274a1b7c6550cba196c33284330202051406681c71a6d0d9610f82a305010c562cc8689003e4fe41e683c7281e17220e8c599079a172202ec0570c0a01741b784ad215a015c302805d10d20744332801f0ff2006487482cd0d1a12b4125832d16d217dc017836f1a4a140c3a2909f0dd207ec30584a10b121aec2aa836528f20d54a8e831486df015c302805d03a212b4125801f0ff221a4332868d24ea1a24a29870f1a660f4c0a0832d16d201621b2c31b06ca178c5a5937116450d964f9937114090c6e4a085e31351074602b860500ba17dc256909f21d2007c16e81d105a2542c256860524ea1a24a2983cb078a3a2c0ff867b2576473c2178bd70b1907460e880570c0a0174256909f232e23ba0e8c05700ba18140e885ad1092195408443178aaa26ca0e8c6210c0a17dc874801f05ba199434494530e1e33e41b7800525763bb418b836522a9017602b86050d1a007c02e855b2ade1e8c43984d703f617bc0e8824b0c6e18bc19685d709f2473ca8c831a83a3015c02e84d70c0a156c3d1868d2a6612cc82789bb0cca55bc2558fd5003e07ec2f789e71a2601e43a28033065a13e418d8631110a11ec0f9826f2a2e034c159935f062a2de408093030a0627e42f0882513ba21ac0e889ce93f34fb449d431b8c0a007c40f8275063616b24ddc6050ab61e8c00f81fb0bde55bc43991ce8baf156c86f44d780ae135c02e86050c5e156c2eb90df0c0a42b24d9c5730b111e8e00c83cd09d6343a26bc0572a66128c302805d0ab6175c4f386a309ae0efca268e8b09d5135e26b882520ae54ac4d944ebaade199400f85ab0cb6195427545d78c0a55bc344933128a61664aca431985fe458a02ec0572a66181418c89bb13ce50fc6a0866b0f4618dc56d81f304ea01741df85670aaa175a174c2e909a1017618c80570c0a1e8c31b82cd15b643bc0fe862f056a1a344dd89e7287e28cc0fd8d1319e2127c19689f900ae16ac346805d06aa14845584adb80ae18143d1862f0c160c6434689bb13ce50fc51981fb1a2616cc7f490ad019e27e4a2494788f470c6402b95331376181425984ab15b618c423d911321e21e8a2ebc9f90bad33c6302801f0b5619544679501065a540a23dc47b0b652b6e25584b306321a3402b95331376279ca1f8a330c0a07ec6898665003e0ad440f8adb03fa43bc13a931b07f227e46788aa1065a32ba678c057003e16ac32e8655119e05049778ab093f350fc4fc8cf10a0e4b8a558d479231a332c40b932d15612b6e255801f0632207c34680571376279ca1f8a330c0a07ec68985ad065a0c6e02e81c7063528ce02b860525fe145468890b29377015c30283b10cca16649e08d1c8633015c3028d470631135e2f385e11376415c49d431980ae1814a99946d1a3a16746898319146647bc31884ab0c4a03346a089e715b60efc2d3807709ae04a44fc8cf095b7015c680944c94670ad402b868d2a6651b468e86050b3a344c6a089e70d46347c1df83d12b16012426b89f9146625d467885e3046e08ac56d812717f5350648185e70bc2154c49d44d78d461d148ca8d2b09ae511c25b8127129218044c74d1f856a015c346953328da0fdc4f386a3289a07cc7dc8a330a42347a519c68d273627e44ba8cf10bc628cc300826893f3179c2f0850b13f1347e665890324323504a2381271a3d0c66302859d1a26195432e8319063e3524a9c91ee9a930e4c15282d12a8e12cc8564d47806200740ff953489af135c4068695231a18fc530901298f73a4c63d4d259a4a4ef26a0c66b2765135e3db87e709ae511a69ec49f2779344e10f95191a252126302801f0b6655744244d378b3a087c02e4b158bfe2c522ebc5d705d3192425c84b705d226222ebd02b09a1086e344861b0436175a699c4310b524aea695d18d2432203498494469a4b24543174d1f8c06251268ec605260244e42d64d1b820204b40288d0e9a3351740d34d17a2260a124e7d559139d345625191ee9a230d541c9907d28f10c6e32e831a9a1f007c2d985ad079a233a657ccaf1bba05647574d09aaa255342d94d019d16051218dc65506330c6c680831894270a8c0ef49e79426279a680c67b2a5933fe34393ff1cce323a62bcb0b0a92) (ReplayFast.packedGroup 6 0x188e08f90128bdf080402b89c708a6257404b8d308bcf467c3b885e70ce2465435294928bcf015c2f7445580ae48648ca86710bce27320d5d287026236da088c1ab08aa02e4088445581721e3c7fe924d127102e605c8c7e8357115402b81ab0bdf179c43c892c83571a943c78ffd00ae140c2f785c9138e114c4ae81ab05ca0bac121864905a604548ec834915260d140b4884c8bdf1a9402b89c708a62cbc4ae45e780ae114ca13444ba60a112a2e4c05714fd115602b8a9a88a3154c4cf42e98cde19c454542198c0617fc52d405d80ba1144174806708aa01742e488250432154c2f785ff0ab6179a2f7c05d13c6178c57e45e78f1e4a347fe865b279207ccaa442e98bde17842f3805d00ae283c4e4893b0d4a19c42ff82e88c3b1a54801880c88ab17bc02e943f08aa019c02e86230bc6209410c861d13c5188e22a806700ba015c5398afd12e6187616a85ff0e6d0d7e2aa835e8c2b15440938c9c88ab017422a85efaa66172602e8b8488ab50fc02e80570bce178428889c90ce21a54406876923e224ea228c55d069a47ac5c2435f8caa1722134ca2f048b07dc4ee421980ae27042f18a72836b182408c40cb8d1a54ea02ec0cb00ba04963038119869613e2065c0cb00ba0864275945303e64cc41e683bf0c0a007c464953300ae17bc08c855b0dbe186c0ff81e1075a195c092896f124215cc3fb858d0a063432092c0672519046602b84eb00ce29d450d8899113a29944ab8a7918ea400c33586af20ae06d40d58269105e1dc4074845508a217c412286c505d604641af8c5f024a1b6a2f7c21900ba142e3028b6689d7180c2ff8a3486af09a482b82b51a290866065805d00ae1a3461b855b04320d5c281868f09d62eec53b8c71023a2bec557835b18dd086602e855b0cce007c94183570a0613ac10c862d086913ae27580cb186e019c47d850a86af015c0658c3706ae29c47c8880f023a2bec33593d5112e175e08a92d515d90d5e0658c370bae23ec33883568baf015c08e806714f231d48f9450b9f92277c9fe8a3089d7015c0658a70881b43cc2c440cb80ba199c065855b27cd025604a8b77197610546644209aa4a32b42088f4e8197017402b80cb0c0a4cc4a2985d70dbe186430d941d232e1814ab780572662514c36f940b0c160f341df868d003e2324a9985e7257a0c94104850b083e10345db84ea8413156c0f985e700ae1a3474583250c2a4ccca3c856106aa1d841a38209234202ec03f858709c235c22ebc05d0ab6032c30289fc89d726d482b8934821319ec0ff40fb9d16060a065c5e70a2e032c3428617250203242b08c3913ed032e07d80cb00ba015c275867118fe042452c8b590c02465403a93d5022a152ca728b468213179c2da810889d7145c63f8a23153e19ac54d8601232a01d42a58a9302f63b8ca03892689af152c4ca44d58a8615bc4504373803e1a14abe86170ef24a041ba83730d521fdc31a40cb8bce26e40658a091272180433886a505d3145c9f540fb8a2e032c17482d500ae01742f3868d065230fc0ee8ced06aa03ec4fb42e98bce032c4dc8a0912721a943008553241108be098800083cb10d4858956482d7025c093800080bb017402b801f1192514c0f984d702d60ba40f28aab15c229b44ed84eb05aa08bc13e41e58bce0792174c0570bde175c8c685e7101a1da4275416b80ba135ca2981f32662007c464860500ae05ac28885070dbe2c445378be515d508be11787670ee63fba0b5c05d02d6514c0f99331077e007c46495330cca015c26a8695101a1edc9f385470aaa0ba230acd0d139917be6868a868baf34344e145cd8b9a192469545cda61a463226bc4d702d513ae9e48a6c87b7188c31741e58a1627a20b5d46d00bb017400f874d0d62047438e85e700ae032c4f686710ef24a0434286170bba0abc2b089f7062605ac2a783db10790176489805709aa017430384eb15f629c46748aaf0d2a205c3c581e489d733b402e84eb0b6a032c2f3810889d733a467644d7a5fe015c84d405d80ae01745388a3113be13260fb8d0c82130424408431598fe2a245118a7f15360b76300884680bb015c26a805c843300ec2b5843506d20dac3fb41e594ce182c8d994d082cb19c416a81230a2a4952084d18d10163e647418a67091a0d6c40b878b0ee620343b4887727924754a1d9093071606bc9bc40cb80ae271c2f38a7080bb179c38e805d13da0b5492b405d938e015e0b2805d00ae04241e4801f0c0a232406582dd289a55bc48a94890eee1322084c16500ba1a1c02b86650d1a007c08481e50c1207ec0fe956f043221cc01985ef0cc2344c2d384d70202366a10cc599003e55bc2d5940d043207420f2c10900ba0e048cb805d00ae18140b286871d1607942758b5106f60822084c05702ca0c54aa4805d0c0a343c1c086870d1a0dec08485d689d7155c2e585a709d5172632d85710f2e03222b3c3530acd13360818d8086cb489c1b242c985920d3c1cd404d809a01440d443ad8b324aec1d6940c8993007c46486870cca1814065861d290e0e0436a86f90e1e072487084a70b9a18520b2c05d00ae1814065861d003e1a1c3328165099a169c2e482dd078a198438783830eee0f4c745880109911c3e33286870b4e007c16e86610702232436a86f9021a42aa37cd221063d17260b284cd00aa))) (q (q (ReplayFast.packedGroup 6 0x3a424041d381ce074a0bcc02f02f116fe08e8afa861f02145e54143861e050a2d1c6a51a450df6066837c85470a8c37441b98ce206e21b0c2b506c103960728c6088e7152c23945658aca310a295c54b0a55029604580a483a706cc0e9459f85aa1dcc2da813d2022045c8ea83550ef2247208bc0410ee60b54ad286a5022d165e9f489508b0b2ccc0898b428a8b00448e1830528790f5e02983d689af053c73444d392f6153458444c38a06163225ec5530a9626620ebc51908aa151208bc11703ad0a6e2a989a08423154c4d241d78ee604f480882f903ae0a6c108873f0db2165c25e86dc895305ec485449f8c1a299a22ac1472112130c981444b8aa6135a1f1c5530a9624da1e9c54f08a90f2e2a9854f13050c6e2a69354851f143c54441f985aa18520bec66f0ce22a22059c3c928990046059834b187a004202ec66516d1004605980110c0e0174136953080bb02cc0fc84ad00b90046059805d002202ec05f84b107a5004602e80b3003e00443fc801900ae05f406784a904963efc0a4868d00ae0f8a008c0570166181c02e817d28b60044254824b18fe1a3c6778cfb051e140c5b285f7056a127c22083bf19ee3aec2e48ce326d50a3e059860700ba05f4a2d8057002233bc254824b19f602cc303805d0bee182c53383ca802312a406886070c32328431a916d043a1bdc00841ab869e181c68b81a082fb02cc02e801f051e0c6c0d587f906fe05f20d5c0570166181c00f828f0e9a06ac02e8cf716ca09b43808695101a46b43db85470aaa527c2258ce3250e134a271c2cb16c90a3e059860700ba007c27187f905c62d94147853528a5138e059860700ba015c34684e30b3e2d942fb82b504da46b430585550b0a2adca0488f28b0b4634a3c880d10163e642c2835b079516164b38abf2822400c5634535903e09ac46144e380ae032c059417d869600bc00c889b10de09340be80d287971724acf85be8723069c2a0431b8c0e007c40f888b0c610c563298390851f12b485640b3862a02ca05cc0bb06ea0a3c01d81c50c521b5a059c0b90c0a1994a98805700ba02cc05c860521d20c6c82a945b095a0f2c0a4868d07c70cac02c431b80ba02cc05c860528b60c6a11dc5a31a1608ec73740b98166007c1f18535017211ee2a7854b162502e605c83e30166007c29a80570356527c380924888974654338866d153111162bb86d687c74f8405c87010d1e0f8a1e5c01f0c6e427c82a8c6a8637015c3468329095a007c18d86b70d720e7c31486a920f215dc65a431b895a007c31b85f7059e138c4498cda85d31b3c58241ab8cda0ba2059c0b900ba02cc0d58605095a17dc85684a124f506ae0d5831590f601720d5c0b919de02cc05c805d00ae12b42ae81ab19f60c5428185850ac214542e48a3d28c627b218ac5cd062906ae059805d095a015c93d84350ac2140c346832924d60772059c05d0356181443480b901661b7c25685f7215a127c250831b0ea6140c1e540b380ba02e40d58057095a47bc30285f7215a127c250860b0d1a0ca4aa587530a06162435d80b3073106ae05c81ab19dd10ce28a8b1e835701749f084450a06112c35180570d1a080443d832908661a3c0d586af1ca21dc4926444580ba21ec22244558aa62602222c68f0d461152219c5ef0bcd0f2e5308057154a548c30e8a1708f50dce2ff893c866b01dca2640b980ba21ec02e801f088a151c05c88c90d0a185c3bc8355095a0dcc064863515720ad41c5858d0f0e140c407932918ad02e622280b900ba015c19a860528a607cc25685f71972140c1e58d0d0dd90cd6222854700ba10cc19a46ed8a9e2a1a1e5c60b29b64cca19ac335163e2cdc05686ec866b015c02e80b9088a08043468329066a12b4356918d101a1da418a85cd079614069fe8a2a872f0ca41cb44458172017402b868d003e12b42ae844511921a143a686170ef24a041b9857706c603242fe86b10d7218d419582a520f20b44635850301da0804a4f917b275a3f0428088d12412271a222c0b92a6602e402e84ad19fa1112376c057153d111663f8454866b12b400f80250dda0fc4650908f066a006c22246ed83ba0b3c4434455a7c21152222c6ed08891b7e2a9854f130d1a3e2a7855312fd17367c888170f16299c8be94d0891b123438245bf80ae2572264d4610b7d05ae51e8601163502e602e801f01723a34464933128a60efc93781f308b605ac02b83570a8e3434219c50320f10d5e2a7855312b10b762a7843282d7015c0b582dd06ae511ca548a3e86af0d5c4a98ebb12910d5e16a91f1024e185428393c30bfe292216eca27143a287c28385cc82d7132416e93fd1a1a1dc47fe83570a0e05ac36f898e86af511ca6986ae85bb015c1ab895912c2256c35282dc86af05aca238a830d4a0d5a264c05709924f243b88ffd0d1e05ac49e86df8d4a18043c7468fa88e27c435286ae899324b40b589c2817302e42648553129913262a3805d02221a3c83c850309911a3e02b86238aa62572088c553127102e69f081110bce02e44dc894d14aa28ac80182d50eea1e14406907f06aa0d6c3bc8a58817304442f3894d01720b5431145e780ae288a088c68d00ae0444192820100ba179c281844b0bde1a3c9fe81f70ee22ebc357468f80ae0444346832500ba179c281844b0bde24e450482d50d4a) (ReplayFast.packedGroup 6 0x113c61944218312008a114d2ed04524baa20fc7d902b23612179c2f322421066210870f084a106420f8cbe8ddb332c44493250dd91e5e5b88b811bd5108638784210836104c66c4421998a10847b843d5805e0f523c4ce65240230aa1d2cd07074a34a2387c70f0f12105420b8cdc8f13335c20e8f888f0f3e7461745b18c0a16742d8453b912614ea227c44f045208ea3c1d03514c51dde2ad8fd48ea71d4c2dd85bd1ea51d4e78685b91e311cfe7ae8f4d08de353a37cc6f918fa16e4644471d9e3e3c6c1ff8f248e1f3dcc7b7842319811c3684791f507351c1638292f118da08b477547059e0a304c76e45d18ba2484a37cc5bb0f111bde1359456812b02543c145f199aa325c2f88ce08ddb222464944c98cb6195c26446e99f063ddc2f88f2c8dbb064475946d9966a2d142b18b5a8413082436c45e78e1a179c7a48cac8db332cc7ae840b1ea11a568969213278918a603881628c3b270c09e89e886b315541ac45e7a5f60ffc65345cd92de17342a58553133a26242e089968b9f143c59b45cd8a9608522e2c9370a9224ca2cfc6870191165e6458b130a9a25fa2bcc4bf022e0ebc2a14515a3b6237446945018d5a2e4c5c5844d2a2913fe0fb89c489eb153c53f449f92a2049c51f40638aaa018a1d3c08f01160a1a17cc5910c1a3b7a177c5ff19c90aae3039252851f0b5462241b98f56207c6fc80d2827f1aec35c82ee822f12fcaad400b8016045c09f850f151904fe00585150a1e045c338850300221a3458784550d2620343b48327249605447224117822e002c34688f30016045c0dc85170a1e140c09f8a6e8373002c14781178372199408b800b0022145428786710d2620343b4861c8373002c38081178016143c28b8117002219c4349880d0ed206e4a9983a68373002c08b8503027f0f2409f8470822f002c28b850f15c60044005850f037219c4349880b1f32203408b86a527c21f142b08e83166e1f9c2a58571165106e6005850f157d045e08b800b00220aac28785150ce206e44bd42ab8016145c28781170ce20044349880d0ed20aac17c83a7a49a25b217cc60910d10aae00886710d2620343b485ce83730b5446241178022002c08b87090a2a143c3388693102e1e2c4058773101a1da416a93c9249605440ad82f9071e089c4f4411780161a343848ab6801700440058117139629ac0dc8439144906e6008800b022e272c5358697102e1e2c40a8719101a1da40dc83a712c106e600581170e1215e45414117801600443388691022e0aac406876903724f240fb85968373045c00581b912790aae08b800b069600443388691101a1da492590910b9a182427c4117aa66045c00886710d2220343b4800b14124ff452a411780ba00443388691101a1da49d4800b0e122c6a005c011093e002c08b82ab09ea1a5c40b878b102a1c6440687690872250c1d3c1cf0912047c1d382ea89eb004434b880d200624b224fc2ab022e002c0088955137e286408f81f727dd0aae08b800b055510e634b88170f16204c3a582b9212e07dc120815927dd0aae008953314d21a5c4068813102e1da43a5878b138e114c51182b9212e0bac0ac8240822f049400882ab0d2e205c3c588150e32045c005849f0d5a51544ac89c3039e122408f8438893f004408b800b0d4a0d5c8e14439a7de0e9e11981668557045c00589550f3e06d4534411780ba002c384857914fd02be0bc94ce815b0aec93f81a88017045c0568011001602bc1d386710d22204c3f2880d0ed2202c9e481f328a6127c9fe82ab2006253c21c8948893f1da49e481f328a61a9492684ff1276164499b849f126a12ec4a08c35126d10e62c88438874f1814338869110161dcc40987e5101a1da435282d52792492c0f994530a020e9c1818591041a4cdc17c85c509ea49349d4897a8a031da41d384ffa49a4ea449943a78cca0b462ad91ac815f19c4348880b101a1da416880af0ee60e9c2f34439841a0f842e243a785aa493409e896885a34934497400b822e02b4302868d06560044256886921d23d7484f81311bc248f4005954705a236f407682779eae075e2338d4e801712b47ae860521d2002c13a82770ff247ac6a7802f0aaa119c2308f56822f54cc056400ba8a6094c00581fb0441002e1fe8f5f289a3bc478b9049087232cc0058f5c815b19c40088691101a1da40568d630ce21a444068769279204949268e50815b02b400886710d2220343b4924b022a1a942ff919525aa11ea056c0ad002219c4348880b0ee620343b482d50e12045ca098a45291a40448ea82f906aa2964106877914a5045e05680110e1219c4348880d0ed2492c9e4880b0d1a0cac43b89f7022e167c0eb84ff07c20e9a056c0110ce21a4440687690c5200443388691101a1da4056850113ad02b63038075015a2afa182c1210aa20c144214629a49a259a267c4cf10051876926897b2aae2c2a2f7ce0b19ba056476840b18292468484480bb016102b60568aba8bcf49344b245cfa49a262a27fc80b0ee613fc16a85bf06b640421d3c80d0ed20d349258115027a0e9a27fc55f101a1da44078a450c02492c08a834d034605ec44b8b28822f045c68643a78abe202c3e0880d0ed213fca02903b1c7605ce0a381730291045e08b83a68b9b49344d0437986f2173a2e4c34f29f512065c28bee81d3)) (q (ReplayFast.packedGroup 6 0x2d441c080d3103e12cc8f740b387021a1c1bd8c8f065a075201cc13f007202cc1058011007202cc09f8665036a0d5c9c641b58ab6180c2ff93e729de13aa09fc0390c0a0dcc0d0868d09f204fc0da80390ab619949f38a6100221d1434888130fca02cc1438b4f05be4232143c039079a156c91f82c5119e552209fc32d027d08662ab82c4836b00e40da81a106e6004401c80b32a921954332868d0ab60864ac88e93050d08663a2869110161f0440987e504320b7c9c6421989d608642ff86031492543c52742df8b9a12f2162c1810af10a1e196846c8417143c66141138d0e0d2c1bd8bed27fd00e633281a1041600e4aae8381043e1a1c16d834b06f650049e693e70a62235201cc20b0c12068400886650072534c3a2869305b60d2c9f38d030a8e044c1d440398072141ca26820b0c120d2c18282cd1c260a1c16282b52aba0d943328d0303421d141b980110d1a1a4c1d488170f160b7c1c58355256a4e5ca7142df8bfe2b0201cc20b0696513400881a10e8a1a444068665041618246818039169e20d43db83bf05be0b6c089cb152582044c5868b0909f62c3a182c289108e384a16fc8ed1fd614ec4c4420b80221a3410585030aca28ec3a0866d0d4a17fc310855520f1082e0d080110c7e0c14355854707960f4c41a86970a4e2034409880b0dbe1fbc3f28f9905b6183416f8b930d862014105844d0ac20d544ae85410cae3212182c0110c7e06849c691c30a8a1a5c3528527101a26b41828b268c7f1ab43fe944680731a5c01c85458a8a470c35386a526ea50f21d4cb4f0c4219ac33686df13520ea459146218d2600e484645b1920613ac84645af87c239544798c6889a31464643446d8cb61e921b9c373059611b40d086052a9217dc7fc88ee88db54cc1b982cb06e6134423688e100221b72236c39508d913461b982cb06e606844779211288616c2206c55b08190dbe09184d0827f16bc1b7813e88db181427c437383420d241b3839a86af154c28b850f12d90a3e1b8839883430684147835100150a3e302866529e106864c1801128a60a3c54081a106ae2a0c35288b2834311b40d0850306e6002a236c1a1130611b224bc20d1a59068600584970342090c3a19109069e0044a298983051e2a04348880d0fde1da4aae86050cca492c84885ff0c4227bc2c88d030bf2115c4f5462185960884346898e892f0044a298983051e2a04348880d0ed2002c3108553092d18864a38932892f00443489447101e2662147c4970a0e1444281828f00160dcc537449793060a3c1ab94532aba088400580110d1a125c1658743221214ec4c7892c8a77049c268449793060a3c1ab94530022513c24b44d1a4fa4e4c3484497892e2034348863f0cda18544af44978ed21edc24b84d1125a51bc4a144cf895614ea1b9d4530c0a12b487495490c42427c3178655133e18941b6906d13390a3ea29955d0442002c14780110ce21a4c406876905aa4094093837327fa133c1658743221204a2267c5ff12a10a3e16a867128a6260c008828f07960f4c2679024851f260c0058011051e252490c894b002219c4348880d0ed247c43db8931130e22dc46e4931926a3fb4498494b8ce21a44406876923e21edc4bc83c312dd252600886710d2220343b491f10f6e12b4aa4944d04960efc4768feb271a252c1af8992851f002c008868d0a22141c147897528a618142569549049617dc2c7860b126a26343f08948933f12b469e499d97fe2a9a147c0110ce20a3a1d4c127075126663c7943d00ca534a4cbc127294e47c24a5c94b27fa24da4c7c3291579261e338902327f91b7636e944c930b2a9cac2857715b91b7636e8d4e9307156c00589818c0a25ee332928292df4bd44c349698d760a2223ac55308e9251e4a393fd12b125960fb8f8691ab23549584961a44e51a24aed27710163e64335938d05de0f2c1e994410a79255633586a3129e42324a9c0971481253e30189b8928b23447f18c20927b519481744af895e49fa2d0c60521d10e0e1c185a0924f414c876828492274c142c6490b927e025c4de48f39caa31f41138c9a91bb251c4a48fed12891b365a2845716ad098e13194af2871038630386cd0d9e0382462cad508ae2b220dcc6070371230e2ff8b56913b42f485945c58b8a15342a889ea895f12bc7df403f897200fa2e9d4f50ba5226e2a989a6913335d496e488980022f740a78d0490f30adc2c643fba28e0adc05f83fa90df053461142efa33a1a4401cc3cb0a9e203440782ee801b00e4006486b96a2222a42cc68d0a2e2e7a14dc45123360a6a426c66f0cda2cc2424c1cf0329211ea858b3c874b180c52c4251819a09441d247879606115c57941ef8a1207ba1d2c33f03860d120fac3a525da096c0fa441f883e1e1c608483da426309431745e1a1de3ee4412444388860f0c2f04825896618da257c4af0b1920562a48551131120467af8eb302aa3912068c0d12761117e00e80310122131422f47078cee1b14383883090071a8ca2f45e18bc22c62363d0330d8e182c2b08c590b0d10064018f6908023dc42038f6c90072f3c42c8f6f08123daa200c41308023df2221c3c316390fee1fd84428fb30bc47ee84408f8b1a9c91647b199663acc0a98e448f571cb44de479fa296163226bce0b09ae33723ccc4e115411c3e04b8b00889f) (q (ReplayFast.packedGroup 6 0x93c362882f0fde04245728ae70b2217fc2fa424f86b629bc1aa81f302122b8c12a8245145e18241a5824f04d200e457442698d06344c0d042138212217c5718243042620dc12ac35506b629bc16d8bc304d1084e12181f3056a09545178609042507ee3068ae68213042457141d192da047c49184888213166430c8a2f0c12374c0fd85ab03fa04243448665119a074416d91628c33042412986ac8993463c7d142e18faa2b5a084ca6f0212186c998945303e60b840fd821d075a1a0457480111f0d0b8651786650c0a54c44b68ae70c02514c99880550aa640dca29933100aa042430b8aeb0c0a18642cc8665119a55bc1708fd1099219843408ae90bab00449c6410982122b8a1edc2b5057218c43038a2e82130424344859926621754216930e8213233457188c926621814a298aeb00aa07cc41a8ecd02120f6a41aca6f155a46cc13e46d386f61b4a345c01717a503de25980f68c9f0c8c341832c84130824327429b8caa197414d956a862b18149f1862f2522126ca0e930083cf199401681e728661a2a158c865068d043e33081e7021e236a0efc2b103be0a7417e8314906706a40d281032b5d20ae4eb81f71455208e05e80bf01e61f06803867f2a3d1e966a28a3c86170c2c6a88d528e93004499e44f3a5464584317441988324584376446d9046100c20e8c528467152c236422d810e499a113c1470292006405d8fbe840b08141168233044e23cc2798c18846731a42798c16845b3954119822d1c4912a670f8bb509521d240ad8c1489532ed47088bf6892312a42bd42058f8213cc713820518390cbe19784910f49098e15c826290473adc2088c5089af18ac460415d89ae05440ae8c2e900b56d49a0827e87ab00641ea47fd80fa03cc2c6425184a2060c9ec47eda61e552c8f747c9854a403a3e0c8f31dcd1ce61fc83f7017e1ce234fc6830d3d18fe31f83f68c9f2ad432789768da307b4096887318f1108689692130da1037e06f84208f6f156c2c447a5893a16223c9c3e1012e357239dc2b919211b7e82a95470af51b7630282a289a3156c26846c395fe2cec7f68b2088e7164423946ad8d1256622e0c675171620cc2e0428f86a20a3a355c6a30d4e2d1a004c21f28ca002234dc34b2801044ea6b81128ce32c8409389a68c7f07b439d463da52e118231dc51b20351896303834b05b618dc31884ab057d18861e780948b9b1a1c1bd8cf48b87194ca784579819a033c312456586ce4d2a2abc08f104515160bb8344879b3f44892849d24f50b0e45782c3079914de018936e8a6308040124427884e2aa20edc32903b51476397819888a319c4639844888970e1c0054449804a00e4346851d00ae14c4347844b0aa6149c4c589a1134a19bc841880b1f3211245c5876b08a20d54344832d19e914c628e854500ae14dc47185308a8b00e463f8527293d14c602b8537271a00e459b8b330d4a207484687ed0c7614c229bc5ff0bfa00e459993e1134214dc2a0c34b09f22c6a29cc55527cd14ce2b1836e8a6318f43438527042a115c2998fac8a3b00940054507812e115c6b045018a720db41cd44fd89ce334c5c384e489f7048c27e44f58aae15e208bc557022d133e3028868897b147434d448d8a9252d2236c6a509f511360468cf285070a0c422443389322282164c0b70591103668d813087cf15343e4429f853e12321e9c0e71bd906ae16581aa879b490c48f43a5830a07a21cbc5571836476214dca13063d0096012829b24860e5c1b88c9516a20f9a1cbc02505361a341cb924306a20ba41d24397a4860e5c1ba8351074a15d41d4c32910e10e96921835124f612cc26743978dae15d42bb86a90a720e5a14dc68d053600921b9c59106df12ec239429b86920db43bc8af106520e620b2c55d2af10096012868d02234bfc194804386ce42ca012c02502ca0a6c0888039004a2964506816506de015c5aa866d10f600e42df80430a2e408a1b7c057163e153c58f843306dd059601c8025022208440b288fd134a296450681f7074a015c1ab8b7f18590d5e937930520ce028c1de840c82cb269402b8b1f086614ea088c0250072044434481650d12015c33586a327c242343c9844a85371a240b2c8ef171a05dca584111804a00e40b2811106ae015c01c93e12106202c7cc880d0fde1da4407866b0d4642340218a07112e27fc50484bf0a01010e2af835103ee0bac74b81152aca068c0218e931add044601c802502ca015c841880b1f3220343f787690cd61a8c301908d0222504c169834905350d5e02b803906ae180c9c68f7908f50d5e33586a30d1e180c846416582ca21ec02b8a531462295484188130fca19ac2e08a4482cb28f42a78057210620343db934914890096008816500720dcc506868d065200941ab437386e628321c5c54f0fcd0dce4f6854f12a905960b28039153e259452c41dd80361c320b2c1650d1a0dcc19480258b860774012850307150dce01c855b0cce0dca1c5c3551056158461d862d24f5059601c8165210620343b48603271a4ff427a4165947a05945114357929e0d5a1b9d4b306af420c4068769271a188c182d24d1cfd0b7ea5b8828850f23849829555014507561a892c8836b0d349ef4039a8a600e20d0c2db190a0d0201cd533007102ce0a78e1c807306841b980390d1a02ca09fc6872afa) (ReplayFast.packedGroup 6 0x11fc20380d504e61292146c40709663c4423f80d5094909ce075806109663c4423f80d50f5e1eb43ca843101da3c040758c7709663c4405f8bb305220a4c1468f091e323bfc22e85d925220e8422f827310121b2c2da82be876b3c5420984451e1e0ed423b8c7701e20f6c78044779d3611dc0ac8dc687b70a4c1ed447780d602ec245444589663c4423f84450f5e1bbc23b8f0101da119c69c448b863a103a23bc40709663c441488f0908ee34e42328f0b0916183c63b448b8efa1d9223bc0eb18ee3a6c0ac840f2256371a222c40709663c442338d3901da30a4780441389663c4478a847f082634e407580ed1e02111463b805b09663c4423f80d50f5a10c654a8431081d111620384b318523c42209c4131d35110e54a84319d2639f2209c4b31e2202fc23784671e163c3c7258fc71e2610c40af8c76880f12cc78880bf07fa110c7898413080e3c2c8918f0c888712cc78880bf08863c5c20a8e4b1e15110e2598f111e1a102478b43db95be3c621dcc40f02b242bc6e34345881e056418e8dc6861739f47498e3085f33a6c63b840f02b241446e342f58cf65162131cb990d7909361a682db02f6220c1a283550486098a109c0571945076e3408520834f047c49941259076003c5bd4093812604665088a5d0232269c0ed8ad30572122452e81f703b62b4c15c8119134e1e143aa870e823315741a691eb16a5024e30381db15a604641aa834b09f22c840498b610d460d6c55192b316ba05a42a785ff103a2d4c8058665288a0be2049c09315462d74303834b09f22c8408c8355024a1b5432c864d06822da46818169134e2d24a22937323e1049659d8607069613e459084b716ba15842b88fad1691024e0498b5d0696182c08c83550a4e4acc9e593ff169205a42b082430a55046604981251642069c4d385510232084c36793cd16ba2a8c09386a50bfe4d52109c11907722d840d381db0232182c0928b2115a62d4ca9b858b0a06093415a8212849b181c1a586651a062d2425c8b610d46269c2a885a115fe0f6c92e41a78aba159c5a941198c0e069c08c8b20834f093457f81a7134e132c09382f502622e4217ac34b024e15443038d03169212e41e189972ac62a8c3da92b3201651cc5ae424d96a60d2c0d389a7099e2c842a889250ff200642d082cd056a199425680930c16181c6818b4909720c54827830b049a21ac4cb8aa2849b076c5698b6104271d8c41b41a7aa66069c57f8b690cce2f041e78443177d069e30390e904da2da2049c60703b60d2c27c8b21012602fc255863304da1af468194f10a8e2d244d384b9049a2d84abe857516ba1a1c0d3867108ae2a8c19289971eaa37641df91471805024e303834b09f22c84492809304da207c6818b490972084c5b0824d96ba3eb42b18b3a84270dfc22240938c0e0d2c27c8b21124a18cc59e84a3095a2bfc2a783c307b6084c5b086c30f761efc3d4877108ee024c1428289049a07cc06993c916a22a8a109c6a31642153c3c787b90d85076e0ed82f506da092ca9b8ecc83b70bd410981da88b70a341e942f594ba2d7430086a505ea084c551889b09150bd61098aa305aa0d4452e8b5d08b61f34278811505ce1d9c3b98b3b04262a8c16a901106aa0bd40b4817b093513c62ae81a325aa2cec0b4849ba4562d22249c6030f1d116e109845b1545122e3c7845b9ffa4ff450843db8bfe2d7217ccd031691084e1b38b8d0426193450882f902d2269c44d811f07b61cac7fe845b05d50f6e0cc809707b5084e4778367244e084a22dc1f707b742cc52e42f9aa6218145a942f5807615741a881a501da0b0416580a085c3126c9488463260214da13bc123023e25aa102c2050e09062e13b8f5c81fb062c07e808500c2122c14980b50e4228040b6428f8926327a143c3fd0e7240ec1fb8c25005e051c3c4401b8036455a12ac00721bd084e1098564849f282c0fb8a56848b072c41d423d8d5e3e3484641fb8ac604220e8c13d258a1ffa09fc321051d042609f8aad03a250b40e8813f155a07ec537810906e21a1c109c34904d107ee0e8813f155a0db48598ae303a204fc556836d02122b944668a2f13ba08349fe876d0e964b3415a82cf047a178c57488a3249e222c0e2873c83a327740fd8a2f03ee07444b6813f155a2b8c302810915ca0d241098ae9203e29bc720820d023e13e4517896d02120a1c04b800108b634b2109c13f155a2b8c30286652506151c0fd8a2f15d6042457285e30c064e320fdc13f155a07ec0218a6e83f72bac0fd8ae913ba0424572882710261f942f182f915cd07ee09f8aad03a227744b6810915d6217c572901f14de0b54106924d0ece1dcc63182f483a354cc571413f83f628bc0e88aeb070e2b8c466813f0016529457441fb83f62b9c3008ae30c0a1994033953112da084c56b8245165d084e0e88aeb0d0e0dec1c3810919ea4f341c084f1065907ee573860115c618140e88aeb070e19940338a6f00160b54574867f2a6225b439b82e083a3042457281fb042640545378ae303a22ba4a99805712da042442f8693101a400c57341d195c6084c80a8a6f049e0d5430286bf02121a0c09b89dd04aa09a41a681d084d30b6c4b081a084ab0b6c08482b505720f6c31b8a2f092a0d2c15f424f8212217c35f8837056a277415c8625145d084e084885f0426))))) (q (q (q (ReplayFast.packedGroup 6 0x431c0e2802721e61bec302857928a605cc646408d804e18142bb822f0c6e140430f87f680c300e4030857f0d7618140b98637011a002c9ff86de811b1814030857f0c6e1304250803902e6009c16786a90df6071464640619302018203cd0f3219219a2030c60500721a34013800b00f2081c2bb8217070218bc91086cf00c101e6302803902e6009c87986df0c6e18c486486fb038a0ac2030ce8b2865009e06280c1016e023c046857b004e490c0d5873c804f009c13980c5018215ec09a8207002e00a4030954f03fe01e2030c027069619943028256804f0314060857b026a030c0148207043e02dc01380170ac206bc36781ff216650cc0304135818a03042bd80b7002e1814332928524ca15f42c0851b0a3e1af498786372a6a0e540df40fb8c1603ec06080c50af604d49878581250904d607d80c300520314060857b040e087c305808f011a04d406e836d064a002c458800d124a08344404079818600a410f802b018a3f4405b801700f200e44928905110216bc46f40fb8c161814317860b044a03ec1468291095612cc14990cd095609cc2bd8207042e024c8968325031d0a4e2bf866522960d2c82a42918c0a199498788a3098216048a590c923be09d482a428d8cca1814146857f25050a36305930e84e718142fb40fb8072181433280fb04ea095e26086bc81f7095c82a80390c0a18bc373953301f5095e16380110c0a199431784c10dc216048aa81c9102108be2ba85770d510896305888e842f15dc1c087f68417156c0e9c5470416416451641c7803e225443089290a0e243a07dc17301f60ac20dfc275229906f622b8dc8836319cc41b41afa8a6182c4458039012624a44878373120901a66d88068835b154c249419386d64b2a001cf431d123acc7958f310006353a0c7c75311ed06261bb908682e7078c936416d88a6271a0a1ca0d03ee296209ad451068d043e1278bac820f085c68941058aa214ea080c0970e1e0664397875a81ff42240b940fd8fbe08ba07ccd7b0b7a35b2075c415180903a60d282c11e5103960e583ba81c70aec41940d5a4ea4c742f48055224101ce0398c4a8133157422440918ae2032415986d480c3007c048832500163d5c4878457125100f67ff8192801b003474d4035826204b408384e4802b1c540b3400d801a005463b80351c6205347e98dc6806b005463b80351b8e056c78990491e1600f421f8f1108de414c69c403d801a01f201ac01518ee00343fd4015802a01ac0af8f13076a05646e3840f020200d401e8061026213848f38f0b025a07b40258d3908d211bc78782f11e2101860e393fa807b01ac1a2403580d63a4c207401580d605646e3840f05b64222006c0b70176003432c8e9b002a34e40758c7700c206140ac82f91b8e012c368401589663c442378f0b002a12cc78880bf08ce4a7c787401580c200d473e80151a72062474d4015802a003401a91e71cfa01840c28e9b030e371c0828134806b003405d82db006a34e407582f8806b09cc0068061030a0cf477f808706723c243cd80151e2a06fc15a803518ee00f474d403589663c4400a8f1508fe003432e86590cbe101c5d9806b006a038c2338abd1e1e11bc0878f0a80c33a6c0308d3909663c4400680991e12050c718846f1e1605346e3840f02aa06b47894099802a3c542598f11001a02ec04c81d307123c04078840f0216051204cc0151e2a12cc788840705bd01862598f11002a3c5423f800d01aa03ac0768c771e023a6c02d806102863c241c4829103a6110c399406181d6103a00ac015037900f60c78dc7008a3f7a00ac01501d23c2a00ac00d1d3603f420384b31e22035423b8c7701e203ac0248f011a72020c00a8f1326ae10f4786806108fa03fc0b681ad1b8e067c01e80f901321bd4072878d1e120a4c1d18f18835b10f493f416d9d3611dc63b804901d634e400a8f1301fe10f49ab80f1001a197432c840702da3c5c2ed897325421d4a0b6cf011d363c241ce90ca81ff06140c4818f1cfa371c270921e81fb06c40d78f09028638c200ace9b001a197432c80bb1766055400a8e3081f3003432e86590cbe2ecc12b8bfd1dfd003674d800d18ee03f40af8f12801b12cc78880eb1a720a34006860f1e1900360758d391d3603f4789800d09663c440748f0b08ce3c3c1d7842b044a148c73e8189035a0c2c0b680f901fe42ac718430b8e4a1ecc3c840e981d603a469c40fd89663c441dc8d3901fa0a362378f0a81fb0f6c74d80f11e020ee469c84b31e220c2c786800d01aa02fc024843d08ce3c3c1d7822507a239f427081ad1b8e03f41468f1887b70ed400643b9801a03ac1da40e586aa0e24072839d11690ed674d83b918ed0c2e006840709663c449ab8f0b1e2e0c2c69c80eb01da31dc4428f0123021bc423287e91e1e56b42da80110bd50c2e00693571e1603a6259846f1e21003678a83b51e1a00340748d38851b11bc14640e981d212cc788846708de3c3c146cf0b075e2b7a074cf1901d209ce78080f1037b31dc74d80bb068903a6041806109663c4423f840701aa0a4c07487ad0f1a2a540de830a801b0ed47868f1504e63c5478780891d3603b4780806109663c44203800d08b63bfa006c0ed01d612cc78880bd051a00341d0c271232d003663b8abd001a3b5a146c6f30f660a32139c4b31e22) (ReplayFast.packedGroup 6 0x30e2ad80c31b3e36948aa84110fb60632061c0e7032210742088de8816f000c0518173009201e401381310fbe030c05b85211b5632bc25481cf272e41cc462845921664c1205bc0b7176a057c9cb8dad0a4a35f2061c0030fbe04c40518173009201e40138bf7181e073c46280c3181a12a405b93970a4a2fd2061c6050cca160c94140a38c0a36c4001807901461f7c3a080c2814701243028db101463154655808b0966000c03c86650ab655bc3d19125209e331c5f580e7080632f40c8832c81cf25dc0e78097156a1ddc51b40a3811618146d8800300f2009c05180e71d9603ecab791251d82104457981fb160d03ee09887df1b4d039e01380790006022c3028db102b2057c0738977039e2ad43028665039a030a073c41d0822030c2ad956f0b0e44947b387991be5030e09885211bfd028e04586051b62028c755815902a637642068e3c8147009c073832c8117009c04580fb01ce03ec04586051b62030c07e80271f0a12cc00183290086028c0478d6081f70cb404540c38116181433280fb0092009c0c48cdf18ba000c302866502e6073c4628187182204c415b855b0eee2fc42c380c3011d061e62e8115030e107c9cb8c468313000c045818901fa047c0b94189811603f40c48daf004e04c415b855b0b0e055c15e41898006022c0af80fd0312156c2c181311c1506260b981cf130223120b9c9ab08ae266a061c08b065a000c25980a30c0a36c40e384ab00f2009c46586550a4216ac3cc80c281fb181433280fba8fa0cb2045c0490c0a36c403c80270cca32cc7598f5702b23784a988131056e156c6a78587087611a47a640038092181433280390022022c5b481fd02220cb465980fb062a3d5c07e90b9021a3784098812d09f2040c13a826f000504360ac8eb281fb181431b8f5d2276075a07dc08b0c0a19940088b6902220cb407d802706aa03f42c4862f0ab6182c098881b1042378207ec03901161814332801102220cb403c8db101fa1bdc13a862b09f24c6c73c939b1ebd03f601c866501162da485c84ab0c0a044400580fb03fa01e401386312a024cc434480fd0d76161c1d6852109b20c3414e40fd8c0a199427c8285066e458a07dc08b004e03ec97f80e7a4f20ca2045c0270116039c07dd3cd0015039e01c86050116009c0b9836d15221b52061cdaf011b0644000408b807254cc04680e701f62a94045807900920044013850b0186161c0e985ee818754cc01c8b4f03e600442818691101a1da406182ea81f7022c3028665039a18142cc8077266200e403c903681cf022c302803902e623ba061c2ef0246511a045d5330072022c046c05122b1022e00580790d5a01e4a99800b0c0a00e40b98049002207cc01380c3011a162425584b31b62107c9cb81890f3a022a046c6bb011a3f2a061c0110a06082c2c340c18bfe4e32046c6050cca1af404687a0816f2c5c2898af2811b552c673408b81161baca1381c680ef550c2d6404980f2009c30285e10b5a51342cd804900ee1edc1e84079804e1684256858b00f243b4824944c80f3009c1fe85a1095a18142fb82a700f249ec43d858b0a3e023447080b70b121aec33280c1018632c46a6890b046e08c47218eef001a23c40a2810b021a0a7491240c3804e21ec256927b0c0a162c28f80790b420ff42fb82a7016e030406181310fbe3002061c02707fa168425686050bee0a9c03c927b10f6162c28f808d11c202dc07e802707fa168425686050bee0a9c03c927b10f6162c28f808d016e242c0478231040e0a8c00640c199663acc0ac81311bc102de01c80110dee43b47ae8cb31e563acc7b080e71052016c043847f03661eb43c6822d052e00347a187b106224d32046c2cd011a00e4008913b03164fc439f408d82621f7c6ed8de1003e1fe400c802f209e118407e84671bb101e601384ad0b16147c03c824b065901e601384ad0b12151c2c5851f24f6168443d83fd11c204c4194832d233249e41c980790002020c046808f1c0e119c700408f978e025c3c1408d8072004437b90ed1b5e30447068e091ba2379c02d829707a501e65d890910fbe208430085d480c30b6c46a402780c2009c302808d00f215d440f86310c6e12cc445408d80c2181406781c5039615dc046808f215a514c42e826b0685023e0e5806121660a4a046c66500c2181431b857f27cd01860138605011a0184047874d22061b7c455408f811a1814013808f0dbe01e42bc8630811f018404680270c0a228c942867f0c3e1604a6686370dba323a030c08d00c203ec2b086050cca023c1038093016e030430f86c90d9e030c5018a5103ee0ae4a98899b0e1e1d5c09acffd27ed030e1038093018612ec30286650a9611cc50a8a5f03ee0ae40d5852902d206bc09a876c835f07dc35f93c905ca109c1698295191d06ae0fb86050cca1f3c09ac7590e1e54c44d540c3a832551459689fb167e292c23985910c9217cc94594128183018404680fb28ea0304aa2832d1eb10306139856101f601840478207012603042c8836f15e6280c52885e50fc2535454b40c1811e081c139912d01f60184046809316060f841968f52816f2b5456483731585023e879808d0dbe009c302863100f21bec0e2857928a605cc158408d811e09cc04680270c0a1994260863100f218bc0e4858122aa34240dd408f811a)) (q (ReplayFast.packedGroup 6 0xa40f085f70b4212b42c48801062e19a4855856f0d52542c005832d20ed00ce01c800326da12fc0198d9b03da04b40c0811680671a3401b800300724db425f923f0cca181468184f5078e01242b9834906660604198800b006614540f081e68093000c2aa8c4c806f30d40014027806e009c00186052ade045c005803926da48fc34686651a0605fc0c0833100660784a194037800615544c040278006155401b84ad0986009a01bd39b004f00e40f98665000615541e5801127ce4fbca138603093d008e44383770015000e03c80270c0a000c045802300ee023401b855b0a36161a01bc6050006008c04580792886344c061866527e201dc06b80db006e012401380b301be039c07c841113c22bf45778231037903e660784f717e5039e2de80f91b32054c5fd40df821210446048bfb0b7a03ea061c0790006022c302802300ee510c0468d1300f2000c0458605004601dc024866501ae039c04680db006e0424208944301be16f42dc80c3029a312a073c03701ce0f8406fc0790006022c302802300ee0234a21954901be0c0a073c0790006022c302802300ee510caa4827701bf15748f481fe81b7181401180770116000c02480790cca02cc277841f01af3fa40a381370d060c6206ac2ff028d02de0a384a8806f181401180770116000c0248079006e023441e80b31d92333c0ac8dfa811b1814332926322061a0428d83ad22c60bf406a40378c0a008c03b8003011601e4332801f006e498c88186810a360eb41d880d51fd20bf428a4037803e000c01195490c0a022c03c8027016613bc7f49443006e162c2c39285200e12ac35d855d0cb2094415f85350c6100de00180790c0a20f40598037011613bc05b94430762007c011954900ee199434c866101ae1e9c2e187a119ce09dc1819091212a182c2c885e503fe53340d382cd10d6048404640d7804601e43028003016613bc1d892350c0a01e4001883d016600dc05b86990692533205bc0491d52056465440b3811601e4013843b1d8900de02480030c0a01e441e8023011613bc6038da51bae0ec47f48037028e11aa01bcda50cca1a0c33082ff08d5008e04593f100061a340248079004e19942c7865d0caa166c2ce85990b4e3fcc15491630d3a562c7f4804f006e0514749904b028e0334abb92b5249e0c1c2bc80b30e6a02dc06d8001180e36ec6f18dcf01ae008a06dc2770606424441085e50c1a023205bc6e9212202da059c0b3016e0c0c8488b6302b217c205bc001182236bc6e18d931bce037c6e840b38c0a02cc2de8303000202dc5fc8c3301ce24ea059c23b01660c0c4b9841117f502ce2dc86f91b9a104413b4037806e022c0018ff30cca197403c865522c6013c2cd958b0b320aa42d3859d0d1a01240138605083e02cc000932b016e303c5f984f701f616f406d40fb9672115c59540e78456036e6898bfa816f1814208818d046e08c46898db2816701242cc8079055202dc26f8159016502de03c804900061a3404585a71fe6166cac586650cba19548b1804f083e02dc0ac814f0822222470a8237031902de30280790092000c2ce859901163fcc2cd958b083e02dc2de85b9018605346898c4a818730c4a8c8c18816f000c7f986650b321814a988302806f000c03c86550d3a022c7f986650cba458c0278fe90b36562c2cc82a90b4e16749f8868d0092009c30280b7006e107a05bc04f1a4e0514749904b028e55dc187924f060e15e43e383031c0230246f28e0500b60a7a01bcd27016e00dc11882371a263b6a01bc0c3082200dc06d85ec81873b040a98e58816f3154604814d184d023649a89410a6624da045c6050cca000c2d586550116401c2c192830c0a199400185ab0caa022c803858327ce18142d98e8b0119028e2a7808fa4764bd41e18108811b181433280030b664cc42d586550d3a022c25990072636023431884ab0b3a19743028d13299a07fc00b886b2a0215e4944408d8caa196c13a83951d1641548fc94cd028a0a6a045c00300f218142d58ff305164cc441e85b30092009c31b927b012a44ec09882770f2d000e02480790c0a000c045808d0f0e023c99885ab012a166c279408f8006009c045927b011a05cc2c4855b0fbe162c28185470d7601e4302863700920efc7f49443011e181459282f70c2a07cc169825128a60b2c1b28a15065a2342047d42b08ae17fc8f08b16811b1814045862f0c6e02dc013927b000616242ad87df0262162c281860b0a8e01e4a15804901462bcc4bb808f077e023458140b78c0a54fc9f882e08147380c6fe84231811023e30285b305c244ec3cb408d8bfe1f7c0988605011a023c173876d0f521fcc23a85f312a6163c16591e5065a3762047c5ff0c8e4a3a046c4830f761fac30a408b8c0a1994a988003014605cc08f80790006028c3c384b30116181405b855b0f46413c013956f224a161c02480c3011a2fdc0ab846c811b022c05180b700f2009c302956f224a12cc2ad87a3209e030c2c3800302e6073c462808f0f320232047c0790006028c3c38027016e5514259808b0c0a156c3d1904f2ade449400f84ab0092199499885ab012619541f0877711962fa40478ccc818701e40018787004e156c2c380490c0a030c206843b083a104423681531c9d030e0018173009201e430286650002030c46281cf1059) (q (ReplayFast.packedGroup 6 0x152ca79418d831a143c2a9854b1311069e40a84d2831b06340c7c00310b1063601b85030022062c8ec9345022a0f24108844903e63e1c311937701b5062e001868e83130a9c3e441879b9605340ac8e35190646848b4407380e6385a0c0c899084610544378c04829f386c628814f1b4505fe0918be682e718140ea416f82f601a20abc123034d04864e689c51392481c4e5860d0a6504661ca879e822f000c27e86570fa904461c09202806b11b401a410da672201206ac10b01a9041e0358228808b011425740e18aee0382080c3fd05e503f63438c8e80cb019414140fb86a606e207cc2fd12c1039e05d82c881af000c10040c983e608f2033c00300cd01d6001811c80cf035c03a8067186e1e3c7fe80c881b7015c84140c980ea28c40648ad90246524417540d78192153c56c40c98b7e032455780d714e20d6c33b807501b623ec0738af9186e156c28d8c6e81cf036c47d8075186e16fc0648aaf01ae29c41ad867700ce48247d78503056a1b1a06dc0c901ae036c0058af881b7157c2df80c9155e035c538835b0212146c16a81d081af035c21b8af881af0b6c02b85bf2106203c03a8a3100ce30dc0d6889712e23b8c57640c980ea0324538863b0a622be2064caf700ea28c42df811d05da032457c80d70a3625c41ab9103012e2bd44ef82010c1a08340fb8d352b4234b2064c2d50b7e19dc03a8c3700ce00443a490250a96175c47d40758c0e036c557807515f2198c064877715b1032606d8aaf019229c403a8af901be25c40938607238a151c16a806702de404a06fc6070696541203ac0db155e0b2c1a586070b7e004484180df00ea2b645b4865301ce158401d927b06d20dac43e40e790163e642df9027091a0d54a148aec81bf16fc0089083101a2bdc801897081b7032406d844b15f1036e0b7834b0a0a151c2df80c914e20d6c33b860700ce494481940c98192036c55740c9a03e032206dc2db069616fc06d8af50ce60324282816f0a8e2bdc306859101be0d5419f82430b45037e2df80672065036e064816f069614142a391030cc6181c03386af0f1654c43d08971056a1222064caf915ee05bc06483550b7e19ac02b8693101e2034801889712e2220c57640d78a3615ac21a855d06a2198c94180e902f605d486440c980ae16fc1a5860700ce084c2b084f915b203243288aed0a9205bc3a440c98696181c27c8ad90b7e19ac349880d00ce25c40b7884281871c2c6258c8302b605545fd90a7183102ce2ff923881533b9442a8c64812351ac0d0408b9c12105c6f8407983e61122034c4f52689018e2048da480ab057c5ec404991b2146c0ec40379122360c2b888010092015401b867f249e10a4313862b09661c0c0e18358806f200401b80630ae212b429087610b4a0ef202ac5710dae167c03280c90cae4f1419385550a7a56b4385818f0016024a024c5710aaa123c24a8246806f00dc2aa85710a7e200402a80c9092a01241ac4055900215c42aa86570a7a07b49af40498ae21b540488048806f3ac440080c9092a02442b886d50aaa14fc01b80498386113201bc801019212541ac40359d923afc2028c5c80671dbc0b4851c805307945f14027a6fe193c35040218792156c3eb851900a200d2002d0bd0735000e33286050006340c2aa80210b4212b483c88010092514c2cc933110ba10bc0138657000a176a013c0030aaa0084a6384ad0cca20040249331078a54cc43d94530262168487680550b3216242b78317062a55d412488d30d5246841958d7080430c5400185550c0a00a429e8571000618142aa866500420074ab7953527ce40e2010c0030aaa19949f38003062a155430280290a7a00cc01b8581096602a4aba85730ade00842518fd1049246840b49533004e4c1404580690dda562c2544069821213ac0348115095101a648186050052199403483bf0b6616ac0f98655200e27944bb8a37012e040415a830880d301e433a8068815343bc19a408d826212a2010c60505ea008431840698a7a15849418079120601a415a86310c16200a045c0372a66000c2aa860500520c5429e858104920764273407980f228e2034c069147228a496c8a1a80d301a403c92d90e5a255a03cc72d12f101a63968962806f000c2aa860500520c5429e856f1fa200cc2b995752a66009c2c6909f0c6e42b43548c6b28a64cc402a808d07a2138419482088067181400180330aaa25ea019c0030aaa19949f38605000600a4019945310ca473a019c605000600a4a9980270aaa01242518db10a7a09242b0858102d200cc32a86830b5a01dc2d58119077e00dc08a91d9206d00de01b80790e5a26ac4bb89af00d2264203cca5f14c628dc52580698bca170201bc7ab127d00ce30280030aaa00a4aba80491b6214f42b987f7020e1604019803708e20b1416d832d22e1012600185550c0a16242b790ac806f00cc30280030aaa00a4aba84ab096636c403482490ae61fdc0838377030250ca019c0030aaa181480387d50fda16040344029897e0ec2013d533000615543328605250600e400185550c0a00a42d5835f2372166c32d93310066009c3528011252614f43a2856f215a12b4259858121de10642d840298066004401c868d0c0a04c4014811101520cb46f0810d196500a601c805500661a3400185550c0a40e40ff8e8b07a2) (ReplayFast.packedGroup 6 0xa400d804908aa156c000804f000a1434271806680030c1448983e312721dbc397813d023e000404b89b8800300040cd804500a90126025802901ea476200dc04b0052006c02480688037406c025804f000a156c014850d00ce441425e8065024100160258029009e406c00281150202006c25a84db01aa27144e592a900ca273200dc029000a012c04f84bd1032006c2ad88790e85027e025801b0052156c06384fc800b006c1a7809f0052001404f804b023e12a46d5905300020644263401b813e012c014804f2036006c05280c3023e02dc88184bd1392019c08493628187406c02780290096027c00d80a5027a047c6bb40a5a8ee051c63d926f09d1006e04f804b0052013c80d81152112006c0f680a5020e030c03391030219030e00d908903da02948828a07211204f400d9105044238d40f68115018616f42dd8e5d122a39aa083d01b009e012c04f90890052006c0f689c7014b045488184bd00ce0fdc052810713621e4c4e44107827a063cadf8d06820300a402580f58e2208649a2409f8052012c2ad809f126e0e5c02484bf09a9027e025855b013e0454014901b125a013c25d80d5a58a22fa04fc4ef0097406c7de804f005203d404f815702620b749a487b50ee6012c496813d05aa40441a48d7706aa0352025c04f203600a407a809f05ba4d243df877102ae04c492582eb069207cc002804b0002025c3a189b0800b406c0a3800518f5027e0ab8131126618746bb8147029231ec00c809e81eb013c28480df800627b2014c04f0052143465c806680a3406c1a8855d01fe5594025d053095100a6014904522063ef480d815d01ea04540258051030e3a7a025c0f5022a4b5402589eb2036270c16a804f0c3a037c1aa836d189227ca06fc3511f7a406c06a8e6880a303d408a901b0096270c16a910313de013c30e8051250a27cc35180df09764b544f540f5a0363ef4014910302ba012c4e182d513de013c30e80510cc64a144f986a3018603d406f84bb02e627aa07ace352112372a06fc5bd0b6e192a061ce692112382a025c04f0a9e4d2480d802900960b543dc864310ce124c4d840518cf219f44e4404b8a9e2e5a014c0df00961c2409580288097037c07a901b0162030c0258313079e394a025c01d203602c488190070caa19fc0d5810100a256bc02581ae820312a4829805f1a0e22b472984690fb2398a06fc0f5203602c4881810701be54241e784a9200e040402f40dfa036013c88180df0abe1c240148115021a531c033410d831e281a083c0f50186406c0588e53020e4d1c9534107a20604cc18984a9200e3efc080c67f035503d680d80b12206030c1a8915f005a0064017887f21f2394c18990070cfe111c0d58fbe8163051c44e80b081bf030c80d80df01e903568d080d5068103d6100816d1c56051c058c0190161030e1a8915f0186080407a80bb017e235c2ae856b058603942e440f581864cfc1008139222212a438491fe8187013c80d855d299203d406190b306a2457c44340f58aba532421a856b009e04f409c8351203603d407780f3073607d40d289b105860392061c13d027205b49768e951fa6053405bc2011aee370409e816c809f013c00189f680e71a9c18d404fa206406c0808003009e01cc99f8147103212a2039c16f0401013e0018b310006406c544804f00e63f4c7f0882280e708347de901b0202013c00d8221016e01cc0618c8302aa3062061cf03020d013e0018b3120363ef4080804f000602dc061811f1315030e09680c1021a2a241068d991b9605546b640b7a0e646840a38019005e1c8a027c101016e1d7c0278e131f4a02f405f87c0816f414c0618101203605f405b8446800b051c00280191f4902de01780b682fb07b41fd415f97f237040af8d9682bb3e2c0f5870b1509054608f812312b104b66cb8dc102aa35aa084c3f720764a92061c109025a1794080901b00e2030c0be820d02ba553403e8739044e1bf405e82230e3a056c0a88e1682bb045480d81b3044200b40a3815c8367320c0ad8c4a82fb047c4ad40c38212030caa687390dfa1002061c10900e204b40808fbd203605f40988c0d0a2629ec10680c317f63e2c0f58a8482fb406c0be8003151105f62ad812d02fa0b5408485e500e2083411f8003018104b6080901b151606cc2ad81b90212040480d8a8b036618fc1ef8101166201c43768053025a031c4c69067148e3a2c0fb809717bd06e6aa6927f09d906ce4c6924d0ede1ef408f8109161a144c0514101a20604040018b30835f4eb422383d72a1213342d641018aba04020d5c0bd017e12c4167951e8203531c2da81ab035e06ac00e807b0b6a00c401581092076309444f8100835f007403d901b0062088408483510cc606bc8108537286e04a20d7c01d00f6157c37681ad80060f3a0d5c5b502120fdc2ae8351204202b48f486ed079e4e74014418f827a0f8428682871cba42246fb418da67e47fa0bec34f0a0905be82980470c21032606b8024818307dc5224039800603240b78039002203042e740c9831e000c0b786a50072140c00885ff01921124846866f02fa213447c885a82df28ec28b887b035500e601c80030e0100e601c850302de06320d5c50f021100e62a581ab002200e42878b2880730854349880d0ed2151c281803903e6063c9a891d68357)))) (q (q (ReplayFast.packedGroup 6 0x4c49438b0b0976035c3d28201018636dc1908a7e81af000433182cb0c0e0d3c3d0405192fe00dc2cb810700c22c749bf811d13da0144281928700e2073c0b387150e521da4424924d05d605a453f869b0f4901460838061163a4dfc08e80371626440c58c8b0b08420f840288b1b08ae14347ba409d80062c2a030c0610212017c40680d707022d44083957d000615741a980fb16d20aac13680d3009a02741f240d781ae000c01b93e10a9e527c3f340d7800600dc0b5847b0fce1a9c58940138b2a164c7da801280c3112406b810901ba181c0848381020e55f45a88037103e034c59e8617089248841bd8060820f044c33f86870212000c54e864d16d219fc3438109006e1a140498003020e50ac3ae810d266e1d9c8f889a2822719fc34381090d0a024c0018107006e50ac3ae824f025e19fc3438109006e530408684fb151d0436001867f163a1a1c084c0f50015041e2c88b5680ef34fc03b8bd11a85041628881048207422c02f40f5800603d2012d33f004904062ae924306ea261401d40f58a620d3c12582ab1d9a125485984b31125039e35285ff271d0396a62832281b7180c89a40b380ae02ca06ac547223e23d2066c0031575030e16a924b117e1d9c2b087730dfe1b5205bc201089102d68598e66816708f431c864320e1008e01180b48027008c00940af80461b6a055c5750249029e0e181c5249d02965a88322813f1de4180867f2502185c2ee4007800e2302046c51328fd022628d800080eb020c03a8003023a4f4c5a2407580ea1a34001811d095a02241a892430aba49ec17495850aea4d0c1d44089889207cc0018011001e3e1c5494075811201d4001800b0d0e015c1bd80dd07021de49e593e106f2527c5a0866d211a134423d408980161a341968112810f1f5432783f2810b17fc11e408380062d1a040c123272101de69f836104b23b92034d4850261003e5a8934306e249e464a8687069223bc16d9425001e039c67f4055806e2d6a027c38119fd012e1a5855902f605e461e9484808b1a8c39d403d8c020faa011c0230006245a011c03d0022008c3f8880f0095008e01e8023070e002c022804f07b21a2435280850112021c02a891d01b617fc40685f90f96163c3228f9f12120b6c2e5838b11d1015601e8023070e002c34480110112020c04386650b32514c10d82db00aa18f479783a11ac10156302859900ee4cc4a298665007a008c1c3800b0d1200440408089010e0b6c1d984c51a32078c797404f8112021c2c885ff0bf10116001804507b2015440687ef007a008c1c3800b0112021c48b859106f60a842fd4045807a008c1c394d70015008e01e80230006004402293a3114d011601e802301b6015c0018045009e2472032c2fd28d5017e02b804a809f184c01c910b07b1008e022880d0006017c3aa8083010e008c055888d27c2013c13340238e5200f404080850112020c04388e9036e215c2a7855902f6029c9418b7d0ca2194c5d28ba3093250a413c802304e21e0202fc80d0f961fbc04280871212245c7cf86450165015601e8011009700e434b403d807a012c022c003117900f601e80450006223201ec003007a013e0fb8876807b02340428083039e047c01e4045808a013c2a3866327cd013e0228663014e0b44042808900be1cac3938ffd2016027c02280690cfe0194331804f10a6239c093924b069622941be856d28020dec9e682db01fa177c369805522de077a02fc065009e021404180a500be214c0db88e6814b013c0258085010621040db88b880bf013c042808300be212c0918d2f0a12213a04fd18b0a5a12ec472406980d2013c431804b118e019448880850112020c48384bb039e0f9a034c08d00ca0214044808700d21fd43e880a50006027c2a685ff0ea1027e032890880d30114032809f014a000c03440a5810a0224486852f120101a60428089010e4d9448483d923161a04034409f80ca011402780850112020c04387d30e62000c48b936512120f642a6868103321f54943408d809e000c42b40698faa23a2032c0450cc614e202fc1cf032d013e027804480ab1a0c1344051806e50c2027c04f0aba531a027c04f069a541405380510006153c47440518006152c5dd8908809f0d34a82851b0aba029c027854b015e239a025c0450002146c025800311d1013e2a780a680970004281804b009e1efc3b893a900a20d442a780a72a09014680f883e809f000428181230a3e028a025c55100961cac7fe87b9024e4732025c085010606da022c003123100b65c786bc800300b4000855b0096045a016c0010ab6198c1a88435005a03a4a78402d8002156c7de8663023222bc1a886631f7a00042ad856b02320e6ca6480e4800300b42ae901b1f7a013c0228351009602b421a80010cc601449d6947d02320f34074810323fe04cc0ee8204805b012c0008fbd203604c402a90732342051c0a48227008a00b400c802f1fd2033405d80cf0d7608748278fd10736000c44e9095089e1bb4728827702bd015602580550dfa023202ac58d026212a42aa86bb009601f442a858b07360db4879404ba50a41e402585552986383c2bf90f300be3efc00e91310881012e83c8e0f298615fc2e940498456569a022d56d0b0d00a649e870c803704c4002d0531065000680d804f009600142868067097a) (ReplayFast.packedGroup 6 0x1aec1408557018e029405e80e30aea162a05ec55701221adc35d8281015e440c0008fbb018e02f407092270cfe068419140e181c2162a071c0d310765272063c67f01de15fc36a93c5092a0e0c191408b811607c40758c0a8117022c60840c38a3e019c00e91270129024604880af8a3e019c15d851b0aae19fc00180d72afa181c1e7874d084202542c080ef0daa027e1c194cc8123155c2c385750aee163407780d3000219fc088408d8d6e25a2042c003157d020e441801a800b00141974079800a55e203ac0051a0501be00294f080db00145b4405d800a377a02dc0052a61015e00291ac808f001498d403d800a4592016c0052295009e002827a8047002c298800502ca03d463f8011089207cc7c38a9b0c460212010c0030901006e001802100362b12010c0230002146c04f802700460084000850300ce153c1e1812325ea011c3df871b005a00f402e89fe807b009c03383c300460084091854f0002140c97a87bf008e1c6c016855d007a01c40b18057027a031c5494057804215740638b28805b00f40138067136e00b43144047807a009c0338123011a4abc16a84fe8087179c033403d8046407c00d8042804f008c28f8fbd0046147c00080e48037009c023802100ae157c01e802305aa0d6c28d81d10035015e013803d0006011c589812300a22ca201ec027008e000c01e8083004e0e1c5598022807b008c041867f00ea2c4c091851316524eec061402d944204f4521402780060014010802716d22932013c023000627fc12986830042009c355834d05b60a6401487d508f500a60fb82b909923eba013c0050046094c01080292a61008e01380fd001603f40118057004e000c5628039087227fa011c02d000a008a016c0031499009e0018005004215749f3853101f9008e5b480218046019c013802d089207cc01080e3132a34ec02f402d805a016c013c02300ce03f401e80268047008c07e802d023e085428b80792765018e00293e680b7000c65b8b12804700b4011803d010d008e098811f00460ff4001806300e2016c2898b1280c7000c4ff405b981a0aec03d807d0ffa116400c80bb1a41008e01e8023005a073c021c0031589008e28d81e90a06008c58481a701021c540b3807113e9008e28d85030086016c038806d00de07a401e89d5126e17144f59349172e020493e84b70f6a1efc32382d705b21c543c287c30e620584424813b02e21c7c3928721015e1f741ee83c1075645fc242856900460d741c640438a3604c40f48bf707fa1bf426e8daf00c636a201ec043012203ec01e805f101a1da422481f305ca0b4c1a488ef03c63a2c12840fba03e024201ec03d0087010c048403d9336024452880fb012623bc0078b4d0486020c501803d03ee04d43f840fd80062d1207dc20f0123000c04880e3952600442284091800602445a240dd8c1a024a054c87b00cd024600d8091008e000c05440918002146c01280670a0625f453e83a5027a49343b7809113d502a664588ba813f000c58940918e3218a2023c003152500b60018994804b147c000401b80062ca2002c10d005a199435a86b1000a011c100918303c6249a002c01b022a001406e86630cce1f7c016866320a65594196401b805a1acc35a866700361ac401286b501f60a2400286650cc60242002c66700c2182c04f85610152038c9ae80051041038e06e866300ae0ca2054c0a9005a1acc35a86672aa2038c22440a9815200140808b950cca199c38040a9805a10fc05440058cce00b435986b5000903ee829802c813f00b4359858922ea161a016c0fd020e03ec3328667079e019c04f802c821b00943588630820f12b405441018cce04c206ec0a901ba02a4331866708f22ee207ec0a90cc6199c23c40fb8152198c33380dd08f22dca06ec6630cce12b43a040a9804a0fba034c5371fa1009603480250cca198c42a8b75002209b4100824f16d501a633380250cca0f3c034409f884a106c5e64069804a019c33186670e821484016cbc9083a2f52012c0250d6a194c770402580d200940088bbc804b0094034809f0cc6193432986b5065a0ca41c98057175600b418f90cd020209a2016c6b30d6a1ac40a2831d0032098c7f1815916e9009633380690cc61acc67580250652015c5d5802d0392313a016c0dd1741009633386b30cca1ad41cc81c3005a0094a42406981fa198c35986650d6a199c13682010152093c0348b6b21d6006c41987df171101a65d3866306521acc35a866702b203ec5c481c1028201a207ec6630cca03f4136824e82031acc1f8825504c903f613686b30cca08045b782c7094e1aa412a8be0813f0b3c04f40f1a49605b204fc0f10176198c1968ba917b6056404f831d125503ee332866702b2054c5c1818d1735027e04f8b9c81bb1acc35a86b102a605345ba8fe104c502a633286630402043a016c6b30cca1ad433386b1026200b204fc8ff16d902461278b88805b4a1c016405185aa0b9c3b4835b0eea4042014c67f0d724f7c16d837b01210026030810711d62c7433189ed26fe04740288b69147a1e941008029019a0ae403880a900c22c7447589ed00a2198c5b482010052041c9bf803706460e0404f800901f900a6331855d020e55f49bf8037027e0d440808029015a1aa40944051820e018458e80371626014406680010a06)) (q (ReplayFast.packedGroup 6 0x24600b824080f30834383407180f201c40488cac80f30254659407580ea329c03c8f4480eb019c03a8ca881173cfc0458f40813f0114aaa409b9d22319c0a98e288133490c3a3408f8a9e017c047407f9bc202646ea903b1bae01c40488c011bb603cc03f409980d2018c6ed8c251bad003e00780890077000c943400f822a490c04c800f0076026c25984ab110d026e1a881152aca0264007839f0076490c04f809b0df6403204fc351022a559401f855d0346026405080bf038a01141dd400f858e15741a881a30dca10d41678003007e559482991770142030c00740998aba0d442c4802d0aba162425584b32486221c01d40898112008a04bce3f029a3ab2010c4ad00420224043409580f23d72049c52103b61a72033c3ff00cd024620480668117101403340798816019a03ac41700cd01ce211806680e31044033406f8bca019a034c41500cd018e201806680c31074033405f8a26019a02ec50d00cd015e1f0806680ab148c2bd401b82f6006a027c6b9009d00260048b1e807b0d3401e404f8d6e03a201ac03500cd012e5fc82311b6501160038022807b0b8c2a240398c0e0d3c01f8e710596092c76693dd095612cc156819301a500ce019801a806f012c00d400b80160352019c55500c5008e001800f8016003a008d5b504421c2c6bc400b8006004400580b6802300cc0058023002200e459b866f0d2220344d2900316b1008e303800b006e26840089083007a2c6c2a8834b00460b6c03a8584807b002c01b80a90c0e268400881050a8100de0318547013207cc01185ff016500c6436801a8017002c022801a80170044018908310163e642ae806302f614c4005803d110500c62ae8063006600440188a59008a006c01c8b370cde1a4440b878b006e220c7bc835528722b42022c03300b617f463f854b0206008a01ec35523a20e4201bc531001500ce07a806100661c24084868d065a06d2019c00302121a1c1c08b512afa11241008da10c0e034c40f88248063000c01989390062017c4069003141100ce0188003069a2824352805f101e17fc3c788970a9e006c4f68c3d05b63b8a018c0310196002a018c0c90015009e394897f163e066c3518260803f0f0c033400f801e007c5ab801b001e2cd436c90e6801f00c401389a3023e003c56781cf006e230c00d86a70a9a0112018c0271346047c54e8037118601cc00d4027918600c41a6800f004e013c1954027804e53ac59a86cd0aba0d342e68a9d01fe53b2018c02700361a9c0c2805d0d9a2c7423d803d291e15849e68a9c801f22dc52b83870d7e0db4007877900622a7404992cd134623849a080971416093c1008496803f01542aa8063097e009c52b89a3012e154c490824f003e10cc17580330a85015658e805716b61a8c01389a303de2cd2022d06327ca0d540ca819b02d2097c9598a56803f007c013c055008a009c5674045870e012c567835114ae011454e82d514160ca49fe83990ece0d543b990111669017638489a280af155403188a8808b2b3c7bc8acf003600c45ab86bf171a0d9c47782db0db23a4c0b48243016a14ac77680dc807f157403c403d807e2c72018cacf06a2246c5ad806f01720db455392cc80574b5400d4027941615540318a571152093c15c827d008a2a7412689a2803f047c4d1401780e2019a003d2850a3e019c0138057003e025400b801f00ae4a1401e85750aee009c28f851b000e44b48939137006200741db93ad24ca19fc0ff93f90056174402e900e8057019c20f8129062606040a74017803e015c01e8027250a147c0338095002e00ac8934017831200f42bb857501a603b400f8057250a009c28f80670a36001c04a912d224e00c4017801d275a005c0cf806903fe4fe200fc03d0aea15dc942851f0d16007c0c48c6a803f4a1428f82bb00ae00f42ba802700ce146c00380372aa2022c00f807b24fe006400e801708c6067c5d8879681174a1428f84dc803f022c00f841507fe357c77d825b1e75007e052801f0812356412d8ef68117022c04884031e6a3bd412d8d5681233cf477e825b1ac9022e6ad8f3904b63be2034c131250e022a01ec03d0cfe1b540139265299a0e4c034403da78a19fc36a8027250a147c033803d00ae025442a80699072162202bd2850a3e146c0d6403d8cfe502c93282fb0079009e942867f0b024f1431592cd279a533200fcef304b6355200bc037014e34841f48182800f4a14003851f2aa2000c28d8007002e160c01380570a3e0f3c00f405786a6557a00fc51b250e146c09880070a3e005c2c0805700ce007c6088df1080a37ea00fc0170b0219fc36a93c5092a007c06b84b3013d015e9e28695085a44942e395b70a6d005e28f80170d2a0d8c8919193000e147c00b869506c601a200bc51b0a3e019c0018620800f015c166928500ae19fc003857d0daa55f435b86bb074e06241bf80d2800f005c06280cf0aea001c2c440178a3e019c28d8091002e00ac3458fd107a202542c0862b278902460c480d309ae5612046c09500cd015e33f809104fe023402b80ab278a43642ab80910cfe09fc02b80ab0daa0dfc07140ab806e15dc0554057a50a015c04880f680af02440468057006e147c03d8091011a49fc05d8bc50032060c33f86b9259a5004a6640a59e6e10247994091815e3eec00080910d6e) (q (ReplayFast.packedGroup 6 0x3e012802900ba003c05a804500062964004809b0286048c15c82eb0eda1d2c011806f012100a63398027005200fc00180af137200bc4e380352812405412e854f190100be05a807b005e1b14417854f010100be05a807b0246000c1aa80830a92253c017403f8006003c0148123007e00a40238355016a01ec02482eb0ede1ef40214049807e00a4023835503ee0b6c050823314a9011e013867303621b1441788310ed21f8c09182e705d6191c11a9380807f00a40138673007e0d5400180bb02464c6201fc003017600a401f80a302460bac3b787bd016a01ec021ce5f010500fe01480270d460b541068fd9000602749fe877101b500a60128027015a00c401482d506b601e2018c02501bd00a60148025288d00a601280ad004e1a8c0018a3d14fe0ae41a682db036200a42a58030807b008c00b403b804e1dfca654039804e08341ad93a50e0e20c432383ec806b02bc1ad89c6802b15440e78014805f4e3c3208643246d00ae0308dae804f183401380031411009e0078097002e182c306800f0b6a025c015806f0006009c6678057166500ae03e88550dfa027a013cc2507f220f431a860701710086176800e801b0194006401d81f2003200dc0b5001d004682986b70d7220ca007c00f001900060068045002200ec12981310002000c011820100360214013805f0d4624e42a881cf003a365c12e825b238d00762a881cf071e02043c2401b801a094c00182010002008c008803b02620ae400b801b1ca21e940e7805f0e2e425a00dcdb510aa2fe200cc089001900460088003015d004601d81f705d61dbc3de80ad00d649a400180a8801b012c01c80b7000600340a3933f0216006404a95b1217a4224113801b23420044022807f128a009c00e93fb023e24b41ad80aa803b02540018f43009e00841ea401b801a0254008800d044e01c2008c3f707f200bc067814a801b025400d80390092004400e8151060602dc015800d041a055a015c2bb1f1616a43bd807704fe2ec200ec0390092004409880b700ce006e01c804900b200462ae8039016e01a401c8049016e006c02d801d0126011c0088202803b00e405b801d007e010c01e834d0aba011493d802b034612740e28054803b0d3402d801b0072157402480b70b0218b400e8035009e01343039471100e47d455e404d808a0d3402d855d034606a40ba80a71e520abc02688d0809f022c652401da24a00749d68e20806b00e405b8035002e307c6588c9919520e2427b806a808f00e402480b7012601ca01ec039009202dc9d6803d007202dc21d401b8036011c01f401b803600e402280270b02036472186c100b6189c24340478036011401c8049016e02646b89471275a1d3c029803d80ea02541fb401b808a00e40248063008a0d3402d8039009200f401380470c0e390c0278d7102ee006c0ce833b23fe158c03b89b4817b007c05640018002193a05dc001105502e6000954680474dfc01140b78a3e008a05ac683004502ce34080228163000456640af8002275a056c001019902ae000892e815300044b340a780020e12052c0011595028e0008a68813b0004515409b80022b4204bd4c50045022600080e50045021e003897e810b001c499407b8a06401c011406b80020212034c34d0159018e2ae8589007b00041a680d129c215740e5824500c600f419c948480c70004068834d0921017602280268093146c011403f804600fc6568137009100fe011803f0a3e49fc03d807d1bb6006405d8145012d012e09b802280933ab4035815918b642246ed403f80463d6c34f803f1bb6422471f81551d5900fe0ad8eac80733ef4011402780062832012c001010e008a007c0010645001e00380030011001e00380010dc60332003c007000629fa003c0df0002008c003818b013a033400194c5039e017400b800f00124a1c2b1816700661c540138a3c801f000401194c50006001c0c5809d019a0b6c004928700ba005c0b386750e2a1c4c39480271f32212451e93890ed5000601180250072000c0248001003e0292000c02300920804044803f02620004007803b00d201845fc91751b7d003e1008089007e04c40078dc28093008c1008089007e04c40008063014e41244288049250e370a024c0230136012c044803f0262028c190803b009208e48478db4814f022401f8131007636e204dc089007e04c401d8bf880c7008c01f804b06420004281816d014a07e4728403f8046028c025832101120d44012803f0aba03fc056801700060f3c10080631846026c0b6813d0181018e0118025003e008c01f8003014a012c1008089004a0f3c1a8855d015a0c8407f800f0146005c0318bf9275a0f32051c0230096029c0918003064200042818089004a0f3c18980a30f7e1dc401c820101520d442ae80b1015a03c404d40a98046012c044813100060c8410080f11b71029e04480de814b02243d2404b80460254012804a80cf55348ba807d00f637546ed80bf003a019c1fa8dd68097012c044800f026201fa025c0230006022402583cf24c60d441cc839f22be215415282cf014a1574016927a814b44b414780428097009401140498092012a039d03b00e1018e6b9809b00c2018c634407180e232a403880731ea1028600d93fa802b048c0408014812b498c01140478c5a011a039c0731e9d) (ReplayFast.packedGroup 4 0x190006000400a801f0a9e4f840bf400180120004059800b000e003c00a8017003a080415c827d00260d3416d805b0036003435b801102520014016808c802b01b4005400180020054005806d0002048c5038a5303ee0bac3b787bd011d00460128010803b00943d2401b804a0f3a00bc025147900560128b188027009453f400f804a27b2004c0250011002e01280870d1e4a1c007801f00be2f9c301800b1299003e0128131250e021c007802502624a1c1e78007039e368a007c00700be073c0158014800f009400080a5016202b4059807b0246153c0734001800201b40108025000e02b400780030152028c09380b50262008c0378025017a0f3c6f84007804a000c00d8007000201b4943807b001700943038087069600cc00587c50bfe2682003c025030a001c007801b00f600f400a400f800216d4018805d000602bc00789c7016a01ec091806d127215440e7834b05b6007404087150f0a0584a5c838c801f000c43a80af004e094c9d29015105e1da48f8924b1272010408d8037002612e401d4001804a003c00b8003000226e200bc025001e000c0228087005229644a6809d005e01bc01c8a23016a01ec00b8014805f049c001809d008a29645228051012e288a014c0250002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34749 : (runProg 6 (evenMask 217) (s34749,get4 s34749 0) p34749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h50 h64 h76 h80 h84 h90 h93 h102 h107 h112 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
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
  have u29 := (R u93 Z1447 93)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34749 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5167 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1820,(R Z6738 u28 28),Z1820,Z1820⟩,⟨(R u62 Z2781 62),Z7160,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z194,(R Z4184 u84 84),Z194,Z194⟩,⟨Z1124,Z5468,Z1124,Z1124⟩,⟨(R u7 Z1987 7),Z6813,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),Z7332,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4607 u107 107) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,Z5701,Z1372,Z1372⟩,⟨Z2214,(R Z6899 u116 116),Z2214,Z2214⟩,⟨Z3385,(R Z7578 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u93 Z644 93),Z5016,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1597,(R Z6062 u28 28),Z1597,Z1597⟩,⟨(R u112 Z2485 112),Z7055,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3611,(R Z7830 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),Z5214,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z6755,Z1836,Z1836⟩,⟨Z2868,(R Z7199 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z296 u102 102),Z4332,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1158 71),(R Z5499 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z6836,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z7421 u80 80) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4696 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1427,Z5781,Z1427,Z1427⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6936 u28 28) u80 80),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3446,(R Z7621 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5043 u50 50) u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1659,(R Z6226 u116 116),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z7073 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4071,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z996 u28 28),Z5275,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1865 u116 116),Z6774,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2943 57),(R Z7253 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4462,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1207 u56 56),(R (R Z5621 u107 107) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2117 121),Z6859,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,(R Z7468 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z531,(R Z4920 u84 84),Z531,Z531⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5823 u50 50),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2345 u125 125),Z6976,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3501,(R Z7734 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),(R Z5090 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1714,(R Z6594 u116 116),Z1714,Z1714⟩,⟨Z2634,Z7091,Z2634,Z2634⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4116,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1095,(R Z5309 u117 117),Z1095,Z1095⟩,⟨(R (R Z1922 u102 102) u117 117),Z6794,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7276 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4510,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5671,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2177,(R Z6883 u116 116),Z2177,Z2177⟩,⟨Z3328,(R Z7502 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4962 u117 117),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1574 u29 29),Z5868,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2401,(R Z7025 u116 116),Z2401,Z2401⟩,⟨Z3547,(R (R Z7766 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R Z5133 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z6718,Z1773,Z1773⟩,⟨Z2674,(R (R Z7135 u28 28) u116 116),Z2674,Z2674⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5179 u50 50) u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1824,Z6742,Z1824,Z1824⟩,⟨(R u126 Z2816 126),(R Z7165 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4218 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,(R (R Z5475 u50 50) u107 107),Z1128,Z1128⟩,⟨(R u7 Z1995 7),Z6817,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),(R (R Z7360 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4627 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,(R Z5753 u107 107),Z1376,Z1376⟩,⟨(R u12 Z2246 12),Z6918,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3424,(R Z7588 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z654,(R Z5021 u107 107),Z654,Z654⟩,⟨Z1614,Z6114,Z1614,Z1614⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z7061,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨Z3617,(R Z7844 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,Z5235,Z973,Z973⟩,⟨Z1843,Z6759,Z1843,Z1843⟩,⟨(R u120 Z2908 120),Z7207,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4351,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5505 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2062 120),(R Z6841 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 Z3181 62),(R (R Z7446 u28 28) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z473,(R Z4716 u117 117),Z473,Z473⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5790 u50 50) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2318,(R Z6942 u80 80),Z2318,Z2318⟩,⟨Z3452,Z7637,Z3452,Z3452⟩⟩,⟨⟨(R Z704 u80 80),Z5050,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u1 Z1675 1),(R (R Z6310 u28 28) u80 80),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2605,(R Z7077 u80 80),Z2605,Z2605⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R (R Z5281 u107 107) u117 117),Z1046,Z1046⟩,⟨(R Z1869 u116 116),(R Z6779 u80 80),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2947 57),Z7258,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4474,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,Z5630,Z1222,Z1222⟩,⟨(R Z2131 u107 107),Z6864,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3254,(R (R Z7472 u80 80) u116 116),Z3254,Z3254⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4928 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5830,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u62 Z2354 62),(R Z6993 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3508,(R Z7743 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u71 Z749 71),(R Z5097 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,Z6614,Z1752,Z1752⟩,⟨Z2652,Z7101,Z2652,Z2652⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4140 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5437 u50 50),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u38 Z1931 38),Z6799,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3018,(R Z7288 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),(R Z4567 u50 50),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5678 u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2186,Z6887,Z2186,Z2186⟩,⟨Z3341,Z7516,Z3341,Z3341⟩⟩,⟨⟨Z599,Z4986,Z599,Z599⟩,⟨(R u93 Z1581 93),Z5962,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2425 u48 48),(R Z7038 u80 80),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3564,Z7798,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5148 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z6724,Z1789,Z1789⟩,⟨(R (R Z2689 u50 50) u56 56),Z7145,(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R Z5185 u84 84),Z940,Z940⟩,⟨Z1828,(R Z6746 u116 116),Z1828,Z1828⟩,⟨(R Z2848 u56 56),Z7184,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4235,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5480 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z6823,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7403 u80 80),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4647,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R Z5759 u107 107),Z1384,Z1384⟩,⟨Z2256,Z6923,Z2256,Z2256⟩,⟨Z3430,(R Z7592 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z667,(R Z5027 u107 107),Z667,Z667⟩,⟨Z1634,Z6134,Z1634,Z1634⟩,⟨(R u57 Z2518 57),Z7065,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,(R Z5252 u50 50),Z980,Z980⟩,⟨Z1848,Z6763,Z1848,Z1848⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7217 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4364,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z5593,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2075 120),(R Z6845 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3204 126),(R (R Z7450 u28 28) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4909 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1476 93),(R (R Z5802 u50 50) u107 107),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2325,(R Z6949 u28 28),Z2325,Z2325⟩,⟨Z3458,(R (R Z7695 u28 28) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z713 7),(R Z5058 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z6370,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z7081 u80 80),Z2611,Z2611⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4088 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u117 117),Z5290,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u38 Z1874 38),(R Z6785 u80 80),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u121 Z2952 121),Z7267,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4484,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5642 u50 50),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2157 u58 58),Z6868,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7484 u80 80) u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4933 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u126 Z1542 126),(R (R Z5853 u50 50) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2367 62),Z7003,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3524,(R (R Z7752 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z775 12),(R Z5117 u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1760 u102 102),Z6634,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2658,(R Z7116 u116 116),Z2658,Z2658⟩,Z3739⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4154 u84 84) u107 107),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1108,(R Z5448 u50 50),Z1108,Z1108⟩,⟨(R u38 Z1946 38),(R Z6804 u116 116),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u57 Z3022 57),(R Z7295 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4576 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R Z5683 u117 117),Z1358,Z1358⟩,⟨Z2196,(R Z6891 u28 28),Z2196,Z2196⟩,⟨Z3357,(R (R Z7529 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z625 u29 29),(R Z4996 u50 50),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1586,Z6010,Z1586,Z1586⟩,⟨(R u112 Z2430 112),(R Z7043 u28 28),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3570,(R Z7810 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5153 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,(R Z6729 u116 116),Z1797,Z1797⟩,⟨Z2735,(R Z7150 u116 116),Z2735,Z2735⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,Z5209,Z958,Z958⟩,⟨Z1832,Z6751,Z1832,Z1832⟩,⟨(R u120 Z2857 120),(R (R Z7192 u28 28) u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z268,Z4321,Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5494 u50 50),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z6829 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3107,(R Z7412 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u26 Z446 26),(R Z4687 u50 50),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1390,(R Z5774 u50 50),Z1390,Z1390⟩,⟨(R u112 Z2279 112),Z6931,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3437,(R Z7596 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z677 u30 30),(R Z5032 u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6162 u116 116),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2535 121),(R Z7069 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z5257,Z989,Z989⟩,⟨Z1855,Z6767,Z1855,Z1855⟩,⟨(R u57 Z2938 57),(R Z7248 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4431,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,Z5609,Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z6850,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),(R Z7462 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z493,(R (R Z4915 u50 50) u84 84),Z493,Z493⟩,⟨(R u93 Z1485 93),(R (R Z5807 u107 107) u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2334,(R Z6961 u28 28),Z2334,Z2334⟩,⟨Z3475,Z7713,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5067 u50 50) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R Z6554 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,Z7087,Z2619,Z2619⟩,Z3710⟩⟩,⟨⟨⟨Z88,(R Z4100 u50 50),Z88,Z88⟩,⟨Z1082,(R Z5302 u50 50),Z1082,Z1082⟩,⟨Z1897,(R Z6789 u80 80),Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z7272,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4495,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5666 u50 50),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2164,(R Z6876 u116 116),Z2164,Z2164⟩,⟨Z3319,Z7494,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z557 12),Z4956,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1559,(R (R Z5859 u50 50) u117 117),Z1559,Z1559⟩,⟨(R u126 Z2384 126),(R Z7014 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3531,(R Z7758 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5123 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u102 102),Z6714,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2662 u116 116),(R Z7131 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3754⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4168 u50 50) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1118,Z5453,Z1118,Z1118⟩,⟨Z1977,Z6809,Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z7303 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R (R Z4600 u50 50) u107 107),Z387,Z387⟩,⟨(R Z1365 u28 28),(R Z5696 u50 50),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2209,Z6895,Z2209,Z2209⟩,⟨Z3376,Z7547,Z3376,Z3376⟩⟩,⟨⟨Z632,Z5001,Z632,Z632⟩,⟨(R u93 Z1591 93),Z6030,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2443,Z7050,Z2443,Z2443⟩,⟨Z3579,Z7822,Z3579,Z3579⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z5160 u84 84) u107 107),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1816 u107 107),Z6734,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2744,Z7155,Z2744,Z2744⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3835,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z5170 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1821,Z6739,Z1821,Z1821⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7161 u116 116),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4186 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R Z5469 u117 117),Z1125,Z1125⟩,⟨(R u7 Z1990 7),Z6814,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z7335,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4614 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,(R Z5703 u117 117),Z1373,Z1373⟩,⟨Z2242,Z6900,Z2242,Z2242⟩,⟨Z3386,Z7581,Z3386,Z3386⟩⟩,⟨⟨Z647,(R Z5017 u117 117),Z647,Z647⟩,⟨Z1598,Z6102,Z1598,Z1598⟩,⟨(R u112 Z2491 112),Z7056,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3613,(R Z7832 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R Z5216 u50 50),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1837,Z6756,Z1837,Z1837⟩,⟨Z2869,(R (R Z7200 u80 80) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R Z297 u102 102),(R Z4334 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1161 71),Z5501,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,(R Z6837 u116 116),Z2030,Z2030⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7440 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4703,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5782,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2295,(R Z6937 u80 80),Z2295,Z2295⟩,⟨Z3447,Z7622,Z3447,Z3447⟩⟩,⟨⟨(R Z701 u80 80),(R Z5045 u50 50),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1663 1),Z6246,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),(R Z7074 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4073,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5277 u107 107),Z1023,Z1023⟩,⟨Z1866,Z6775,Z1866,Z1866⟩,⟨(R u57 Z2944 57),(R Z7254 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4464,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5623 u107 107),Z1210,Z1210⟩,⟨(R u121 Z2119 121),Z6860,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3232 u64 64),(R Z7469 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4922,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5824 u50 50) u117 117),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2346 u125 125),(R Z6982 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3503,(R (R Z7739 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),(R Z5092 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1723 38),Z6602,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2635,(R Z7093 u116 116),Z2635,Z2635⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4119,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1098 u30 30),Z5312,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1923 u117 117),Z6795,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7279,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4554 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5674 u50 50) u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2180,Z6884,Z2180,Z2180⟩,⟨Z3333,Z7506,Z3333,Z3333⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4979,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1578,Z5883,Z1578,Z1578⟩,⟨Z2413,Z7026,Z2413,Z2413⟩,⟨Z3550,(R (R Z7768 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5134 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,Z6719,Z1779,Z1779⟩,⟨Z2675,Z7138,Z2675,Z2675⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R Z5181 u50 50) u84 84),Z917,Z917⟩,⟨Z1825,Z6743,Z1825,Z1825⟩,⟨Z2825,(R Z7168 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4230 u50 50),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z5476 u107 107),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z6818,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3069 u107 107),Z7367,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z427 65),Z4631,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,(R (R Z5755 u50 50) u107 107),Z1377,Z1377⟩,⟨Z2250,Z6919,Z2250,Z2250⟩,⟨Z3425,(R Z7589 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z657,(R (R Z5023 u50 50) u107 107),Z657,Z657⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6115,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z7062,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z974,(R Z5241 u50 50),Z974,Z974⟩,⟨Z1844,Z6760,Z1844,Z1844⟩,⟨(R u120 Z2914 120),Z7211,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4352,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),Z5588,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z6842 u28 28),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u62 Z3182 62),(R (R Z7447 u28 28) u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z484,Z4732,Z484,Z484⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5791 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2319,(R (R Z6944 u80 80) u116 116),Z2319,Z2319⟩,⟨Z3454,(R (R Z7650 u28 28) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z705,(R Z5052 u117 117),Z705,Z705⟩,⟨Z1680,(R (R Z6342 u80 80) u116 116),Z1680,Z1680⟩,⟨(R Z2607 u116 116),(R Z7078 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4083,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1049 u29 29),(R Z5283 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1870 u116 116),(R Z6780 u80 80),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7262,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4478 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1223 120),(R Z5638 u50 50),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2136,Z6865,Z2136,Z2136⟩,⟨Z3255,(R Z7476 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R Z545 u107 107),Z4929,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5831,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6995 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3512,(R Z7744 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5098 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,Z6618,Z1754,Z1754⟩,⟨Z2655,Z7103,Z2655,Z2655⟩,Z3735⟩⟩,⟨⟨⟨Z141,(R Z4141 u84 84),Z141,Z141⟩,⟨Z1103,(R Z5439 u117 117),Z1103,Z1103⟩,⟨(R u38 Z1933 38),Z6800,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u57 Z3019 57),Z7289,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4568 u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5679 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2187,Z6888,Z2187,Z2187⟩,⟨Z3351,Z7518,Z3351,Z3351⟩⟩,⟨⟨(R Z620 u29 29),Z4992,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1582 93),Z5974,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2426 u48 48),Z7039,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3566,Z7799,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z851 65),(R Z5149 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,Z6725,Z1790,Z1790⟩,⟨(R Z2691 u56 56),Z7146,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R Z5186 u84 84),Z942,Z942⟩,⟨Z1829,Z6748,Z1829,Z1829⟩,⟨(R Z2850 u56 56),Z7185,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z247,(R Z4240 u117 117),Z247,Z247⟩,⟨(R u7 Z1139 7),(R Z5482 u50 50),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z6825,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7405 u80 80),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z436,(R Z4675 u50 50),Z436,Z436⟩,⟨Z1387,(R Z5762 u50 50),Z1387,Z1387⟩,⟨(R u12 Z2257 12),Z6925,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3432,(R Z7593 u28 28),Z3432,Z3432⟩⟩,⟨⟨(R Z673 u30 30),(R Z5028 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1637,Z6142,Z1637,Z1637⟩,⟨(R u57 Z2521 57),(R Z7066 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,Z5253,Z982,Z982⟩,⟨Z1849,(R Z6764 u80 80),Z1849,Z1849⟩,⟨(R (R u120 Z2928 120) u128 128),Z7218,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4422,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R Z5594 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 (R u112 Z2076 112) 120),(R (R Z6846 u28 28) u116 116),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u126 Z3205 126),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4911 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1479 93),(R (R (R Z5803 u50 50) u107 107) u117 117),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2326,Z6953,Z2326,Z2326⟩,⟨Z3469,Z7705,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),(R Z5061 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z6410 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),Z7082,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4091,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z5298 u50 50),Z1076,Z1076⟩,⟨(R u38 Z1876 38),(R Z6786 u80 80),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u121 Z2953 121),Z7268,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4490 u50 50),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,Z5645,Z1235,Z1235⟩,⟨(R Z2159 u58 58),Z6871,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7488 u80 80) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z551 12),Z4936,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1546 126),(R Z5855 u50 50),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z7004,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3525,(R Z7753 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z5118 u84 84) u107 107),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R Z1761 u102 102),(R Z6682 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2659,Z7125,Z2659,Z2659⟩,Z3741⟩⟩,⟨⟨⟨Z164,(R Z4158 u84 84),Z164,Z164⟩,⟨Z1110,Z5449,Z1110,Z1110⟩,⟨(R u38 Z1948 38),Z6806,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u57 Z3029 57),(R (R Z7297 u28 28) u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4584,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1361,Z5685,Z1361,Z1361⟩,⟨Z2198,Z6892,Z2198,Z2198⟩,⟨Z3359,Z7539,Z3359,Z3359⟩⟩,⟨⟨Z626,Z4997,Z626,Z626⟩,⟨Z1588,Z6014,Z1588,Z1588⟩,⟨(R u112 Z2431 112),Z7046,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3572,(R Z7813 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z864,(R Z5156 u84 84),Z864,Z864⟩,⟨(R Z1813 u107 107),Z6731,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2740,Z7152,Z2740,Z2740⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,Z5210,Z961,Z961⟩,⟨Z1833,Z6752,Z1833,Z1833⟩,⟨(R u120 Z2858 120),(R Z7194 u80 80),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z284,Z4322,Z284,Z284⟩,⟨(R u7 Z1146 7),(R (R Z5495 u50 50) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6832,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7413 u28 28) u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4688 u50 50),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1391,(R (R Z5775 u50 50) u117 117),Z1391,Z1391⟩,⟨(R u112 Z2280 112),(R Z6932 u80 80),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3439,Z7608,Z3439,Z3439⟩⟩,⟨⟨(R Z678 u30 30),Z5034,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6178,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2541 121),(R Z7070 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4050 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z991 u28 28),(R Z5268 u107 107),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1857,Z6768,Z1857,Z1857⟩,⟨(R u57 Z2939 57),(R Z7250 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4434 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1194,(R Z5611 u50 50),Z1194,Z1194⟩,⟨(R u57 Z2095 57),Z6856,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),(R Z7463 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4916 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u93 Z1487 93),(R Z5809 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2336,Z6965,Z2336,Z2336⟩,⟨Z3495,(R Z7716 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z722 7),(R Z5068 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z6559 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z7088,Z2620,Z2620⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4103,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5303 u117 117),Z1088,Z1088⟩,⟨(R Z1919 u102 102),(R Z6790 u80 80),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2961 121),Z7273,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4499 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5667,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2169,Z6878,Z2169,Z2169⟩,⟨Z3321,Z7495,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z559 12),(R Z4957 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1560,(R Z5862 u50 50),Z1560,Z1560⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7017,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3533,(R Z7759 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z823 1),(R Z5128 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z6715,Z1765,Z1765⟩,⟨(R Z2663 u116 116),(R Z7132 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4172 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1119,(R Z5464 u107 107),Z1119,Z1119⟩,⟨(R u7 Z1981 7),Z6810,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),Z7308,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4602 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,(R Z5697 u50 50),Z1368,Z1368⟩,⟨Z2210,Z6896,Z2210,Z2210⟩,⟨Z3378,(R Z7550 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u93 Z635 93),(R Z5012 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1592 93),Z6031,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2453 u107 107),(R Z7051 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3606,Z7823,Z3606,Z3606⟩⟩,⟨⟨Z897,(R (R Z5163 u84 84) u107 107),Z897,Z897⟩,⟨(R Z1817 u107 107),Z6735,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2745,(R Z7156 u116 116),Z2745,Z2745⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3837,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5171 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,Z6740,Z1822,Z1822⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7162,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4188 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,Z5471,Z1126,Z1126⟩,⟨(R u7 Z1992 7),Z6815,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3055 121),Z7336,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4616 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1374,(R Z5704 u117 117),Z1374,Z1374⟩,⟨Z2244,(R Z6902 u80 80),Z2244,Z2244⟩,⟨Z3388,Z7584,Z3388,Z3388⟩⟩,⟨⟨Z652,Z5019,Z652,Z652⟩,⟨Z1604,Z6103,Z1604,Z1604⟩,⟨(R (R u112 Z2501 112) u128 128),(R Z7058 u28 28),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3615,(R Z7840 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5218 u117 117),Z969,Z969⟩,⟨Z1838,Z6757,Z1838,Z1838⟩,⟨(R Z2877 u117 117),Z7202,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R Z298 u102 102),Z4339,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1163 71),Z5502,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6839 u28 28),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7442 u80 80) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u26 Z457 26),Z4704,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5784 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2310,(R Z6939 u80 80),Z2310,Z2310⟩,⟨Z3449,Z7623,Z3449,Z3449⟩⟩,⟨⟨(R Z702 u80 80),(R Z5046 u50 50),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u1 Z1672 1),Z6270,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2592,(R Z7075 u80 80),Z2592,Z2592⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4074,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1030,(R (R Z5279 u50 50) u107 107),Z1030,Z1030⟩,⟨(R Z1867 u116 116),Z6776,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2945 57),(R (R Z7255 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4466,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),(R Z5626 u50 50),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),(R Z6861 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3233 u64 64),(R Z7470 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4925,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5826 u50 50),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2347 u125 125),Z6986,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3505,(R Z7741 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),(R Z5094 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,Z6606,Z1741,Z1741⟩,⟨Z2637,Z7096,Z2637,Z2637⟩,Z3721⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1100 u30 30),Z5431,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u38 Z1925 38),(R Z6796 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7283,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4555 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5675 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2183,Z6885,Z2183,Z2183⟩,⟨Z3337,(R Z7512 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4982 u107 107),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1579 u29 29),Z5958,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2418,(R Z7029 u116 116),Z2418,Z2418⟩,⟨Z3551,Z7782,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z845 65),(R Z5136 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z6720,Z1787,Z1787⟩,⟨Z2676,Z7139,Z2676,Z2676⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,(R (R Z5182 u50 50) u84 84),Z926,Z926⟩,⟨Z1826,Z6744,Z1826,Z1826⟩,⟨Z2836,(R Z7170 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4231 u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5477 u107 107) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z6819 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,(R Z7381 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R Z4635 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,(R Z5756 u107 107),Z1378,Z1378⟩,⟨(R u12 Z2251 12),Z6920,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3427,(R Z7590 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z661,(R Z5024 u107 107),Z661,Z661⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6118,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z7063,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z5248,Z976,Z976⟩,⟨Z1845,Z6761,Z1845,Z1845⟩,⟨(R u120 Z2920 120),(R Z7213 u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4354 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),(R Z5589 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z6843 u28 28),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u62 Z3191 62),(R (R Z7448 u28 28) u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4906 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5794 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2320,Z6946,Z2320,Z2320⟩,⟨Z3455,(R Z7671 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z707 7),(R Z5053 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R Z6362 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u116 116),(R Z7079 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1051 93),(R Z5286 u50 50),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1871,(R Z6782 u80 80),Z1871,Z1871⟩,⟨(R u121 Z2949 121),(R Z7263 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4480 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1224 120),(R (R Z5639 u50 50) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2140,Z6866,Z2140,Z2140⟩,⟨Z3256,(R Z7479 u80 80),Z3256,Z3256⟩⟩,⟨⟨(R u12 Z547 12),(R Z4931 u50 50),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5833 u117 117),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u62 Z2358 62),(R Z6998 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3519,(R (R Z7746 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z759 12),(R Z5101 u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1758,(R Z6622 u116 116),Z1758,Z1758⟩,⟨Z2656,Z7106,Z2656,Z2656⟩,Z3737⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4142 u84 84),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1105,Z5444,Z1105,Z1105⟩,⟨(R u38 Z1935 38),Z6802,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u57 Z3020 57),(R Z7293 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4570,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R Z5681 u50 50),Z1341,Z1341⟩,⟨Z2188,Z6889,Z2188,Z2188⟩,⟨Z3352,(R Z7520 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z621,(R Z4993 u107 107),Z621,Z621⟩,⟨(R u93 Z1583 93),(R Z5990 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2427,Z7040,Z2427,Z2427⟩,⟨Z3568,(R Z7801 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5151 u50 50) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z6727,Z1791,Z1791⟩,⟨(R (R Z2692 u50 50) u56 56),Z7147,(R (R Z2692 u50 50) u56 56),(R (R Z2692 u50 50) u56 56)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R Z5188 u84 84) u117 117),Z943,Z943⟩,⟨Z1830,(R Z6749 u80 80),Z1830,Z1830⟩,⟨Z2851,(R Z7188 u80 80),Z2851,Z2851⟩⟩,⟨⟨Z261,Z4248,Z261,Z261⟩,⟨(R u7 Z1141 7),(R Z5484 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z6826,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7407 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R Z4676 u50 50),Z440,Z440⟩,⟨Z1388,(R Z5764 u117 117),Z1388,Z1388⟩,⟨(R u12 Z2258 12),Z6926,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3433,(R Z7594 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z675 u30 30),(R Z5030 u50 50),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1643,Z6154,Z1643,Z1643⟩,⟨(R u57 Z2522 57),Z7067,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z983,(R Z5254 u117 117),Z983,Z983⟩,⟨Z1851,Z6765,Z1851,Z1851⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7223,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4423,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z5596,Z1182,Z1182⟩,⟨Z2083,(R Z6847 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R (R Z7452 u28 28) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4912 u84 84) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1481 93),(R (R Z5805 u50 50) u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2330,Z6958,Z2330,Z2330⟩,⟨Z3470,Z7707,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5064 u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z6462,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z7084,Z2613,Z2613⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5299 u50 50) u117 117),Z1077,Z1077⟩,⟨(R u38 Z1877 38),(R Z6787 u80 80),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u121 Z2955 121),Z7269,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,(R Z4492 u50 50),Z334,Z334⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5648 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2161 u58 58),(R Z6872 u116 116),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7490,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z553 12),Z4953,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1553,(R Z5856 u50 50),Z1553,Z1553⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7009,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3528,(R Z7754 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z811,(R Z5119 u84 84),Z811,Z811⟩,⟨Z1762,(R Z6694 u116 116),Z1762,Z1762⟩,⟨(R Z2660 u116 116),(R Z7129 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4165 u50 50) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1113,(R Z5450 u117 117),Z1113,Z1113⟩,⟨(R u38 Z1949 38),Z6807,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z3030 57),(R Z7298 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4590 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),(R Z5693 u50 50),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2204,Z6893,Z2204,Z2204⟩,⟨Z3372,Z7541,Z3372,Z3372⟩⟩,⟨⟨(R u93 Z628 93),(R Z4998 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1589,(R Z6022 u116 116),Z1589,Z1589⟩,⟨(R u112 Z2435 112),Z7048,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3574,Z7819,Z3574,Z3574⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z5157 u84 84) u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1814,Z6732,Z1814,Z1814⟩,⟨Z2741,Z7153,Z2741,Z2741⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z5212,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1834,Z6753,Z1834,Z1834⟩,⟨(R u120 Z2859 120),(R Z7195 u80 80),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z287,Z4323,Z287,Z287⟩,⟨(R u7 Z1148 7),(R Z5497 u50 50),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z6833,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7417 u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z451 12),(R Z4691 u50 50),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨Z1392,(R Z5777 u50 50),Z1392,Z1392⟩,⟨Z2282,(R Z6933 u80 80),Z2282,Z2282⟩,⟨Z3443,Z7612,Z3443,Z3443⟩⟩,⟨⟨Z683,Z5035,Z683,Z683⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6194 u28 28),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2542 121),(R Z7071 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4052 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z992 u28 28),(R Z5271 u50 50),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1859,Z6772,Z1859,Z1859⟩,⟨(R u57 Z2940 57),(R Z7251 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4447 u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u56 56),Z5615,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2097 57),Z6857,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7465 u80 80),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4917 u84 84) u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u93 Z1490 93),(R Z5810 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2342 u125 125),(R Z6969 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3498,(R Z7725 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),(R Z5071 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R (R Z6562 u28 28) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z7089,Z2623,Z2623⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4104,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1089,Z5305,Z1089,Z1089⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z6791 u80 80) u116 116),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2962 121),Z7274,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4506,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z5668 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2173,(R Z6879 u116 116),Z2173,Z2173⟩,⟨Z3325,Z7497,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z561 12),(R Z4960 u50 50),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1562,(R Z5864 u117 117),Z1562,Z1562⟩,⟨(R u126 (R u112 Z2390 112) 126),Z7018,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3534,(R (R Z7761 u28 28) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5129 u84 84) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1767,(R Z6716 u80 80),Z1767,Z1767⟩,⟨(R Z2664 u116 116),(R Z7133 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3757⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4176 u84 84) u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1121,Z5465,Z1121,Z1121⟩,⟨(R u7 Z1984 7),Z6811,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3034 57),(R Z7322 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4603 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R Z5698 u117 117),Z1369,Z1369⟩,⟨Z2212,Z6897,Z2212,Z2212⟩,⟨Z3382,(R Z7559 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u93 Z637 93),Z5013,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1594 93),Z6038,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u112 Z2481 112),(R Z7053 u80 80),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3609,(R Z7825 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z909,(R (R Z5164 u84 84) u107 107),Z909,Z909⟩,⟨Z1818,Z6736,Z1818,Z1818⟩,⟨Z2772,Z7158,Z2772,Z2772⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u90 90),(R (R Z5178 u50 50) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1823,Z6741,Z1823,Z1823⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7164,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4206,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,Z5472,Z1127,Z1127⟩,⟨(R u7 Z1993 7),(R Z6816 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3057 121),Z7338,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4619 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z5707,Z1375,Z1375⟩,⟨Z2245,Z6913,Z2245,Z2245⟩,⟨Z3390,(R Z7586 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z653,Z5020,Z653,Z653⟩,⟨Z1606,Z6107,Z1606,Z1606⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z7059,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3616,(R Z7842 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,Z5221,Z971,Z971⟩,⟨Z1839,Z6758,Z1839,Z1839⟩,⟨(R u120 Z2907 120),Z7204,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4347 u50 50),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R Z5504 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 Z2061 112),(R Z6840 u28 28),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7444 u28 28) u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u26 Z459 26),Z4707,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5785 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2316,(R Z6940 u80 80),Z2316,Z2316⟩,⟨Z3451,(R Z7633 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z703,Z5049,Z703,Z703⟩,⟨(R u1 Z1674 1),(R Z6294 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2596,(R Z7076 u80 80),Z2596,Z2596⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4076,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1044 u29 29),(R Z5280 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1868 u116 116),(R Z6777 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2946 57),(R Z7256 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4467,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1217 120),(R Z5628 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2128 121),Z6863,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3234 u64 64),(R Z7471 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4927,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5827 u50 50),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2348,(R Z6990 u116 116),Z2348,Z2348⟩,⟨Z3506,(R Z7742 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5096 u50 50) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,Z6610,Z1746,Z1746⟩,⟨Z2651,(R Z7097 u28 28),Z2651,Z2651⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4138 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),Z5433,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z1928 38),Z6798,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7285 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4559,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5676 u107 107) u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2185,(R Z6886 u80 80),Z2185,Z2185⟩,⟨Z3339,Z7515,Z3339,Z3339⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4985 u50 50),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u93 Z1580 93),Z5959,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2423 u48 48),Z7037,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3563,Z7797,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z847 65),(R Z5137 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z6722,Z1788,Z1788⟩,⟨Z2686,(R Z7143 u116 116),Z2686,Z2686⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R (R Z5183 u84 84) u117 117),Z938,Z938⟩,⟨Z1827,Z6745,Z1827,Z1827⟩,⟨Z2839,Z7179,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4232 u50 50),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5479 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z6822,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3079,(R Z7398 u80 80),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z430 65),Z4644,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R (R Z5757 u107 107) u117 117),Z1379,Z1379⟩,⟨(R u12 Z2252 12),(R Z6922 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3428,(R Z7591 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z663,(R (R Z5025 u107 107) u117 117),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6130 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z7064,Z2507,Z2507⟩,Z3621⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,(R Z5249 u107 107),Z977,Z977⟩,⟨Z1846,(R Z6762 u116 116),Z1846,Z1846⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7216,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4356 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1172 71),(R Z5592 u50 50),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u112 Z2074 112),(R Z6844 u28 28),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z7449 u28 28) u80 80),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4908 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1475 93),(R Z5795 u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2321,Z6947,Z2321,Z2321⟩,⟨Z3456,(R Z7676 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z710 7),Z5056,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z6363 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),(R (R Z7080 u80 80) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4087 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1054 93),(R Z5288 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u38 Z1873 38),(R (R Z6783 u28 28) u80 80),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u121 Z2951 121),Z7265,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4482,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1228 120),(R Z5641 u50 50),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2143,(R Z6867 u116 116),Z2143,Z2143⟩,⟨Z3257,(R Z7480 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u12 Z548 12),Z4932,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1541 126),(R Z5834 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R (R Z6999 u28 28) u116 116),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3521,(R Z7749 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z770 12),(R Z5115 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1759 u102 102),Z6626,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2657,Z7111,Z2657,Z2657⟩,Z3738⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4150 u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1107,(R Z5445 u107 107),Z1107,Z1107⟩,⟨(R u38 Z1937 38),Z6803,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3021 57),(R Z7294 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4571,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1355,Z5682,Z1355,Z1355⟩,⟨Z2194,Z6890,Z2194,Z2194⟩,⟨Z3353,(R Z7528 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z623 u29 29),Z4994,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1585,Z5998,Z1585,Z1585⟩,⟨(R u112 Z2429 112),Z7042,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3569,Z7808,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z854 65),(R Z5152 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z6728,Z1794,Z1794⟩,⟨Z2729,Z7148,Z2729,Z2729⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z954,(R (R Z5189 u84 84) u117 117),Z954,Z954⟩,⟨Z1831,Z6750,Z1831,Z1831⟩,⟨(R u120 Z2856 120),(R Z7189 u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u38 Z267 38),Z4318,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1143 7),Z5486,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z6827 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7409 u80 80) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R Z4679 u50 50) u117 117),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1389,Z5766,Z1389,Z1389⟩,⟨(R u12 Z2262 12),Z6928,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3434,(R (R Z7595 u28 28) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R Z676 u30 30),Z5031,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1654 u128 128),Z6158,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2524 57),(R Z7068 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,Z5256,Z986,Z986⟩,⟨Z1853,Z6766,Z1853,Z1853⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7244,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4430,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1183,(R Z5608 u107 107),Z1183,Z1183⟩,⟨(R u57 Z2086 57),Z6848,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),(R Z7461 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4913 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1484 93),(R (R Z5806 u50 50) u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2332,Z6960,Z2332,Z2332⟩,⟨Z3471,(R Z7710 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R Z5065 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z6543 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2617,(R Z7085 u28 28),Z2617,Z2617⟩,Z3708⟩⟩,⟨⟨⟨Z87,(R Z4099 u50 50),Z87,Z87⟩,⟨Z1079,(R Z5301 u50 50),Z1079,Z1079⟩,⟨(R u38 Z1879 38),(R Z6788 u80 80),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2956 121),(R Z7270 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4494,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5663 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2162 u58 58),Z6874,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7491 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z555 12),Z4954,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1558,(R (R Z5858 u50 50) u117 117),Z1558,Z1558⟩,⟨(R u126 Z2380 126),Z7011,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3530,(R (R Z7757 u28 28) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5121 u50 50) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u102 102),Z6713,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2661 u116 116),(R Z7130 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3753⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4167 u50 50) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1114,Z5452,Z1114,Z1114⟩,⟨(R u38 Z1950 38),(R Z6808 u28 28),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z3031 57),(R Z7300 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4592 u107 107),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1364 u28 28),(R (R Z5694 u50 50) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2207,Z6894,Z2207,Z2207⟩,⟨Z3373,(R Z7544 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u93 Z631 93),Z5000,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1590 93),(R Z6023 u116 116),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u112 Z2437 112),Z7049,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3575,(R Z7821 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5159 u50 50) u84 84) u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1815 u107 107),(R Z6733 u80 80),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2743,Z7154,Z2743,Z2743⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R Z5213 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1835,(R Z6754 u28 28),Z1835,Z1835⟩,⟨(R u120 Z2860 120),(R Z7198 u80 80),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4330,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1149 7),(R Z5498 u50 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z6835,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3120 u128 128),(R Z7419 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4695 u117 117),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1393,(R Z5778 u50 50),Z1393,Z1393⟩,⟨(R u112 Z2285 112),(R Z6934 u80 80),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3445,Z7614,Z3445,Z3445⟩⟩,⟨⟨(R Z699 u80 80),(R Z5042 u50 50),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6195 u28 28),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2547 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4063,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z994 u28 28),(R Z5273 u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1862,Z6773,Z1862,Z1862⟩,⟨(R u57 Z2941 57),(R Z7252 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4450,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),(R (R Z5619 u50 50) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2115 121),Z6858,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3211,(R (R Z7466 u80 80) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z519,(R Z4919 u84 84),Z519,Z519⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5812 u107 107) u117 117),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2344 u125 125),(R Z6972 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3500,(R Z7733 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),(R Z5089 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z6570,Z1712,Z1712⟩,⟨Z2632,Z7090,Z2632,Z2632⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4108 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1092,(R Z5308 u117 117),Z1092,Z1092⟩,⟨(R (R Z1921 u102 102) u117 117),Z6793,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z2963 121),Z7275,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4508,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),Z5670,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2175,(R Z6881 u116 116),Z2175,Z2175⟩,⟨Z3326,(R Z7499 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z564 12),Z4961,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1563,(R Z5865 u117 117),Z1563,Z1563⟩,⟨(R u126 Z2393 126),(R Z7020 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,(R (R Z7764 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5132 u50 50) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1770,Z6717,Z1770,Z1770⟩,⟨Z2665,(R Z7134 u28 28),Z2665,Z2665⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4182 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1123,(R Z5467 u50 50),Z1123,Z1123⟩,⟨(R u7 Z1986 7),Z6812,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3045 121),Z7326,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4604 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z5700,Z1370,Z1370⟩,⟨Z2213,Z6898,Z2213,Z2213⟩,⟨Z3384,(R Z7568 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u93 Z641 93),(R Z5015 u50 50),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1595 93),Z6047,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u112 Z2482 112),Z7054,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3610,(R Z7828 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5166 u50 50) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1819,Z6737,Z1819,Z1819⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7159,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34749 ok34749)
