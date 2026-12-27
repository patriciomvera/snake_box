import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s24731 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026943869403299936) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 954863182198259764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535523156041) (lf 1103489673596534846) (lf 44535523156041) (lf 44535523156041)) (node (lf 3252619) (lf 127556906319946) (lf 3252619) (lf 3252619))) (node (node (lf 1155211) (lf 1026937269984591896) (lf 1155211) (lf 1155211)) (node (lf 11215908654132681310224) (lf 119858981978166) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 999920078253867162) (lf 936839987327189000) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391803)) (node (node (lf 14161207443) (lf 8043699236229295472668) (lf 14161207443) (lf 14161207443)) (node (lf 106115691421881) (lf 116561923440716) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789635) (lf 7674728317161321299980) (lf 15369789635) (lf 15369789635)) (lf 3391859)) (node (node (lf 4228112411) (lf 13690830888) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 1103463281961631756) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 1044926384021225508) (lf 16040911055) (lf 16040911055)) (lf 94567329103916))) (node (node (node (lf 1597573) (lf 1106040) (lf 1597573) (lf 1597573)) (node (lf 94569476931722) (lf 954868679756480564) (lf 94569476931722) (lf 94569476931722)) (node (lf 1008921229322190992) (lf 134705745363024) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3195149)) (node (node (lf 112711552966797) (lf 900805692213231644) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716796102272647188) (lf 112158239719482) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832853205) (lf 130854232637448) (lf 14832853205) (lf 14832853205)) (lf 3342661)) (node (node (lf 116558702747794) (lf 981870487788011548) (lf 116558702747794) (lf 116558702747794)) (node (lf 9445602264933595545776) (lf 981901274113589332) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307766132901) (lf 936849887495585812) (lf 130307766132901) (lf 130307766132901)) (lf 3506557)) (node (node (lf 12953297041) (lf 868392) (lf 12953297041) (lf 12953297041)) (node (lf 981897982156300426) (lf 134705744871444) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859795) (lf 828759099599880230) (lf 1859795) (lf 1859795)) (lf 981884783653765174))) (node (node (node (lf 1409392645) (lf 125351036780568) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 981901273039798324) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132995625029) (lf 936825693675814920) (lf 51132995625029) (lf 51132995625029)) (lf 3326231)) (node (node (lf 1302667) (lf 774704904928591900) (lf 1302667) (lf 1302667)) (node (lf 855785096552530086) (lf 983098) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101321435) (lf 5682263784414951669772) (lf 15101321435) (lf 15101321435)) (lf 3277139)) (node (node (lf 1269787) (lf 11543085096) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 125358956118106) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 7674584207470803320854) (lf 131407143526567) (lf 131407143526567)) (lf 9060171800)) (node (node (lf 11476967587) (lf 94565114003500) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 1103496268921569316) (lf 112713566560397) (lf 112713566560397)) (node (lf 25233924212) (lf 936839987327451174) (lf 25233924212) (lf 25233924212)) (lf 1008911878707740736))) (node (node (node (lf 581639) (lf 426008) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 868404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967005335) (lf 792716001010696200) (lf 14967005335) (lf 14967005335)) (lf 3195179)) (node (node (lf 1450129) (lf 8264961085922410414108) (lf 1450129) (lf 1450129)) (node (lf 12684992669) (lf 105561170198592) (lf 12684992669) (lf 12684992669)) (node (lf 193520556802128) (lf 7453160222693544607756) (lf 193520556802128) (lf 193520556802128)) (lf 3514795)) (node (node (lf 1279072873654419468) (lf 125351036928040) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125907840311429) (lf 134699569741832) (lf 125907840311429) (lf 125907840311429)) (node (lf 109412288167125515646877738) (lf 909809593067552790) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 10470121500)) (node (node (lf 88253503491431971867082756) (lf 8043735273822407524396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436465223) (lf 134702523875376) (lf 5436465223) (lf 5436465223)) (node (lf 1810621) (lf 7674728336952530599984) (lf 1810621) (lf 1810621)) (lf 13691314252)))) (node (node (node (node (lf 548871) (lf 15033491552) (lf 548871) (lf 548871)) (node (lf 1035927981061849222) (lf 100063611633716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553310987325458780586000) (lf 134703328313412) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3318163) (lf 882809985267433534) (lf 3318163) (lf 3318163))) (node (node (lf 1155085) (lf 14630469656) (lf 1155085) (lf 1155085)) (node (lf 12886352044) (lf 1026920777712959542) (lf 12886352044) (lf 12886352044)) (node (lf 1810525) (lf 101166881308680) (lf 1810525) (lf 1810525)) (lf 3522875)) (node (node (lf 1220629) (lf 918820093004709916) (lf 1220629) (lf 1220629)) (node (lf 12953575609) (lf 119860458373196) (lf 12953575609) (lf 12953575609)) (node (lf 1035953273856082082) (lf 693635711173345300) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424633)) (node (node (lf 6375858207) (lf 116555346772008) (lf 6375858207) (lf 6375858207)) (node (lf 14027399365) (lf 134702523580428) (lf 14027399365) (lf 14027399365)) (node (lf 974931) (lf 792723699068698660) (lf 974931) (lf 974931)) (lf 116557561364532))) (node (node (node (lf 1204363) (lf 85765799510040) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 12885426228) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 666609712007053320) (lf 6107603027) (lf 6107603027)) (lf 3162383)) (node (node (lf 7527046286980976582794) (lf 1008892084880736284) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638307581975) (lf 116556286296122) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 936856480001851400) (lf 15101305037) (lf 15101305037)) (lf 3260743)) (node (node (lf 1237015) (lf 1008892085552283676) (lf 1237015) (lf 1237015)) (node (lf 5570601027) (lf 123159530176596) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041039229092) (lf 7674728321559367811092) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 9060024331)) (node (node (lf 105563720745104) (lf 918828887084269612) (lf 105563720745104) (lf 105563720745104)) (node (lf 44535388921925) (lf 1103489670912180246) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 855785095410728998) (lf 991349) (lf 991349)) (lf 100064887128118))) (node (node (node (lf 4630683653) (lf 1026915279751708696) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 116556286296116) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308438262509764628) (lf 792714901499052040) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3195163)) (node (node (lf 1695903) (lf 864776894657495068) (lf 1695903) (lf 1695903)) (node (lf 855784546461073558) (lf 918839884214009920) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14967070927) (lf 6493920523659648335884) (lf 14967070927) (lf 14967070927)) (lf 3473749)) (node (node (lf 85232590957989897410068490) (lf 112155286732840) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 1026943867457142880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608659657) (lf 1044926383081701398) (lf 128108608659657) (lf 128108608659657)) (lf 119855827861528)) (node (node (lf 12013854883) (lf 8412580083304722071596) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 1103478676869480486) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007725) (lf 1071984265803972646) (lf 1007725) (lf 1007725)) (lf 105562445381696))) (node (node (node (lf 40133852274697) (lf 125351036928024) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449485359) (lf 100063611666486) (lf 7449485359) (lf 7449485359)) (node (lf 1843401) (lf 936831191234035720) (lf 1843401) (lf 1843401)) (lf 3178801)) (node (node (lf 1543675923) (lf 954848888547131420) (lf 1543675923) (lf 1543675923)) (node (lf 96111964126363120197550110) (lf 116561655005256) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321425) (lf 1044925282898968588) (lf 15101321425) (lf 15101321425)) (lf 3457381)) (node (node (lf 14832345243) (lf 900825483422728232) (lf 14832345243) (lf 14832345243)) (node (lf 8412634141899923931268) (lf 81372115009544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742797) (lf 7674755344256643710998) (lf 7315742797) (lf 7315742797)) (lf 9328607272)) (node (node (lf 125355869642914) (lf 8265123224305089069100) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989323) (lf 1103492971191943216) (lf 6375989323) (lf 6375989323)) (node (lf 17181819102) (lf 1071984266475061296) (lf 17181819102) (lf 17181819102)) (lf 981901276328181844)))) (node (node (node (node (lf 286739) (lf 15301927012) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 119852807700532) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858317001) (lf 134705745264708) (lf 114912858317001) (lf 114912858317001)) (node (lf 3514795) (lf 8191291225207982391364) (lf 3514795) (lf 3514795))) (node (node (lf 81000834017446539126980612) (lf 125351439925272) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 12214796342) (lf 3691421747) (lf 3691421747)) (node (lf 6241869853) (lf 127555160375304) (lf 6241869853) (lf 6241869853)) (lf 3350935)) (node (node (lf 46732801155093) (lf 8265096193911231774748) (lf 46732801155093) (lf 46732801155093)) (node (lf 17248559295) (lf 1026932872340865100) (lf 17248559295) (lf 17248559295)) (node (lf 13134604257418382426148) (lf 828753600833699860) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3539321)) (node (node (lf 1826975) (lf 14630469672) (lf 1826975) (lf 1826975)) (node (lf 127557309112516) (lf 134705744805900) (lf 127557309112516) (lf 127557309112516)) (node (lf 1007667) (lf 936849888569327652) (lf 1007667) (lf 1007667)) (lf 1105972))) (node (node (node (lf 1597587) (lf 1026906483658555416) (lf 1597587) (lf 1597587)) (node (lf 59926403964965) (lf 13422362676) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916739) (lf 747674506507681800) (lf 14295916739) (lf 14295916739)) (lf 3293455)) (node (node (lf 253963) (lf 85769960357916) (lf 253963) (lf 253963)) (node (lf 11437512780695877238806) (lf 119854821228602) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832738461) (lf 122052099489800) (lf 14832738461) (lf 14832738461)) (lf 3162443)) (node (node (lf 10256524826167014998022) (lf 10469851164) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13624713411) (lf 126458065109076) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 127553281507348) (lf 1892455) (lf 1892455)) (lf 123154362793995)) (node (node (lf 123158188507280) (lf 11543150636) (lf 123158188507280) (lf 123158188507280)) (node (lf 51132727140421) (lf 765696606900404250) (lf 51132727140421) (lf 51132727140421)) (node (lf 2007269) (lf 936849888703545382) (lf 2007269) (lf 2007269)) (lf 116557292929082))) (node (node (node (lf 13221601413) (lf 105557411659800) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 14630469684) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 81368558239752) (lf 117112149942421) (lf 117112149942421)) (lf 3440925)) (node (node (lf 3288473613) (lf 1008892084880834588) (lf 3288473613) (lf 3288473613)) (node (lf 1573049) (lf 116561118134336) (lf 1573049) (lf 1573049)) (node (lf 14967070879) (lf 666609715362562060) (lf 14967070879) (lf 14967070879)) (lf 3440987)) (node (node (lf 8043492070650799079562) (lf 426024) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 15033368672) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108541542600) (lf 101165136658454) (lf 128108541542600) (lf 128108541542600)) (lf 9060679704)) (node (node (lf 8338730055520019054755) (lf 109962706092076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132676) (lf 134701315047462) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105581) (lf 882798990151155754) (lf 2105581) (lf 2105581)) (lf 13422878792))) (node (node (node (lf 79791760533807327459983364) (lf 954868679756480536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243495) (lf 8412634131997808754742) (lf 4228243495) (lf 4228243495)) (node (lf 51133398278219) (lf 765702099425329160) (lf 51133398278219) (lf 51133398278219)) (lf 3375413)) (node (node (lf 3422740499) (lf 10469457948) (lf 3422740499) (lf 3422740499)) (node (lf 12953575583) (lf 13422641224) (lf 12953575583) (lf 12953575583)) (node (lf 1843409) (lf 1044928581433901068) (lf 1843409) (lf 1843409)) (lf 3391851)) (node (node (lf 12684861589) (lf 12885426216) (lf 12684861589) (lf 12684861589)) (node (lf 56630151028807) (lf 134701583253512) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315497005) (lf 1044928582373425178) (lf 7315497005) (lf 7315497005)) (lf 123154362794024)) (node (node (lf 125355869642884) (lf 1026915280154820652) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449862223) (lf 134702926594110) (lf 7449862223) (lf 7449862223)) (node (lf 2105569) (lf 107764488126532) (lf 2105569) (lf 2105569)) (lf 14228185172)))) (node (node (node (node (lf 1106053) (lf 15436177510) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 475188) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085556881) (lf 134706147213382) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260681) (lf 1044949476315889738) (lf 3260681) (lf 3260681))) (node (node (lf 112711552868493) (lf 983064) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 13422362682) (lf 12282388627) (lf 12282388627)) (node (lf 6241820749) (lf 111063023042568) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 117108525670547) (lf 116558702215196) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526449) (lf 112158239965260) (lf 12953526449) (lf 12953526449)) (node (lf 128108474425541) (lf 828759098391920660) (lf 128108474425541) (lf 128108474425541)) (lf 3391869)) (node (node (lf 12819095703) (lf 123153356161064) (lf 12819095703) (lf 12819095703)) (node (lf 99740291179273090748661770) (lf 134702523645972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 111830139851395718072385586) (lf 936838887815823396) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9329115188))) (node (node (node (lf 872488965) (lf 94560953106456) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 1026932871938015284) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728659) (lf 855760899175186440) (lf 1728659) (lf 1728659)) (lf 3211543)) (node (node (lf 1187979) (lf 7822194192156302082076) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 15301640250) (lf 105015777091735) (lf 105015777091735)) (node (lf 1576312652513787934) (lf 999913472794427400) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3178833)) (node (node (lf 12282224791) (lf 864785690750451752) (lf 12282224791) (lf 12282224791)) (node (lf 15235375299) (lf 1008926170412744794) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 1044957169273520148) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9060024344)) (node (node (lf 2885984291) (lf 100067101294636) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082885) (lf 1103486373316771876) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798647) (lf 855775193363628070) (lf 7986798647) (lf 7986798647)) (lf 475147))) (node (node (node (lf 1105927) (lf 119852807651352) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 123153356161076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002017000365523092) (lf 127553281097736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227943)) (node (node (lf 5436219409) (lf 819740897981153308) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957843482) (lf 123158187999296) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457348688) (lf 1044916486805815308) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3342687)) (node (node (lf 1286173) (lf 1026920777309929512) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 15436021862) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 855766397270605846) (lf 61030076604459) (lf 61030076604459)) (lf 954848891969896476)) (node (node (lf 29140078370853) (lf 8412634126500250615852) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707854107422429315212) (lf 134705745018918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007261) (lf 936849889374634032) (lf 2007261) (lf 2007261)) (lf 1008918476045942860))) (node (node (node (lf 106507) (lf 13422362648) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 8412670160794827784246) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584816600607743361050) (lf 127554354970632) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3506485)) (node (node (lf 12013707411) (lf 105563585773596) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028272) (lf 8265096220299510841420) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 909828289194442764) (lf 6913040483) (lf 6913040483)) (lf 3309935)) (node (node (lf 121506572181645) (lf 981896874993221672) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736546106405347334) (lf 16442245128) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130307430383788) (lf 882790194058133530) (lf 130307430383788) (lf 130307430383788)) (lf 9060679720)) (node (node (lf 56628540203047) (lf 11543593004) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966972619) (lf 134704134553680) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 114361557975110) (lf 3187075) (lf 3187075)) (lf 119856096428122))))) (node (node (node (node (node (lf 155653) (lf 1026943869671735392) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 1008906378532012084) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750412361) (lf 134702925660222) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260675) (lf 127557308973136) (lf 3260675) (lf 3260675))) (node (node (lf 1269899) (lf 116555346771992) (lf 1269899) (lf 1269899)) (node (lf 11215908654132547092496) (lf 8412724203990356328502) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 999920078253801626) (lf 127554489204744) (lf 999920078253801626) (lf 999920078253801626)) (lf 3440955)) (node (node (lf 12013756563) (lf 8265060165114212745244) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421873) (lf 8265123241897275113548) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789603) (lf 936825693676290060) (lf 15369789603) (lf 15369789603)) (lf 3252619)) (node (node (lf 6375596059) (lf 112158239719464) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 1103464381473275916) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040902862) (lf 7674611236765148987428) (lf 16040902862) (lf 16040902862)) (lf 100064886702132))) (node (node (node (lf 1204359) (lf 983051) (lf 1204359) (lf 1204359)) (node (lf 11544125578) (lf 981890277923356724) (lf 11544125578) (lf 11544125578)) (node (lf 1008921229322158224) (lf 1103512764549021776) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3244301)) (node (node (lf 6346382602072256233604) (lf 918820090991149084) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387172460461588500) (lf 1026937269984591930) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832853197) (lf 104458302767112) (lf 14832853197) (lf 14832853197)) (lf 3162439)) (node (node (lf 116558232961156) (lf 119857237147676) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 119860995244116) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 855765297758978068) (lf 128108474179749) (lf 128108474179749)) (lf 3539325)) (node (node (lf 15100780689) (lf 983080) (lf 15100780689) (lf 15100780689)) (node (lf 981896882577490058) (lf 1103472078725873686) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859763) (lf 792724798580326438) (lf 1859763) (lf 1859763)) (lf 1008906381149601846))) (node (node (node (lf 2483134469) (lf 7113867288) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059301) (lf 1008922871206674484) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544308438262509879364) (lf 127552744161288) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3424537)) (node (node (lf 1695883) (lf 94568469331996) (lf 1695883) (lf 1695883)) (node (lf 855785096552530070) (lf 109964048269376) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1843423) (lf 6051198665889813790732) (lf 1843423) (lf 1843423)) (lf 3375445)) (node (node (lf 50031738724379) (lf 94566053412904) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 126458467762266) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857454854370) (lf 828753600967917590) (lf 130857454854370) (lf 130857454854370)) (lf 112159246352408)) (node (node (lf 12013838499) (lf 11543199788) (lf 12013838499) (lf 12013838499)) (node (lf 130305886871693) (lf 134705745002532) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007723) (lf 999890383050162214) (lf 1007723) (lf 1007723)) (lf 1035933476740448320))) (node (node (node (lf 1237127) (lf 8053489688) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 983092) (lf 3288719403) (lf 3288719403)) (node (lf 14899888278) (lf 101165136265224) (lf 14899888278) (lf 14899888278)) (lf 3309867)) (node (node (lf 1712273) (lf 8412535038512355262492) (lf 1712273) (lf 1712273)) (node (lf 105565801250972) (lf 12885884992) (lf 105565801250972) (lf 105565801250972)) (node (lf 15101321437) (lf 7674521151578461880332) (lf 15101321437) (lf 15101321437)) (lf 3375461)) (node (node (lf 10537361557) (lf 7114014760) (lf 10537361557) (lf 10537361557)) (node (lf 125908377182341) (lf 76974068432904) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288176132714901618730) (lf 936831191234428950) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 94567328481320)) (node (node (lf 125905692565667) (lf 8265096202707324796972) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 1103486374122078256) (lf 6376005711) (lf 6376005711)) (node (lf 1153055660864929980) (lf 936845484885590064) (lf 1153055660864929980) (lf 1153055660864929980)) (lf 13691347020)))) (node (node (node (node (lf 155659) (lf 15033524320) (lf 155659) (lf 155659)) (node (lf 126456052375686) (lf 105557411708980) (lf 126456052375686) (lf 126456052375686)) (node (lf 12396576851988690042896) (lf 1103492972534120516) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3326211) (lf 127556100079678) (lf 3326211) (lf 3326211))) (node (node (lf 42334217805837) (lf 119854821228568) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879678096) (lf 125356540198966) (lf 11879678096) (lf 11879678096)) (node (lf 6510321755) (lf 882802288551657480) (lf 6510321755) (lf 6510321755)) (lf 3162431)) (node (node (lf 15944596496389) (lf 112160655638556) (lf 15944596496389) (lf 15944596496389)) (node (lf 141300197744825) (lf 8412724216084984234060) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 828752501322055700) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 1302683) (lf 14227767336) (lf 1302683) (lf 1302683)) (node (lf 128107132035269) (lf 1103486371706159116) (lf 128107132035269) (lf 128107132035269)) (node (lf 974899) (lf 7674638258362913259556) (lf 974899) (lf 974899)) (lf 119856096297012))) (node (node (node (lf 1335435) (lf 864776894657298456) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 105561169854516) (lf 26941055131685) (lf 26941055131685)) (node (lf 12470404363979179180050) (lf 675616911396012040) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 3211535)) (node (node (lf 7527046286980775231620) (lf 1026906483658653724) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 1008926169741606970) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101304989) (lf 999906875724562440) (lf 15101304989) (lf 15101304989)) (lf 3293511)) (node (node (lf 30238247673875) (lf 123155772080156) (lf 30238247673875) (lf 30238247673875)) (node (lf 5033746499) (lf 1008922872817385556) (lf 5033746499) (lf 5033746499)) (node (lf 9003056068993060733092) (lf 909808493555925012) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 94567060045835)) (node (node (lf 123155906789520) (lf 954857684640104492) (lf 123155906789520) (lf 123155906789520)) (node (lf 44535388921869) (lf 134700241305622) (lf 44535388921869) (lf 44535388921869)) (node (lf 958565) (lf 882806693175001126) (lf 958565) (lf 958565)) (lf 12214919222))) (node (node (node (lf 4630814725) (lf 11543085080) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 1008926169741606964) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916741) (lf 101165002031112) (lf 14295916741) (lf 14295916741)) (lf 3277083)) (node (node (lf 927828394321723526) (lf 918820090991247388) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12886417590) (lf 112163071557696) (lf 12886417590) (lf 12886417590)) (node (lf 1827035) (lf 828743704692031500) (lf 1827035) (lf 1827035)) (lf 3490133)) (node (node (lf 120407194837147) (lf 116553870114856) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907571876035) (lf 125359358771296) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108541542600) (lf 765694404723032086) (lf 128108541542600) (lf 128108541542600)) (lf 123154362794008)) (node (node (lf 15235080355) (lf 864785693569187884) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323533) (lf 134702523793446) (lf 130306155323533) (lf 130306155323533)) (node (lf 893021) (lf 1044931881982099498) (lf 893021) (lf 893021)) (lf 918844284206678088))) (node (node (node (lf 40134926016521) (lf 7114014744) (lf 40134926016521) (lf 40134926016521)) (node (lf 3154468903) (lf 105565330604086) (lf 3154468903) (lf 3154468903)) (node (lf 15101239497) (lf 127553415331848) (lf 15101239497) (lf 15101239497)) (lf 3211569)) (node (node (lf 1812111379) (lf 981870486714007580) (lf 1812111379) (lf 1812111379)) (node (lf 11732417495893667069982) (lf 119860189937736) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305041) (lf 828753600296828940) (lf 15101305041) (lf 15101305041)) (lf 3506533)) (node (node (lf 86322065875085) (lf 918839882200645672) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 134700240912392) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742765) (lf 1044949472826228758) (lf 7315742765) (lf 7315742765)) (lf 109960223064104)) (node (node (lf 1026915284114751620) (lf 119858310889516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 1103496269726875696) (lf 7449731147) (lf 7449731147)) (node (lf 17181819070) (lf 104465953243198) (lf 17181819070) (lf 17181819070)) (lf 1026937272333533268)))) (node (node (node (node (lf 548883) (lf 15301959780) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 123151745237044) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085573325) (lf 1103512763743715396) (lf 123709085573325) (lf 123709085573325)) (node (lf 3178761) (lf 1044949475913236548) (lf 3178761) (lf 3178761))) (node (node (lf 95117487743109) (lf 15301640216) (lf 95117487743109) (lf 95117487743109)) (node (lf 3959857203) (lf 954868679756480570) (lf 3959857203) (lf 3959857203)) (node (lf 6510321749) (lf 104465953177608) (lf 6510321749) (lf 6510321749)) (lf 3408193)) (node (node (lf 46732801187861) (lf 8412670146501176623132) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115557171377) (lf 125358016593996) (lf 106115557171377) (lf 106115557171377)) (node (lf 107598678076771388835266596) (lf 747678906701889556) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3187075)) (node (node (lf 10671579287) (lf 119854821228584) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 1103512759985618956) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 127555698196516) (lf 811091) (lf 811091)) (lf 425995))) (node (node (node (lf 1597603) (lf 85769020735512) (lf 1597603) (lf 1597603)) (node (lf 59926403964941) (lf 954875276826345524) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916691) (lf 765688905285599240) (lf 14295916691) (lf 14295916691)) (lf 3326223)) (node (node (lf 385055) (lf 774704901304713244) (lf 385055) (lf 385055)) (node (lf 101717107957927) (lf 15033172026) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 15569829896) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 10256632912558071889926) (lf 85769960898588) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 14161584323) (lf 14227947604) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 7674755343157132083220) (lf 56631493189671) (lf 56631493189671)) (lf 1105931)) (node (node (lf 123158188490896) (lf 94566053478444) (lf 123158188490896) (lf 123158188490896)) (node (lf 59928820162629) (lf 1103473179177041956) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007253) (lf 999900283486847014) (lf 2007253) (lf 2007253)) (lf 119856096297018))) (node (node (node (lf 11074183301) (lf 109955995041816) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 119854821228596) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832804037) (lf 909808493555515400) (lf 14832804037) (lf 14832804037)) (lf 3227941)) (node (node (lf 5435957261) (lf 1026906483658752028) (lf 5435957261) (lf 5435957261)) (node (lf 34638576050203) (lf 954868682172563520) (lf 34638576050203) (lf 34638576050203)) (node (lf 1827023) (lf 7453151215494289850380) (lf 1827023) (lf 1827023)) (lf 3490139)) (node (node (lf 981871590655615114) (lf 8053489704) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111747322053) (lf 15301689444) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638249672) (lf 936849887629803542) (lf 15638249672) (lf 15638249672)) (lf 85770967089180)) (node (node (lf 1351717) (lf 7822338316140471222316) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 1103492970520854566) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105565) (lf 1044949474168406058) (lf 2105565) (lf 2105565)) (lf 109960223457352))) (node (node (node (lf 79791760605864921497911300) (lf 1026926274868150296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468967) (lf 112162400469046) (lf 7449468967) (lf 7449468967)) (node (lf 51133398278171) (lf 101166075904008) (lf 51133398278171) (lf 51133398278171)) (lf 3391797)) (node (node (lf 5570224147) (lf 85769960505372) (lf 5570224147) (lf 5570224147)) (node (lf 12819292319) (lf 109959216709704) (lf 12819292319) (lf 12819292319)) (node (lf 2105569) (lf 828759097855049740) (lf 2105569) (lf 2105569)) (lf 3457387)) (node (node (lf 14832345237) (lf 105561169854504) (lf 14832345237) (lf 14832345237)) (node (lf 12027628456416746422278) (lf 134701985955848) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15906676941) (lf 936849887898239002) (lf 15906676941) (lf 15906676941)) (lf 9329000488)) (node (node (lf 1368103) (lf 125355869110316) (lf 1368103) (lf 1368103)) (node (lf 14027448523) (lf 134703329247300) (lf 14027448523) (lf 14027448523)) (node (lf 2105537) (lf 909834889216999492) (lf 2105537) (lf 2105537)) (lf 14228217940)))) (node (node (node (node (lf 1138821) (lf 1106026) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 8053538868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1008921229322191048) (lf 1103496271471706186) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3293449)) (node (node (lf 95118293049477) (lf 774704900767809564) (lf 95118293049477) (lf 95118293049477)) (node (lf 100067571941522) (lf 981896874993221690) (lf 100067571941522) (lf 100067571941522)) (node (lf 6241820701) (lf 114361557975048) (lf 6241820701) (lf 6241820701)) (lf 3178821)) (node (node (lf 117108525670533) (lf 954848890963263516) (lf 117108525670533) (lf 117108525670533)) (node (lf 141300197695665) (lf 13691191372) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108474425509) (lf 792714902975676436) (lf 128108474425509) (lf 128108474425509)) (lf 3416479)) (node (node (lf 12953313437) (lf 125351439925288) (lf 12953313437) (lf 12953313437)) (node (lf 120410416455883) (lf 134700107087892) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007267) (lf 1044949473765752868) (lf 2007267) (lf 2007267)) (lf 900819990092513334))) (node (node (node (lf 1409359877) (lf 3489988632) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786292772) (lf 112157300195380) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 882782497342062600) (lf 14698569923) (lf 14698569923)) (lf 3227927)) (node (node (lf 1187975) (lf 8043555121041219354652) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 15435874362) (lf 101717107859607) (lf 101717107859607)) (node (lf 1576312102422429726) (lf 127557308121096) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3211601)) (node (node (lf 819742003734659206) (lf 954857684640038952) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1017928978064244931) (lf 123159932829786) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131407277777123) (lf 828747003898052630) (lf 131407277777123) (lf 131407277777123)) (lf 9060122648)) (node (node (lf 6644080675) (lf 819749698234925100) (lf 6644080675) (lf 6644080675)) (node (lf 114912724082829) (lf 1103489671851704356) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161204) (lf 882796791127900198) (lf 206716307161204) (lf 206716307161204)) (lf 1138746))) (node (node (node (lf 73735) (lf 123151745187864) (lf 73735) (lf 73735)) (node (lf 8707655931444491223180) (lf 15301640244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1827027) (lf 1071938082556772360) (lf 1827027) (lf 1827027)) (lf 3260711)) (node (node (lf 1187981) (lf 7527091322972686172188) (lf 1187981) (lf 1187981)) (node (lf 11585104749883086422042) (lf 125357211287616) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556818524) (lf 8781316788803793485836) (lf 193520556818524) (lf 193520556818524)) (lf 3408225)) (node (node (lf 15944730714125) (lf 1035927976698888232) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571875973) (lf 983146) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176133265261609034) (lf 882787995034877974) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 954848892238331932)) (node (node (lf 55528357437477) (lf 918828889097732140) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854109071898083468) (lf 1103478677137915946) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007229) (lf 127555698294832) (lf 2007229) (lf 2007229)) (lf 1026932874287022156))) (node (node (node (lf 221195) (lf 109959216431128) (lf 221195) (lf 221195)) (node (lf 91880723694654925561987088) (lf 116560447045686) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245001371) (lf 101166210138120) (lf 122610245001371) (lf 122610245001371)) (lf 3522869)) (node (node (lf 14161191059) (lf 864776898415689756) (lf 14161191059) (lf 14161191059)) (node (lf 21475369022) (lf 8412670172889455689804) (lf 21475369022) (lf 21475369022)) (node (lf 7181475939) (lf 936849886958714892) (lf 7181475939) (lf 7181475939)) (lf 3342703)) (node (node (lf 8117414155484147122316) (lf 1008918473160097832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736546106338197510) (lf 134704133701640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 828753601907441700) (lf 1957999) (lf 1957999)) (lf 9329115176)) (node (node (lf 88858040197222780681601030) (lf 11543707692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714443) (lf 134705074077790) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 122058139484230) (lf 3195139) (lf 3195139)) (lf 14630838362))))) (node (node (node (node (node (lf 286725) (lf 1035951068658057312) (lf 286725) (lf 286725)) (node (lf 100066766635142) (lf 1026920777309929524) (lf 100066766635142) (lf 100066766635142)) (node (lf 53331750395977) (lf 1103496270666399806) (lf 53331750395977) (lf 53331750395977)) (node (lf 3285391) (lf 127558248497246) (lf 3285391) (lf 3285391))) (node (node (lf 1400971) (lf 14227767320) (lf 1400971) (lf 1400971)) (node (lf 106114751766673) (lf 123157516910646) (lf 106114751766673) (lf 106114751766673)) (node (lf 990912328639266970) (lf 101166478606344) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473723)) (node (node (lf 14161240211) (lf 8412634117704157593628) (lf 14161240211) (lf 14161240211)) (node (lf 12953575613) (lf 8412697194487219961932) (lf 12953575613) (lf 12953575613)) (node (lf 15504007363) (lf 675621312663830548) (lf 15504007363) (lf 15504007363)) (lf 3375481)) (node (node (lf 4228112407) (lf 981901273039798312) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 1103473177566429196) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007735) (lf 1044928583044513828) (lf 1007735) (lf 1007735)) (lf 109960223064116))) (node (node (node (lf 1335431) (lf 1138808) (lf 1335431) (lf 1335431)) (node (lf 94569476931722) (lf 1008911876090232884) (lf 94569476931722) (lf 94569476931722)) (node (lf 1008921229187940496) (lf 134705745477726) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3293453)) (node (node (lf 7526974222789667537028) (lf 954848888546983964) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 116555346772026) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 107756837699592) (lf 14832853149) (lf 14832853149)) (lf 3211591)) (node (node (lf 954848892909928580) (lf 981870488727535644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 981901275053113428) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 882786895523250196) (lf 130307497435301) (lf 130307497435301)) (lf 3383707)) (node (node (lf 15101075613) (lf 819749693805723692) (lf 15101075613) (lf 15101075613)) (node (lf 981897982089117834) (lf 1103473178237517846) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 7674638259462424887334) (lf 1728691) (lf 1728691)) (lf 1008906381418037302))) (node (node (node (lf 4630618117) (lf 327704) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 1026937269984591924) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308438262509879316) (lf 675621309442588680) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3490073)) (node (node (lf 1302663) (lf 819740897712701468) (lf 1302663) (lf 1302663)) (node (lf 828762948696850582) (lf 7822338327135587500096) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101321423) (lf 6124985642184786214924) (lf 15101321423) (lf 15101321423)) (lf 3391829)) (node (node (lf 85231410240267290920763402) (lf 3892740136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 14630600794) (lf 55531042086981) (lf 55531042086981)) (node (lf 127558852821158) (lf 747680006213517334) (lf 127558852821158) (lf 127558852821158)) (lf 116557292929048)) (node (node (lf 15235063971) (lf 94566053527596) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301381) (lf 1103512761596231716) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007707) (lf 127554489466918) (lf 1007707) (lf 1007707)) (lf 12886007872))) (node (node (node (lf 1368199) (lf 12214255640) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 1026920777309962294) (lf 3288719399) (lf 3288719399)) (node (lf 1843413) (lf 882787994900283400) (lf 1843413) (lf 1843413)) (lf 3391789)) (node (node (lf 14027202705) (lf 100066027552796) (lf 14027202705) (lf 14027202705)) (node (lf 1564735) (lf 112163608428616) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 828747003226963980) (lf 15101321425) (lf 15101321425)) (lf 3391845)) (node (node (lf 10537361549) (lf 475176) (lf 10537361549) (lf 10537361549)) (node (lf 8412670172896167502018) (lf 81371712356360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 999881586957139990) (lf 1941613) (lf 1941613)) (lf 9060122664)) (node (node (lf 125905692565637) (lf 954857686116761644) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 1103489672657010736) (lf 7449747535) (lf 7449747535)) (node (lf 17248805055) (lf 999895880608301104) (lf 17248805055) (lf 17248805055)) (lf 112159246712908)))) (node (node (node (node (lf 286731) (lf 123154362990688) (lf 286731) (lf 286731)) (node (lf 1035927981061849222) (lf 112155286782004) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396644407632502292496) (lf 1103496271069052996) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3350935) (lf 936856480001867844) (lf 3350935) (lf 3350935))) (node (node (lf 80999653353768227677749252) (lf 1026943867054456856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12886352016) (lf 126456051843126) (lf 12886352016) (lf 12886352016)) (node (lf 6241869909) (lf 96761721257992) (lf 6241869909) (lf 6241869909)) (lf 3277119)) (node (node (lf 29139004497941) (lf 918820093944234012) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953575601) (lf 1008918473831350348) (lf 12953575601) (lf 12953575601)) (node (lf 55531981545509) (lf 738671707447132180) (lf 55531981545509) (lf 55531981545509)) (lf 3473785)) (node (node (lf 1302679) (lf 1008926169741606952) (lf 1302679) (lf 1302679)) (node (lf 15638012101) (lf 134699570216972) (lf 15638012101) (lf 15638012101)) (node (lf 1007715) (lf 1044931881579446308) (lf 1007715) (lf 1007715)) (lf 125353654517812))) (node (node (node (lf 1597579) (lf 954848888546885656) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 918844280247222324) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 693631310173929480) (lf 1745107) (lf 1745107)) (lf 3244303)) (node (node (lf 253969) (lf 85769020833820) (lf 253969) (lf 253969)) (node (lf 11437512784544503578662) (lf 1026940568519524410) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804045) (lf 127556502716424) (lf 14832804045) (lf 14832804045)) (lf 3342663)) (node (node (lf 30238650343447) (lf 1026906484061798428) (lf 30238650343447) (lf 30238650343447)) (node (lf 5570617411) (lf 1026937270387376212) (lf 5570617411) (lf 5570617411)) (node (lf 9003074083391570215076) (lf 936830091722801172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 100064618266635)) (node (node (lf 123158188507292) (lf 1008900880973856812) (lf 123158188507292) (lf 123158188507292)) (node (lf 59928551710789) (lf 1103496267982045206) (lf 59928551710789) (lf 59928551710789)) (node (lf 958549) (lf 101166210400294) (lf 958549) (lf 958549)) (lf 12214951990))) (node (node (node (lf 10000375941) (lf 100059182432280) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 1026940568519524404) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916693) (lf 855765297221763080) (lf 14295916693) (lf 14295916693)) (lf 3293467)) (node (node (lf 1187857) (lf 954848888547082268) (lf 1187857) (lf 1187857)) (node (lf 1515702) (lf 8043735284817523802176) (lf 1515702) (lf 1515702)) (node (lf 14967070879) (lf 7010429357724455305228) (lf 14967070879) (lf 14967070879)) (lf 3539285)) (node (node (lf 120407060603027) (lf 123151745187880) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747289283) (lf 15033253984) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638249700) (lf 792716002487304214) (lf 15638249700) (lf 15638249700)) (lf 126452897726488)) (node (node (lf 12013887651) (lf 105564659515436) (lf 12013887651) (lf 12013887651)) (node (lf 121509793800333) (lf 1103486373450989606) (lf 121509793800333) (lf 121509793800333)) (node (lf 1711434936395595868) (lf 936849888971980842) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 918844284475113544))) (node (node (node (lf 40134926082057) (lf 475160) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243499) (lf 8043699250522946633782) (lf 4228243499) (lf 4228243499)) (node (lf 15034122440) (lf 84667093172232) (lf 15034122440) (lf 15034122440)) (lf 3244337)) (node (node (lf 5570207763) (lf 1008892084880883740) (lf 5570207763) (lf 5570207763)) (node (lf 11732412989545260630046) (lf 981894677983346760) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843421) (lf 747674508655378444) (lf 1843421) (lf 1843421)) (lf 3457383)) (node (node (lf 121506572230797) (lf 954868679756480552) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670172895966150788) (lf 134701180551176) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693645) (lf 828753601236353050) (lf 7315693645) (lf 7315693645)) (lf 112159246352424)) (node (node (lf 125355399856260) (lf 8412724198492798189612) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 134705745100848) (lf 6375989319) (lf 6375989319)) (node (lf 17181687998) (lf 936853188446388286) (lf 17181687998) (lf 17181687998)) (lf 116557293109332)))) (node (node (node (node (lf 548899) (lf 125353386246244) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 125351036928052) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085556937) (lf 134704133701702) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211529) (lf 127557308121158) (lf 3211529) (lf 3211529))) (node (node (lf 95118293082253) (lf 868376) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 12885426234) (lf 3959873587) (lf 3959873587)) (node (lf 6510321741) (lf 107764488110088) (lf 6510321741) (lf 6510321741)) (lf 3440961)) (node (node (lf 83417800140907063963435012) (lf 8486457122796149047324) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953559225) (lf 126457528238156) (lf 12953559225) (lf 12953559225)) (node (lf 13134604257418382180388) (lf 7674593213570546450452) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3219847)) (node (node (lf 12819095707) (lf 1026943867054456872) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 1103464382010146836) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 882795691616272420) (lf 811059) (lf 811059)) (lf 1138740))) (node (node (node (lf 7158066364012550996100) (lf 10469212184) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 981896874993221684) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794259) (lf 792710503452475400) (lf 1794259) (lf 1794259)) (lf 3195157)) (node (node (lf 647199) (lf 6715389547731715719196) (lf 647199) (lf 647199)) (node (lf 101717107957911) (lf 123153356161082) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034719) (lf 936859778536783880) (lf 53332690034719) (lf 53332690034719)) (lf 3260747)) (node (node (lf 10256632915856606773254) (lf 10469965852) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235326147) (lf 14228062292) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 8191291198819703324692) (lf 61029808136231) (lf 61029808136231)) (lf 85770966892568)) (node (node (lf 1335331) (lf 7822239236948668891180) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 1103478676735262756) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 127555698212902) (lf 8121147495) (lf 8121147495)) (lf 9329000506))) (node (node (node (lf 13221666949) (lf 112155286732824) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 1026943867054456884) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832803989) (lf 936830091722391560) (lf 14832803989) (lf 14832803989)) (lf 3162407)) (node (node (lf 3288473609) (lf 10469408796) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957909034) (lf 119859653066816) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826975) (lf 7674512144379207122956) (lf 1826975) (lf 1826975)) (lf 3277151)) (node (node (lf 981870491076804746) (lf 918834384642424872) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125907840344261) (lf 15301804132) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638233288) (lf 999900282413105174) (lf 15638233288) (lf 15638233288)) (lf 85771235524636)) (node (node (lf 29139809902627) (lf 8043699245025388494892) (lf 29139809902627) (lf 29139809902627)) (node (lf 8707800064226900869260) (lf 1103496269055787046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2105533) (lf 882806693846089776) (lf 2105533) (lf 2105533)) (lf 954875280248963148))) (node (node (node (lf 79791760605869319544422404) (lf 105560230330392) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7449600047) (lf 8043735279319965663286) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 882795691481792520) (lf 52232909840411) (lf 52232909840411)) (lf 3424565)) (node (node (lf 10134659219) (lf 7822284264148849655836) (lf 10134659219) (lf 10134659219)) (node (lf 105565935550622) (lf 13422755912) (lf 105565935550622) (lf 105565935550622)) (node (lf 17248821457) (lf 1044931879968833548) (lf 17248821457) (lf 17248821457)) (lf 3244399)) (node (node (lf 12684861581) (lf 13422362664) (lf 12684861581) (lf 12684861581)) (node (lf 98531217785703672605851654) (lf 16443179016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 999900282681540634) (lf 15906676909) (lf 15906676909)) (lf 1105960)) (node (node (lf 56628540153895) (lf 1026915281094344748) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966989007) (lf 16443179078) (lf 14966989007) (lf 14966989007)) (node (lf 17248821441) (lf 936856486981271620) (lf 17248821441) (lf 17248821441)) (lf 116557293224020)))) (node (node (node (node (lf 1204357) (lf 1138794) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 900825483422728244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8265082710607389065360) (lf 134705745313866) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3326217)) (node (node (lf 112710479093893) (lf 85765396955164) (lf 112710479093893) (lf 112710479093893)) (node (lf 1387172460461703204) (lf 1008918473160097850) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241755165) (lf 122058139484168) (lf 6241755165) (lf 6241755165)) (lf 3195205)) (node (node (lf 85771907383428) (lf 8265123215508996046876) (lf 85771907383428) (lf 85771907383428)) (node (lf 17248559289) (lf 8265123246295321624660) (lf 17248559289) (lf 17248559289)) (node (lf 125909316706469) (lf 7674638249566820237332) (lf 125909316706469) (lf 125909316706469)) (lf 3441021)) (node (node (lf 15100797085) (lf 15301640232) (lf 15100797085) (lf 15100797085)) (node (lf 8043708269824413548682) (lf 936830094205911060) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007251) (lf 1071984265669754916) (lf 2007251) (lf 2007251)) (lf 954863185621057590))) (node (node (node (lf 2483101701) (lf 3892641816) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 13690830900) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 76970511663112) (lf 14698569875) (lf 14698569875)) (lf 3277079)) (node (node (lf 1302673) (lf 8264916049926136627228) (lf 1302673) (lf 1302673)) (node (lf 105015642841239) (lf 868410) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321435) (lf 130857453862920) (lf 15101321435) (lf 15101321435)) (lf 3244369)) (node (node (lf 13745439023113) (lf 1008900880973791272) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 1008926171352268890) (lf 1613893) (lf 1613893)) (node (lf 128108608643239) (lf 693636810684973078) (lf 128108608643239) (lf 128108608643239)) (lf 9328558104)) (node (node (lf 2886000675) (lf 1008900880973905964) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849541) (lf 134701180829732) (lf 121509793849541) (lf 121509793849541)) (node (lf 206716307161204) (lf 7674728331454972461094) (lf 206716307161204) (lf 206716307161204)) (lf 9060679738))) (node (node (node (lf 188423) (lf 125351036878872) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 125352379449396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728663) (lf 738672804676943880) (lf 1728663) (lf 1728663)) (lf 3309863)) (node (node (lf 11879456909) (lf 7822239228152575868956) (lf 11879456909) (lf 11879456909)) (node (lf 12953559213) (lf 126456722931776) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 7231799293808627335180) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440993)) (node (node (lf 1279072873654468628) (lf 12214255656) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125908377247941) (lf 16443572347) (lf 125908377247941) (lf 125908377247941)) (node (lf 109412288176133265261609002) (lf 7453367393773962166294) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 981870490002604060)) (node (node (lf 55528894308389) (lf 112161729380396) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695823) (lf 134705745051690) (lf 1695823) (lf 1695823)) (node (lf 1941725) (lf 855780690921766960) (lf 1941725) (lf 1941725)) (lf 1026932874555457612))) (node (node (node (lf 352267) (lf 13690830872) (lf 352267) (lf 352267)) (node (lf 11215841098488869093392) (lf 8265123229802647207990) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120410684874907) (lf 882796790993436680) (lf 120410684874907) (lf 120410684874907)) (lf 3359031)) (node (node (lf 10403111059) (lf 109961632350236) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028272) (lf 8486457149184428113996) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 127555697999884) (lf 7181492323) (lf 7181492323)) (lf 3482023)) (node (node (lf 1302559) (lf 1026932871938015272) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 16443572232) (lf 1646665) (lf 1646665)) (node (lf 61030076833839) (lf 747687702794911780) (lf 61030076833839) (lf 61030076833839)) (lf 11543830572)) (node (node (lf 88859811084653856798556166) (lf 100059450884148) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040845519) (lf 16443572408) (lf 16040845519) (lf 16040845519)) (node (lf 3219847) (lf 15570763846) (lf 3219847) (lf 3219847)) (lf 14630871130))))) (node (node (node (node (node (lf 548869) (lf 123154362876000) (lf 548869) (lf 548869)) (node (lf 126455045701766) (lf 12214255668) (lf 126455045701766) (lf 126455045701766)) (node (lf 53331750363153) (lf 134705745215550) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293443) (lf 130857454469230) (lf 3293443) (lf 3293443))) (node (node (lf 1663115) (lf 116556286296088) (lf 1663115) (lf 1663115)) (node (lf 105564995944592) (lf 8486529194683838267446) (lf 105564995944592) (lf 105564995944592)) (node (lf 999919527894007962) (lf 882798990016725000) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506491)) (node (node (lf 7748434236364146507923) (lf 8486421093999130017820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691389105) (lf 981896876067078220) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 7674521155976508391444) (lf 15504007331) (lf 15504007331)) (lf 3408249)) (node (node (lf 6375596055) (lf 1008922871206674472) (lf 6375596055) (lf 6375596055)) (node (lf 1477224663142137864) (lf 1103478675124649996) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 974947) (lf 828759099465662500) (lf 974947) (lf 974947)) (lf 116557292929076))) (node (node (node (lf 1597575) (lf 85765396856856) (lf 1597575) (lf 1597575)) (node (lf 11476942986) (lf 1026926274868150324) (lf 11476942986) (lf 11476942986)) (node (lf 1728595) (lf 134706148212846) (lf 1728595) (lf 1728595)) (lf 3326221)) (node (node (lf 7527046280383705464964) (lf 981870486713860124) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 30239992635415) (lf 14227767354) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305045) (lf 909834881834975240) (lf 15101305045) (lf 15101305045)) (lf 3227975)) (node (node (lf 116558702747780) (lf 8412724189696705167388) (lf 116558702747780) (lf 116558702747780)) (node (lf 5033730115) (lf 8412724220483030745172) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229124) (lf 7453367392674450538516) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 9059893259)) (node (node (lf 15101075601) (lf 864785690750517292) (lf 15101075601) (lf 15101075601)) (node (lf 1679437) (lf 1103478675795738646) (lf 1679437) (lf 1679437)) (node (lf 134155586912434) (lf 1044931881713664038) (lf 134155586912434) (lf 134155586912434)) (lf 1026920779927552054))) (node (node (node (lf 2483200005) (lf 94561490010136) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 14227767348) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726246480931749908) (lf 747678904554258440) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162395)) (node (node (lf 1695879) (lf 85765799706652) (lf 1695879) (lf 1695879)) (node (lf 855785096552431766) (lf 8043699256020504772672) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15101321375) (lf 6272559594774731063308) (lf 15101321375) (lf 15101321375)) (lf 3424597)) (node (node (lf 85232590831888008332066826) (lf 105557411659816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 14630715482) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130857387704486) (lf 7674593214670058078230) (lf 130857387704486) (lf 130857387704486)) (lf 116557561364504)) (node (node (lf 11476983971) (lf 7527136367765052981292) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323589) (lf 1103475378334548006) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007675) (lf 1044949473899970598) (lf 1007675) (lf 1007675)) (lf 12886040640))) (node (node (node (lf 40133852209157) (lf 116553870163992) (lf 40133852209157) (lf 40133852209157)) (node (lf 4228259887) (lf 12214288438) (lf 4228259887) (lf 4228259887)) (node (lf 1745097) (lf 82468069883912) (lf 1745097) (lf 1745097)) (lf 3457325)) (node (node (lf 1204243) (lf 918820090991296540) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 918844283200045128) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843423) (lf 7674584201973245181964) (lf 1843423) (lf 1843423)) (lf 3424613)) (node (node (lf 12684861595) (lf 8053538856) (lf 12684861595) (lf 12684861595)) (node (lf 7822338331541218279556) (lf 134700106678280) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742821) (lf 127553415725078) (lf 7315742821) (lf 7315742821)) (lf 100059182333963)) (node (node (lf 94569074278532) (lf 116559775957036) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 134701986136112) (lf 5302214727) (lf 5302214727)) (node (lf 16040845503) (lf 127555160555568) (lf 16040845503) (lf 16040845503)) (lf 981901276059746388)))) (node (node (node (node (lf 548875) (lf 125353654567012) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 116553870164020) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396644407632502259728) (lf 1103503967650562116) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3449251) (lf 127556502732868) (lf 3449251) (lf 3449251))) (node (node (lf 81000833945388945089052676) (lf 15033171992) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 12214681654) (lf 1466419) (lf 1466419)) (node (lf 6241869901) (lf 936845484885409800) (lf 6241869901) (lf 6241869901)) (lf 3309887)) (node (node (lf 46731190542357) (lf 8043735265026314502172) (lf 46731190542357) (lf 46731190542357)) (node (lf 141300197744817) (lf 123158993305676) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604257418382426180) (lf 7674584206371291693076) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3506553)) (node (node (lf 1564831) (lf 119853881704488) (lf 1564831) (lf 1564831)) (node (lf 15638077641) (lf 936825696159399948) (lf 15638077641) (lf 15638077641)) (node (lf 1007699) (lf 101166076182564) (lf 1007699) (lf 1007699)) (lf 425991))) (node (node (node (lf 1335443) (lf 981870486713761816) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 1008916274136809524) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 738667307118723080) (lf 14698586323) (lf 14698586323)) (lf 3260687)) (node (node (lf 647185) (lf 10469310492) (lf 647185) (lf 647185)) (node (lf 11437512784544503578646) (lf 14630469690) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 114354578571272) (lf 14832803997) (lf 14832803997)) (lf 3457353)) (node (node (lf 84022336846697872777953286) (lf 125354795368476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6644359235) (lf 125358553464916) (lf 6644359235) (lf 6644359235)) (node (lf 9003074085041038983332) (lf 999880487445512212) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 112159246352395)) (node (node (lf 1008911880251736208) (lf 94565113954348) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 42336231399437) (lf 134705744887830) (lf 42336231399437) (lf 42336231399437)) (node (lf 958517) (lf 909828290939273254) (lf 958517) (lf 958517)) (lf 112159514787898))) (node (node (node (lf 11074117765) (lf 3892740120) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511117) (lf 119853881704500) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510330785989) (lf 882786895388639240) (lf 121510330785989) (lf 121510330785989)) (lf 3391773)) (node (node (lf 1140957193) (lf 981870486713958428) (lf 1140957193) (lf 1140957193)) (node (lf 12886417590) (lf 8412670166292385923136) (lf 12886417590) (lf 12886417590)) (node (lf 14967070927) (lf 7231790286609372577804) (lf 14967070927) (lf 14967070927)) (lf 3359067)) (node (node (lf 711654513434574986) (lf 125351036878888) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840311491) (lf 123153356243040) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108541542600) (lf 7674638250666331865110) (lf 128108541542600) (lf 128108541542600)) (lf 1105944)) (node (node (lf 15235113123) (lf 864785694508711980) (lf 15235113123) (lf 15235113123)) (node (lf 130305886822541) (lf 1103489671985922086) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105589) (lf 127555698245674) (lf 2105589) (lf 2105589)) (lf 1026930675263766600))) (node (node (node (lf 79790579942186610048679940) (lf 8053538840) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468971) (lf 8265060179407863906358) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 999883785980035080) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 1812127763) (lf 85769020981276) (lf 1812127763) (lf 1812127763)) (node (lf 12953575607) (lf 125357748158536) (lf 12953575607) (lf 12953575607)) (node (lf 15101305041) (lf 828755799320117260) (lf 15101305041) (lf 15101305041)) (lf 3359083)) (node (node (lf 10537312397) (lf 1026926274868150312) (lf 10537312397) (lf 10537312397)) (node (lf 8412670172896167501956) (lf 134701314785288) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7315693613) (lf 828755800259641370) (lf 7315693613) (lf 7315693613)) (lf 116557292929064)) (node (node (lf 1026915284114751620) (lf 123156845821996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 1103512762401538096) (lf 7449731143) (lf 7449731143)) (node (lf 15973728446) (lf 127556101013566) (lf 15973728446) (lf 15973728446)) (lf 116557561544788)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166194790) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 7114014772) (lf 1400875) (lf 1400875)) (node (lf 114912724066449) (lf 16443572294) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227913) (lf 127558247759942) (lf 3227913) (lf 3227913))) (node (node (lf 112710479126669) (lf 8053932056) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388643) (lf 105561169854522) (lf 12282388643) (lf 12282388643)) (node (lf 6510321693) (lf 12348604424) (lf 6510321693) (lf 6510321693)) (lf 3522881)) (node (node (lf 83418980732527781374738436) (lf 954848890023739420) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559217) (lf 13691076684) (lf 12953559217) (lf 12953559217)) (node (lf 130307766132963) (lf 828755799856988180) (lf 130307766132963) (lf 130307766132963)) (lf 3375485)) (node (node (lf 14966579355) (lf 15033172008) (lf 14966579355) (lf 14966579355)) (node (lf 99739700883462732043010058) (lf 1103473178103300116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 7674728330355460833316) (lf 679987) (lf 679987)) (lf 9060679732))) (node (node (node (lf 1089541) (lf 85769960259608) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 1008918473160097844) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728707) (lf 101164465094664) (lf 1728707) (lf 1728707)) (lf 3162391)) (node (node (lf 81605370723245044590002182) (lf 774704901707366428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 125351439925306) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913153249393756454942) (lf 127556905418760) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457357)) (node (node (lf 12282159251) (lf 94561490010152) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 8412724223781565628506) (lf 14161633475) (lf 14161633475)) (node (lf 65427854647335) (lf 1044949472692011028) (lf 65427854647335) (lf 65427854647335)) (lf 85771235328024)) (node (node (lf 2617548835) (lf 8264961094718503436332) (lf 2617548835) (lf 2617548835)) (node (lf 100344827939107644646129676) (lf 134702523777060) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147447) (lf 1071957877524906022) (lf 8121147447) (lf 8121147447)) (lf 1105978))) (node (node (node (lf 13221798021) (lf 116553870114840) (lf 13221798021) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 15033172020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295802005) (lf 999880487445102600) (lf 14295802005) (lf 14295802005)) (lf 3211559)) (node (node (lf 5435957257) (lf 85769960456220) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957909018) (lf 981890279936835648) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 8191020978444014092300) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 981871590588432522) (lf 954863182198259752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 112713432342661) (lf 15435907174) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930564976683) (lf 127555698081814) (lf 59930564976683) (lf 59930564976683)) (lf 819740903416971292)) (node (node (lf 55528894275619) (lf 8265060173910305767468) (lf 55528894275619) (lf 55528894275619)) (node (lf 8707854109071898132620) (lf 1103503965637296166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007277) (lf 101166881488944) (lf 2007277) (lf 2007277)) (lf 981896878281670732))) (node (node (node (lf 79791760605869320014209030) (lf 12885426200) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1450033) (lf 8265096208204882935862) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961290) (lf 936838887815544840) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3473717)) (node (node (lf 10403094675) (lf 8043645193033766928412) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 8043735291414593568844) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 882806691430170636) (lf 1859683) (lf 1859683)) (lf 3285391)) (node (node (lf 14832345229) (lf 954875276826345512) (lf 14832345229) (lf 14832345229)) (node (lf 12027736542807803314182) (lf 134703328296968) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906480301) (lf 127555698114586) (lf 15906480301) (lf 15906480301)) (lf 1138728)) (node (node (lf 56628540137507) (lf 126455380754476) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040730831) (lf 114361558278224) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 127556503666756) (lf 3162371) (lf 3162371)) (lf 1008926172627337306)))) (node (node (node (node (lf 1335429) (lf 9329115242) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 918839882200645684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 941365585509941392) (lf 1103512764146368586) (lf 941365585509941392) (lf 941365585509941392)) (lf 3178765)) (node (node (lf 112711552835717) (lf 819740897712603164) (lf 112711552835717) (lf 112711552835717)) (node (lf 1387172460461703188) (lf 13690830906) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305051) (lf 15570763784) (lf 15101305051) (lf 15101305051)) (lf 3227973)) (node (node (lf 954848892909928580) (lf 8412697168098940895260) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17248559281) (lf 8412697198885266473044) (lf 17248559281) (lf 17248559281)) (node (lf 130307766132933) (lf 101165002440724) (lf 130307766132933) (lf 130307766132933)) (lf 3473789)) (node (node (lf 15101075615) (lf 125352379449384) (lf 15101075615) (lf 15101075615)) (node (lf 927853687049044106) (lf 936830094608564244) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 828755801064947750) (lf 2007219) (lf 2007219)) (lf 954863185889493046))) (node (node (node (lf 4630585349) (lf 116553870016536) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 112158239719476) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 909804095508938760) (lf 1744981) (lf 1744981)) (lf 3293463)) (node (node (lf 1695889) (lf 8412490002516081475612) (lf 1695889) (lf 1695889)) (node (lf 105015642742935) (lf 8053932090) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195727) (lf 5534689831825006821388) (lf 123710025195727) (lf 123710025195727)) (lf 3342673)) (node (node (lf 153933305774088) (lf 94565113888808) (lf 153933305774088) (lf 153933305774088)) (node (lf 46734412161093) (lf 1026940568922259546) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 738672806958759958) (lf 131407277777063) (lf 131407277777063)) (lf 100064886702104)) (node (node (lf 11208532131) (lf 1026915279751823404) (lf 11208532131) (lf 11208532131)) (node (lf 130305886871749) (lf 1103492970386636836) (lf 130305886871749) (lf 130305886871749)) (node (lf 206716307161204) (lf 909818389160575014) (lf 206716307161204) (lf 206716307161204)) (lf 9329115194))) (node (node (node (lf 319495) (lf 7113965592) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 15435874356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1826967) (lf 747680004065902600) (lf 1826967) (lf 1826967)) (lf 3326247)) (node (node (lf 14026940557) (lf 8043600157037493141532) (lf 14026940557) (lf 14026940557)) (node (lf 12953559197) (lf 12885770304) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818512) (lf 675616914617319436) (lf 193520556818512) (lf 193520556818512)) (lf 3490145)) (node (node (lf 1279072873654468620) (lf 116553870164008) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111747289221) (lf 76973665779720) (lf 117111747289221) (lf 117111747289221)) (node (lf 109412288176133265261412394) (lf 7674728322658879438870) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 85771235967004)) (node (node (lf 55528894341157) (lf 918828890037256236) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 101166881873968) (lf 5436465227) (lf 5436465227)) (node (lf 1941693) (lf 882802288686039088) (lf 1941693) (lf 1941693)) (lf 112159515033676))) (node (node (node (lf 614411) (lf 112158239719448) (lf 614411) (lf 614411)) (node (lf 11215908654132681342992) (lf 8412697182392592056374) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 999920078253867210) (lf 91264163037192) (lf 999920078253867210) (lf 999920078253867210)) (lf 3359035)) (node (node (lf 12013723795) (lf 7822338307344378200092) (lf 12013723795) (lf 12013723795)) (node (lf 21475369008) (lf 954875278302806092) (lf 21475369008) (lf 21475369008)) (node (lf 15504023779) (lf 882782497476739084) (lf 15504023779) (lf 15504023779)) (lf 3359091)) (node (node (lf 2080595991) (lf 112157300195368) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 134706147213320) (lf 44535120453701) (lf 44535120453701)) (node (lf 1648378493358686254) (lf 7674593222366639472676) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 11543863340)) (node (node (lf 88859811120685952419553286) (lf 918834384642424884) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1712209) (lf 134706147819630) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 936859785516154954) (lf 3227907) (lf 3227907)) (lf 119855828107354))))))
set_option maxRecDepth 524288 in
private def p24731 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14a62d88528840b0194102439f810e0e7a1d1c087074508260328208840f0194103420b80ca082a715c0851c55089604282248277018c09d40a581020292051c081014502a604080a88a4f16c4293452f8b6214ba295c5b10a5514b62d8852c88b316cc22c4151810605420a7c083029d05560418154844f0214113420d80ca0832793c5f10bc53a162b985e28c2f018c74242818c2e1c0c33682809e4b19dc333c6fd0ccd3a8e06a8ea29e470c742f1857303d5388e06d8081014a028c0d48e230aee0b7412c4e2381b6020405280a3035606a42bb82530bea388a75dc0631d753c862bb82589e3f064427381aa9e3b038c20f468f8dae1a3a78dc5d30bc20c8278cc61f0c8f1c4c3234f1780f2034411a804301193c5606e828c9e270774714462f837e07b205bc0b70c5e1bdc36a84b69e2318bc05b4f0f81ca3c361fa80ca8bff005c2ff86229e1719540484f0986561ad2783c6a30c253c1602d807f0c1a3ba2781c15903513c06077817f0c0118ae05b86b30c553a6674c80b69cf709ac73d46b38e2a1aca77fc08501950e8604383a09dfb03840654efb81c206aa1d2c08707493be61c284089de7060403d8ef29def02fc1454ef5855218fa779c0ef05521802778c3a708153b9677283a49ddf00e40484631816e18c436b86f90afd3bb605f828c9dd30f7c02d832b1dd13bae02d8ee987060dd2316c62d016d3b9e35c840a9dcb009c0654ee381b6032a316c62d1d5e01ca770c4f1084518ce31980b68bff1c0c2ff4edf88ae11b276eceaf0d7918a631480b68e0308a413e41f183e207f232ec71b0e021662312c6250cb93b6e029811c9d3b016c108803d00dd3a0e757866c8c7f016c31f86d70cba07ec00880051d0518fe02d861b0c7e3a7274cce9903fd1a3637b868c9db308a414345fd802e02dc2fe85fa8cc71b5c331423d838208f2174c18100f60ba234fc7030d3d3b5e0e0825c8d5b1a443564ed5860e0a32174c2e9028a1a3c36b864c8cab195405b4ed3809e0914768c1c103cd3b3e31580b68c0b0b4c05b860502893a3e0428e8e847b021411e82249d2306fc7484ecd9d5e188a10dc2d304353b2e03e821a9d9309e417f46818e361a02763c31905853b1618c82c09d871afc34886269d83198c312c6d70c493afe070828c91071c2434a46098c121afa419c833021a044448b48339106044c41945bd8b7a3af62e687070e361c6275dc18d027516fe2d48429091a16fa308c6110d951c2638587089d7318c405b46c58e361b1275bc5af05260a7a75ac293053939de06d8e769d670fdc0654e7d80c6066473e4eb185ee0a0232cc7030cb13abe38186169d47017c1098ea29d5b0a94300413180ba04c2300c05d0c0119fe392867e9d57038c27881b09d4700ec03746218e2a1882716c5990b9a38b437f46618e2a198274cce990cb13a5602f8ea28cab18a4389861e8c1b1ab4304c0b70c1a18ca2fcc6550cba17e430486130d563a52754c62d016d3a5674a80729d4f02dc1ba862d0d4f1c0c3534ea58cba1b5c3554ea3837a07f2750c16f03513a7e195837a9d3b01bc001812e8cd7023413d86210e2a19aa74dc08707e6032a74bce97016d18ee381863a9d331c0c3164e978c5e18f40974601816e18b4300863b026919be304866e9d2b001c1ba4e77810205bc73b46378e2618da749c1dd13613a4603282b70409192e37b864a9d1f071c1134e819d021952746c7130ca9192638a86489d1709741308e89810a070411346a38e261a8a35ac0b70c5a180435383728c0b19242fec7150c5500260a386490c9617f4302862b0d6a02dc004839682a7020c0a94e87816e18b4300863b02613a1607a813a9d0704bc03786371d031c4c30946358e2a18d2111c0850445390e0438e429cff182432e46f18e361bc273ec2b9027507c632e80b70c1218c20f4c1e9003e07c273dc1bd03f539e613d80b70cd21c4c3144e77809a028a73ac065037e0812739c457024539c603281bf040d39be010803303cd1c5e38b85cc82af020c0ab46718ce219fa0e4c1c90396169a2dfc4450d9616fc308c6110e1d39b624b84da812f025c1ed4e6b867a0f6a733c14302b9398e731867e8ce71c6c339460f8e12183c34a82f889bb173426e8e670e3139a60e0804f03d519f6392867c9ccf1c6c36d46718e4a19c2723c29f0ceb173472386748ca31944363c70b0d8d191630886449ccb1b0c367c7250d9d398e39287049cc3194472fc70b0ce9397601780310a11396e16f85e29cb312b42b9835d07a1109626c841b8e121c2c36e4243883602fc21242218382090c1104e5781f2047272ac0f502391a2e389868a9ca717cc728c2dd0bc5393e05f80c903553936354863d8dee18f2725c0c3018e00d2724c5cd0dce391e385871c9c8b070c0e285a69c870fe41d24e4187fa032a71fc4a907ad38f607a811e836712a41ed41ad836602f40d64e3b89d20fd42114e3981c213d618c828c89df13d427785e29c6f06440d481ab0bea138c2f14e35810e0cc41dc83f3073938ce2e682f90e321c6c3494e318aee1674717c4b105c2178a716c7250e2d38ae0e382209c5316a42de85111c4f1c1c372c71b0dc938962ce85771c4712a42f145c18b521702710c5a91c3f16dc2df4433886210cc01a4e1d8ad6268270dc5c7052a0b9c16a420d838e08322ddc5a90b75) (q (ReplayFast.packedGroup 6 0x402a3d4c56b0f51406621183d6a02f0a4c7235015810e020c809c4350909404601480c1027518463088444a01f02e41454fbd9f7a182a7e5cfcb088540362d485bb0e0e1b94358858d0a21402e38885baa013071c103500780a2029a16ac56b04321c5c33f82d4839b07340e785a6a00b01f41318eb88bef017c0db85f687d70fac195853506f5400e13881891d51078610881b703c140060ca814e9fff03840c780ca9ffb12a41df85e29ff703847fcc19101953fde6eb8deb1feb063c18682f48fb70c641848ddc8f9f389c2dd451389f6144a3e5c7cf0f960d0c3ed47cf868a0cfc3e74ff387560ea46674ff18b523fbe75e8e209fdb038c06d8cd49e1b0f841c18f0d06f13fae01c83ab011d3fa623a83969fcf014c0914fe58c3e023276ecedd08153f8e08181569fc31a4c17d4e8780ba3a1a7efc52303d93f7602b80349fb717c42f44fd98a0a169a7ebc28505ba15dc04c825c9fab065417a4fb989263ee426c4fd388ca11a41b34fd184a203740534fcf82e6178a1b7c0f7029d0486093801d02410d961b2802106dd3f3602883c106620d9a7e5c6cb0e313f2624584da9f4f159c7d345938d8a1b94287859308853f1e21784589f8b0d7422c4fc386ba14b27e0c4b309013efe36386828da31b447dec6c708893eee38385ba9f731b6c36e86c51f6f1c2422285890b753ed67d8829e9f67140c28080349f63162c2dd4faf886a12027d0c48d1f41068e44182fa833b068c0ce80ca9f5b0b9417d4fab85260b6a7d4c1c104493e9e03f807d1f453e9638485ba9f4713ec2b04fa1885211e27cfc05f0d561a9c73f8ea9001a07f27cec07f07d618a2771c0811dc53e6e00e81e69f3301440524f9785a60bb27cac3a1074a0cc40d94f9380a607b27c8c6210d493e3e1ba8f0d9e0e01ca726c19101c63c3237dc05d0df6393409a4f8d8b6207b27c5c03f07020dd478380709f1303f475d44c989923e1e21a847e9f0b064c07e814e9f0715dc1ec4f81830a0aa40974f7f886a127c25e847e9efb034c02283b501213dee0a78153020a11fa750c0e11eea3a82277c18d061a06c2127cf751cee05bc0268251049e06b409385b309dd3de618c8f649eef00f40394f7581c239dc0b7804d04a2029409384ad0b663daa7b9c4af0bc53dc635683728c0b01f413686049edf13c41214f6d82ee0a347b5c31f062e178a779c2511de53da6070830d050d3d9e32c81fa9ecb03941464f638c260f8c3144f6189d206c27afc6e71ebb00bc08e43138626178a7adc5f1098617b27acc039070a0ed40388f579d9a023a15cc61d0d7e103a0ccc199060e0ae27aac48b0c153d4e1868ebe9ea317cc2f54f4f895a178a0a2c2d3030205127a6c32506e53d2e0cc80631d653d2615e85a69e8f18d408b4f4585260b527a1c3b5011d3d06031819901953cfe72281ec9e7b04c431e86029e77036c0d4425384aa094c2f14f398cfe1c5a185c30b05a13cde29885529e6b0c2c2f14f3380660da2798c6290c66184c35680731e5f001c1b94ee78c523b9a796c4e5084517962f285e29e5714840f74f0b9c8a07ba782c0731d033a0473d42b985720bd277cc32506e93bce1e580a684b705fc077813084af096c2ef82569ddf013c06d825302ea028a775c02f03dd3b6e291836a866b1a5c17d4333866a0ccc2d34e9f809e09541e780a69d330c240c782f49c4717c426185e88e4b18dc098472384ca083c335c0d1008608d433547218cb618f409a471f81ea3b6a38ec04d02de388a38dc0ef0269002603f80088cd701e4335471580f23c2a0f8c05f03e11c4e02f8e988e170f9c78245f980c217e210dc07d04351c0e06b8ef88dff0fc425d46fd84e23bca37dc3e91d3d1be61f08eea8def01e477746e780a6079a039c05b00e501be02d806e80eb016c03a407180b601c203bc05b00ed158e2e185628abf170c2af45618b8615822aec5c30ab9156e2e1855a88ef171423b45138b56144a0a2c07b028907ee02f81fa812301e4048421d80fa08720a3c07b028d052603d814886ef01841bb437580c20dd2046c07901190e6603f839886e701841b9437b80c20dea1bcc06106f1080602f820083fb017c0fe41ff80be07fa09ac05d026904ce02e8132825f0174097439780fe0e5a047c079011d0a862d782a0853f16bc14f42a38b5e0a8a224c5ad0891111e2d68446888b16b4222429d8b5e0a7210fc07d043d0b562e382d488f3171423c42db8b8e0b6a16cc5c705b10b5e2e382d6888716b422145158b561452287c5ab0a1d14462d585108c871c2c32146e18e161b9a358c71b0dfd199638d86648c9f1c6c32746538e06194a314c7130c5117de38985f68d331c4c35846978d321a5a344c6990d1119ee34c867a8dbf1b8436f46d38dc21b4a365c6e10d951bce37e86f28ddb1bf437646b78dfa1ada357c6fd0d5d1ba637e86e88b331c942cc46ef8e4a1bba348c6910df51b6634886d88d7f1a4435f46a18d221a8236bc6d70df110ae37b842a8dab1bdc36a45fb8e2a17ea34ec7150d39173639185cc8e331c842e646ff8e321732360c71f0b99182e38e85cc8b331bfc2cc442b8d8210aa00bc60b002d181e30380168c07180c00b45fb8bf6005a2fbc5f7002d39ee02f8e7a9d6b16bc75a4e5780a6395a110c08504413ca60718e3a873b021c1ce40ab810202aa053c081014d) (ReplayFast.packedGroup 6 0x16247ad8e2309860b9416a83ad08ca2aec3dd87b7152a2a9c2c0819d11e221b424d810f05f611143638694875b339453342d58b6a0b545ab8f5b0b6e388c16a8a8f05e6158c3c382e50b1616242c285a90b022d14342893102860b5c34186870d121b1c36985cd08f20e4c2b2881b103a032c2c4846516660eb458b84191dc638fa1d6c3ad08851a167118581103620740ce42d59eb6388c2da85b705aa2a343d687ab0b02063c41882f485ab158c3c38e230af616a416a84a7095212ac3e388f885ab3d6c17982ef0b1616a42c282e50f0e0b542b18e230af616d434280bf07ee16041fd89f7168622040d48b15014215dc71f468588ca3d6c17982ef0b1616a42c282e50f0e0b542b18e230af6130c2f885890b061a143be801b005a02043bf87fd0fe622043f186f31f0615dc20a833d06d616c42f1844305c21b0c3b0867f20851df62f88f5b0986388c2b182f30b061a1423282ef0b1616a42c282e50f0e0b542bd877d11f21fec0ce87c68ff71f8444087fa91f32c8c4408b008f8f16a4711857b1c623d6c17285b50b6e162c2c48b31021e23e42228fbf0f8d38c6444888110f923e62d488f91fc12cc64918881121523e62c485850d8a1ac42228569021e242a3bec4f10de716242c286f31c7e0f4c2b28577067a1c643ab89e68de73b8c06d80630efa06a471884628d0b021c1d283a1004e141421b846301960af420c85a70bae3b8c7ca45638f0e3d6c711857b05ca130c2db858b0b1216142c385a9093e40547d78f7f08ca05040ca839307f60b5c34186850d121a0436386f30b9a1a4c2b288f905aa158c2b4821716620bbc27882fb0f8a2b444e68acb0196110c04c8e6a96630bd43d589b914e63f5c06548f9898616dc47c8adf19ca2a3a47ccfad1eb51e1e7118f5b05ca130c2da85b70b16161c2e5848908ca23e47d7814105ae1a1434086f30d260bec3c34add87f60ce41cf48f991f2123424887f30fe22cc448c8581033923e65a187fb16461ff42c0849b033a248a440c5850b0e0e542b486c10de6156a3e3cf5b09860b943e3888119ca2a04533849f1f5e050416b48819eb60b942618ad5093e3ebc0a082d715291f1e7ad8e2305ca22043e28add0f8e160454a82d70286067447c48819eb6388c26188808f0f3d6c71184c30f0e220667282f1151a1eb43d585811063069c06547878f0e3d6c711857b0f8a2b743e38a6b0b020bcc0658adf152a156c2ae83950726086456589cd0952106404c857707ad1e1e711857b1eb620c41778ad51efe1e1c56f48319c4615ec5408f7f151e1e1e1c9855a8eb31d643c388310222244a3c3c10d022622023acc85d11a6043c52247358e6a1d14089873a8ea71e1c3a981110eb11e1e087810d0f0d394603282070056032a716c7070dca143a70fc42d0b4d2ec62b68bb09adf17d472843438686345e27d850e99df16242c5903499cb0bbc8164cdd886a118a5d8c3410a1d1d7e27f875e90330b842bb80a104b9202e1a5835b00691fa602880aa8ceb16bc33a47df98f636ac1c08dac8eef00ac10282cd0186021c04285830f5a1ddc40c881d03ea1ea66cf8daf0ab236da3c5c4ff0a891e263058e5f053908c611887ba8ebf152429342318462209227cc4f90b5638b23aec08701061294241475b8eb6338c1d48cdc8eb70eac1d78d5e8e7f09ac314423380560812118c7ad20220b343bf82310e7e1d6c3b0903d0b520204042802b010612440a182950b8e35bc6728d3b0466173434482d7055208146b6475b8efe08c4166873f0ec21d6c3f982190ad60a5404080290036021424d8bb119de056c08f8d168eb71fbc118873f0ec2171c24d85b70b5240742de47578d96110a3aac0810052006c041812302f51cfe0d2880a84631dfc822873f04621cf42d485c70eaa1d742458e1f0e0e1ac42b5875e8eab1cf426b85a90b8e020404182df095e05ec084875509163fbc25780c30172021c04085650ae21e241ec87df07ad1d562d4878b207e387a118c73f04621d542448493091640543f447558b52171c04380810f521b7c27083ff1c421c1c35885650ae21e2411cc4b107ad08c6166873f0b6e16a42e38081010a1d6c24987550b761c1c33986b11d6a08e41188cee8e7f135c3ab82df0e7d41160ac84d720811ea62d485c70e1e1c6471087a8a087050c16b4fb7893e3eda820c0c1017206aa81fc7070ce63ada3efc35308451e96805829e8f43402c75a479f8102021412e82570aea408a33bc6e90ced1e0e148810d053d1d1e148829e8e7f171c2d487a90f061e9439f87471d6e1f7c33d879f0b9a1cf424587a08ceb19d475a503d8e7a1ff281dc6731d6940be27d85109f6f021c04184c109051f7e24985a90e32182c3658fb68f1315ac3ef455f8432157a3a3c08101060424088817b095e1e7a39ec0870106128481747378e6e1e2439e81130e8d1e26087810d0f111cde39b875502221d6a81cc429088940de24a860aa06b1114819c29f206319ec366502f885e1212157c01b0056079a094c129055d40b62f985ec9e730a3412b453b8a76169a5d8c5c7010a020c16d8bb11e7140ae16e8081003602140158e5320533e3412f50278d821ba4287502584ba02e41465023803600ac0f65021810e020c21a84cb090d407e2e386b0a03b20742b5877ea037171c16a48139026159c40e500b8cf6))) (q (ReplayFast.packedGroup 6 0x1f413586290c3e155406380bb004e00642b985750a42029c1cf8c751876329c11783ab0121315e01282250aea15523eac023003216cc09147cb996a0ebc62043418f961f541a087ea884b123481c42a7854e20042124c4da0163ada5b4c02700320dac2b9836696cb13c4708480788ae40f2400c46520791d962b98554884b1094404473b86fa1552398c7070ce61d1a153c731054e314421287648e630a9c2738d2e854f0df406380bb054e0e0c3988d371e5a34e2398c2a7084a0df439888f10e751dc610987708e770e041c1873b1a511d963a5806d0ee11cee39d881b1a1d1cee0328d1504221dc2398c2a70706139c2788d34854f315c21282a6865b108c62a42a788b6139c625837d101a35e462a8c5907c20cb439d8f370e620a9c402473b818a02ec06c8c49063206c2196c063188a031405d81850e663132153cc4b065e2da40328c4700c631145b28b6700b20a9c1968c5b051e14ea197c065188e02ec1388265189a3b54624432d9d521a9c1bd8013065e0cb430082ab0db90a9e29a82731d521a9c1bd8013065e0cb430082ab054e1b762dd85990e0913de19e84f70a32200440385670a1d109626b84248c8713ec2b38510884b109420384df0dba1c24321813f0a6f17043a8453389fe14a226ccfe1190504ae2aa855309fe14b2079c0bb0aaa15d414540f184ca01647678eb90ffa17ec73f85370a6603c407981fb0b3204ac38285bb0ea11096203837d20ce109426c876507023b7c39d476d818a02ec0328dbd162a06ac18c816f05ee05646f087231a011cee06380c5017601942118dbd1c722c540d5816f0422378417b81590e7634023b2c0c7018a02ec03284231b82084471c8b15035605bc6f182f702b2340c39dc2650cd51366212837d20ce11b422a85b320da101c01284d907021cec7c986e705a2148416e831d0bc51cee06380bb0846366226cc42506fa3b7c20380c701761db4212837d20ce11b422a85b31dbe41b420380251f26146c26c86db1c3e19cc14782a10e7601b43b2476d8846365a26cc0c7017601940118019004a3e4c37382d1023a148416e85e3063613642118de1092a1edc6de82130ed941b6203906d06fa031c05d84231c2941b6203837d018e02ec1c0906d0846384a836c42506fa3b7a212c40706fa031c05d842520d7108c69b476f8ce60a8a212c40706fa031c05d8425084634b2212c40706fa0e044788d290ede15540328d1506ba148c68782110ef21db42e0849508491dbe1be838111e234a40328d1511f2343c108876ea0cf101c1be80c70176419c2118d20a0d323c476d5067880e0df406380bb08da115c2118eda9f7337dc1c08dfc9db737e4704c3811be935e61be88f091f3009c00c8eda8edf1de47dc876e880f0df400b8407192e414447c8edf1a3d23e600b8407192e018c8228d509037148c47c424b8a46092c0f54407880e0e14202837d1036031405d81ab205a06c40b9831d0fc211b42d988109737382437e8d788fc316c42f185730fc1206e3a78407070a005c1be80c50176018c0d5902d03620c745cd813d1756359c40d8d5a9737005c20380c5017606c418e902d03560e141be85fd1a622e6c40dc46d103612bc832c51f0bc5206e2d980c5017606ac81681b1095e0c74408c5e30aca206c410881109f638b42e050578e5218a27e2c42d095a3f12203c01700ca31fc0318c670806101c06280bb035606c41848ca3030a0aa413886fd18da05940b18c3d18a201e407486008f6f15dc05083da802f20842e0870f0dbe005c82b87f08c1b18341bd4017a0ca10143f0837f0706100c1be80168e670c240d84017802e018c3998c64802f20842e0870f0dbe1c1c33986e5002e1e4475b87b68e670d742aa4017885a12b43998059021203a422c84db06ba172c2a588110a2a143c2988016a0cb20842e0870f0dbe1c1c37284050fc20dfc1c18cad20c60d7440884db0b96143c27d881aa0c70df42365061818a008c0ab505f8e0e4176339829ca07f077475a41bba07e170200bc1bb065e011c00b86ad06f51cbe03c807f0e5e30dc1e08c98a0b71c9c7435059a0a2325a82bc49309b53e3e00a80051f1d31ae0318c6aa0ab0d2434e8614a0a70e146ad45fd8bfa0e0c1c28d248bfb31441bf8c4e825704b409585fca0a30e0c1c28df0a09f184c35183729f233e44047504d8aea394a825c1ed209315d42f141f99d3a184c0fc86289f170c947c54da580ca31fc6be82151b4535fe0328c811afe08546d250478cee0a72822c13d0e9d410e3b281110edd1c863908200a07b008c00c8122a06b04f46a9502d818a02ec814c1b105be06aa7f7cf190bc53f861078c909e33006401285731cd715dc0f74753896206aa3a0c0bb05191cee39d8eb50e811cd63a987349c6340c475b4b57842608446c34b31802a0dea58ac0c5017606c255dc2130e712a36032878a93ef325c1098dd691f3006401281ec91e3031c05d84229103019403182ef058d21b62ed902890631864354838306e6001c03847fd84ca07c22fcc5f903f91fee069818302b611d47a18f190ef91fce13981fc8f8f0f043c3c33107391df6075815b028d1d860e482048e3711d40a446f382fe1c6a369c4370672169a343c26b040105ae0b5836e8d0b061409a468389460e6c264456386c6014c29643ad8346170216ac5b50b6e) (q (ReplayFast.packedGroup 6 0x641848e9903520a940ac81fb0cae18842008cdf1022147c393c3cf06d1100611a808c80df100c033874106fa23c470889f710361f5401d806316ce035c03786130c6e100455d8d4d01d23e043ed8ddd162a3a6427382a51bca061c097440186fa38444fb881b0e8200ec03280631a8a368c074806300ca351406b872700b21f5403786130c6e2e6c6dc8267030a18a420083df0e8633b41e08dbe9737018c0328d4506123a6458a82a509ce04bc0c38dc296cf100c1be8e110e8201946e08abb1bc527de3a089f7027a1c9c5b38309162a139c09e806500b2371470a8de71c2e099406b8ea3030e3d8a5b3c9f700ca371470a8de71c16099406b82131a5d27de0318d6683ef12bc0fb48f18806019c74a904500c6414c6b148219c1e0e1470a474186321d02408c0c501762c540d484ed09e6201e0ba85e2900310fc08b47fb80ca27dc6d647e188a60d9a3eacd351b4a08446c4440380ce100c64b476d8176006412280a28e7f01f40de85fa8807018c63380e906fa1db420188f1195d100e58a806318ce0c24651818500ca31fc18c8c8d04ca0aa439f80d90806180437e807918da059461e4403880620223b6c73f034a0b4239fc06518fe018c63380c50176008c78f81a9035632c418c830909e232346518caf01b20f8c37e8c708e7701040ad81168e3b009c00c84a71a011c5639f861e8bfb01243fd40f38b421162033c37d018e02ec079842300cd0a9e25681f7885a116205bccb3195a0dfc65d4067854e12cc03180b700ce17f4079837d03ed18261bf8c8089d731041bf8c3a881b322c1bf8c8e850f01e402c826501a230cc73c40f3816e019c15380c500c6016426b80f30e2a0a1c275873b194a319c62884f10c12061c657871d07c630f403c80d3076a38e4646826508191cee275828706fa0314031873b189e31940c384f10c1232a438e8cad1876034c62b804318ea14842aa473b89e20dfc1f684eb050e135c06280590bfa1b9c0c386090e3a310471c8c8f09731cec36c84b88e7701e413280d10c651c767508e7704921c7238ac0b700ce325c64a837f09e2326a275c023003213ac25384ab023e17f2373c06318ca0dfc634434186fa0d022fec5fd18a90a1e01180190b66048c5b340f3816e01944008c46816f02dc2788d79016f03cc1c28287054e12cc05b8d2c8c13340c79340b780c6008c00c80b70245113611a809081e70a1c03382a706fa018c6f88d251812356c0c38e951c1a035c1f18e0f089a340c27684f30bc61b9c0328dbb01e6377c10982650c123cdc0fe46e780ca36ec01281bd036e37446ca82470dcd18260328dbb04ca016432c8e7f1d52401403c8dd119fe092473b444d9c1a0f8c06b80651b76018c6ad80c5017606c40d5830902c62e6a196c70d0b810a1e14383830702019c22684f1050f0a1c1c1838100ce0df4304832d0faa031405d88f10eda365c6818d9903620c747f7460986fa41a2226c8011a510cb64788d28850f0e0c1c0806706fa0a1c06380bb083e34a2143c2a709660df4031880103ef11b405bc44d08c5019e00c837d004e019c1b3844b054e12cc031846280cf008c00c8e73050e07dc03384f11a6d019e143833d00ce0e1c357870d0b822082033cd1f054e02dc14381f7065a061c25483ed06fa316c032832f0c121c541e483c11a2a2e7c5ce8d1d1a6601fc19580668e2b13c466a460986fa316c1f683a709520cb40c3832f09e2182468e432f81e61cea196c06309e2341a0fbc287054e02dc1f68d1f06fa316c0328063065a0cbc4788d071a2a2e7c5ce81870e2a33541e683c1079e34cc195873b1a3a01fc033c2650426035402c80031d52019c35380f106f600440fb86008e2b0df462d88f1074e182468e80f30e2a1cee3a0831386360c4a38ac45308d91826067803900ca345402c8019004a084c13283710e2a343c114852303d50cbe06380bb20d50cb606380bb06590a1e15380b707da347c1be83830e760d7414384d708d90a1e403835d065e018c6228187074e0df406280bb00b2103406980d9185231241e6846d09e60c6414387e105c206a2206c6090819201e03c807f18520f04629473b816e0e0c39d8c58816f347c1be8c5b067a0a9c06280bb1d2a201c69680b709ae10140d8846d205a0c7422987e1102102de6288d311a36018c682818707c6035c0328d1306fa016405b8f2d1d5219642aa85231a1a08440db81fb054a0aa416583091a4502de2378c511a36018c682818707c6035c02c8d09016d34ae18a81670351342605d801900f201fc03d8cd11a5634240b283c10149346e0328d1304ca09c468d8d23060e1d02796c0c700f201fc66887c71a553bd610c8e1a9dbf16842314ed58cf60a8a68fcd1f1d2b0df4708c4f111e1347e70884571896347c1c18d209c2338444038d209c233a541c18e109d2b201c68f4e11a07a312a6f0c5a508c5366606280bb02e606aa001c0d5042609943148e870c26000c0374d7d837a07c269cc26b1d2933b669a80d500ca35f4676803d046a1bdc766806e9a6b09dc1098da49a5f061477a4d03804600640b8811c9a0312a41b34c71829e31b21b8c265036e08d438a809106e2188c32c81fc8ffb083c3fe4c33804a08a41128c71185e08ac6194cb5a0161d1a638c22d046a31c262dc027003216cc2d8836a98af0f8402c8c57190e) (ReplayFast.packedGroup 6 0x19c034801708ca04d217ec027018e316c06280bb00320da41ce851f090234ac2f142ab86260b42143c1b704ca083c22683710c4604b47b3413581a60104044838306fa316c074802700320d9c1439063074e031405d84f309ce3ff418a81a902b2059c04782cb0c460a9431d86f3026a061c637428786fa2da4013801906ce0ffc06280bb050e38fc3a94287804e00641b38b6907ad092e2ce846283df0a947ea41e180ca182463e412f8d8a110a08bc2111b1501be13b80650426371c6bf88f91b7901ae24b8f470c71005e033801700d20df4031806b18c60e0c708903480d7019c00b813d00d601a41be8c9506fe384464d406b80de005c033813d16ea01a41be80c50176384464d83e1193e01ac58a81a90e3a13cc2738c9d030e045c1d3872f025e178c0d7c51f0aa904be0ac806518f60164012817505c230dc11280d3011e1c546424117804e00647e9406b80ca005c033813d18f60df47088c9b022e31cc0db8c9f00de009c00c81af025e0d9c1b484530a3e01aa0d7c2f7002e019c09e837d16ea384464d811718e601a41f0806518f61c7427381a5193a1d0c0c38c37035e3dac644820f050d06be2328b68825f005c033813d074e1cbc0748069018a02ec02c81ab02b212c403583cf077e30dc64c80d3011e0cac2ff4117802e019c09e837d193e23e408b84651629045e00c837d004e005c033813d193e148c1b488f908a60094735801700ce04f45ba806b003200946b781ee80d7019400b8067027a31ec5ba8063205a01ac2f1406f80ca005c033813d18f62dd41be80c50176018c0208049008e30dc64a8c73035e3bbc74f85e309e606c4035c311058e324c15487aa802f01a40338063003200940358c6301d23a5464d837f07c2327c64a8017030e0784644806f0082011c61b824b18e501be15583a700de01ac1be806700c6318c0748e95193601a41f0837f192a005c0c381e1191204bc31c86350c42327c0328c7b16ea02ec02c811716d223e463981b70bf60cac64c83bd07823dac61b80d31db2024208bc06318c603a406280bb087e045c0ac846503550aae035837d00ce018c63180e91d2a326c03483e106fe325400b818703c2322409786390c6a327c5ba80c50176009c00c836706d210fc229851f0a463dac63980471e06045a037c12f0c7218d403580691d2a326c1bf8c9500ce018c63180e906fa01e4000872f186e0e9c03741e180c6318c0328c7b04ca036482d401780d601a474a8c9b06fe325464f806518f6018c64e84e7002e07843d182c70bce328416285350b46151c40241e1901a32740318c6300ca31ec15482ab192616ec38385e70dca328429a880509ee151a097c06b00d23a5464d837f192a327c033806318c603a40328c7b1f02324c0a28c9d09ce005c40685e7194214d440285470b4613dc16286e90f461c3415585ba80d704bc0358738835f009c00c83cd0fc104be034838300ca04bc74a8edb1b62380c74e881b1b2104be034838300ce00ec1be80c7017601940318059004a1854310812f1f7236d46ab8e0309e203a420e83a707720f247008cfd0656024439f8229044a373a097c615025e3a540d7806700d20e0c0318d5301d20df431a862100760314013802300320bf41b3806f087e33ec08b873b02b2078217ec0c500460e9c1e08cfb011e05640ad81e1829e35ca0d7c06700d20e0c0318d5301d201946d886150c6a184c01d837d00b2009c00c8dff00fe0cac2fb873f1b22373447c8523087e114c1b4811702b21db478c83d6826303a40984145830e04c2097c06907060e046fa84f100d20e041c18d791be901a61be80c70176100c034812f20a20512097c069025e37f20a2cee11bf104be033806300d23544201813d00ca36b41be8019004a38446fc80d7025e184c74e8fdf1b1d04be034840300ce018c6a8813d01d20df47088df901ae05142738dfb030e0f8c0f082e50c6e04bc1528ff700ca36b402c821304ca415a0a2c40300d20df403380631aa204f47088df901ae01946d68059028a37ec0c383e3035e375c3fd82651d46415c30941af80d2100c03380631aa204f4074837d1c2237e406b81451bf6061c1f181e1018a02ec18681af02b204c4201806906fa019c01d80631aa204f47088df901ae03a40328dad0c7218f431a8619022e3a7421f88f91b1d07860318d5100ca36b402c82c71bd609c4154872d1d2d0516034837d00c635447088df900ca36b42598407101a05140f082e505520b1c3d141e19bae37ac18687c105fa220c2e04145880601a41be8e111bf212cc20380650ee236b2037c0bb004e0064052836702b22002034c37d11e2316c03384030e8200ec0318e1113ee206c3ea806f027a01a46b18d4d1a7e195c6ac81e119be1d0c0a2816501d634f20f0c06300ca04f46a2803b0176016403c8235080205640868f1f03c2359432983e3200510060db82650cd6100417b86230cb207ec15282ca828b018c0328d4504ca0df462d8e111ac602ec02c80190e8605940a28d3d0c9a192c03d81810cde3c441ef827d1ac208a41e080a68e87031405d8019035206ac05180a509da0f3c6b7414580c601946a28265018e0164012815902ca34f403d8181028a051c6a5846f0f8e08946b0822904920f7c73c82f71021195e03180651a8a206c69f81b704ca316c06280bb004e)))) (q (q (ReplayFast.packedGroup 6 0x1d962f985e88ea7171c2d790168e9b1b2c375474b87f61d2a0e7c1cf038214a23a5c22700660e923a4c3550ebd05460c980fd02a119ae2dd87070ce61b1433547458b2e11123a1c0e308451d0682f85c08e7f1ac430587071cbe3ed239dc3fb0da60e9239cc13b08c51cc63b787068e5f10e42d3472d88523e8473284428e57044c4904727826e1c8e21c81068e3b036477346cd804207b220dc41b0b810cd619a86cc8e370d54296435786ae0f6a38ac7311c411c4e0d18e208e17079429646ff8b5216b452446fb86c20f6a37bc0170f091b9e05e8227005e053a357c1c103d91a1e2b38b2e8cd711142cb829e8caf3af42e046539f0a118a326c5c70b86285a312ca5b0ace2982302c1810c0918662eb886c8c13035c41845ff81ae3c322fcc1870df517de1368f968a8f035c38541e187fe0782277c0e109dd1136021844c8a6f017c39f451f83061c6a1a1c5670685144e2d98e1e89ef034c7a144eb81a63d6210dc26d0435137e0c486fe80df0f7c03744b989621eda25bc5670a25112e06f8ef2880f033c37b43bd8be60ef21dfc3c304920efc20380a6881b0e841cf842f06621162203c01f0449100e29a8340880301ec03e8faa877f02fc1128033073d0ef617785ea872f00bc00e81ec870f06fc104437187f6160a1a0cf8f0bf10cbe0de8686862b132c7d742fd8be217b2125c48d04950b2e7008e070ab2373a143c25516a615b458b42558ad2159c589424b8936126448041e1870620820d9c42f090106be0cb836e822f124473340f18b4e0ccc063c507006901be19383a9072d01ae035806f1166077445f406f83b2076c469406b913622ac0ef889c80d307241034067864a0f847be86230d4e0dca02cc1ab1ade06a2023c56d0a1d009e29a87f2802f018c023801700d20df406280bb00ca009c00c806700de01ac5b58c5f1c22100c58a81ab00b20bdc18c815918d63184236881b08a631742f187230a3e1c9c615406b80c60df406380bb004e00641c0838300d603c420e80591ad60d9c1b4840308a64192078c37d018e02ec211837d0702045c078806b00b20f3c2034117818a02ec3a940f186fa031c05d842306fa0e04035838300c6031405d806500b2351c6b58ce310362c540d5832f1a820bdc0ac87231a9d01be033902c80d7018c62d8ba880cf13c4023806b00c631ac034805900ce206c62e406780c6011c035837d002e01a402c8c5b0e3a31ac033832f18c2019462f820f0e721194821406b86fa01a4023805900c6005c033803b070635ac03180651a8e1c7462d80270032206c2798d41042206dc3a08d4f01aa0994035851f06d2152c1d383cf0a62338c0fe8625089901ae06a806300ca351c10880c50176178c18a81a9102205642008ce280b3018c37383810706357a023c069008e01641c0838300d6139c5b2818700dd01ae03480590706019c09e803b06fa01aa05bc4ad08b101be26b806700b204f4034838101d20fb40a284650c821d1436c8751096e06bc2e04059808e019c03784f100ce011c037806309ce092c034804700ce01bc273805919560dfc65c405980ce01a400b8047022e01bc27684f301d201641f6818703c2178c1558315081a204413284eb059601e40688eac80b301a41f6818700ce011c0f0801700de119426b80591c72103405b84b909d502de05b837d017600640538575049209541a0854b1952321c63a853101b201f4078411780de13b408b80b6826b0594052411786fa1d9427985e303660c54408406f82120df406280bb08da10b422c84af0355011e00b8135008e0df40338e1110360a1c01d813d00de1194035c06b083614da037c33d0e7238e403781171afd0a1e1be8017026a206c7088047067a01941c38c8118ee1abc3868e390b82323c107877882cf1234214844280d703a43a5846d09be10fc270806b028904d6023837d00ce04d409e8e11197504d61be833d004e00643a8828706d611b43a281670b761c1c3628134850f011c031844b08ca1d2c29b870f0dbe137c2598462835f1c1c097c48d085204ba0b3c5b5151a1d3209ac0630986118c66e84270e92123422140f1836e1ff2023c06907c20e0c1be8017026a011c62d80c50176009c00c8b15035640b420180f106ce0da422985e30a3e15d40538c4281e30c2418c8c5b00ca006401284b10bc60f3c1df85730aee30c46218c35187230fc791854b01b209940c282a900fe30bc298820f0e25011e09a806907060df462d80170e3a13cc02380f118861d0c1e781a5102103c662d881b035e0f8406280bb00ca178c1558315035220441708167186230d41658c33185a036413282a50e563c02023c4e709e60df438e80690706316c033802700320da41438c43103603c40238c2e850f02ec00c8743014e06942ba881081e30df4013801906ce112c1b4801700d20f841c18c5b00ca206c28f82fd0bc611fc155831520c220446168c3f18622d8c5af8c2f186a01ec0bf832b036e083c06c80f0826b01a40338017008204d41b8846508a60df462d80270032009458a902d08060c642f1874f077a0da41d385771e461554069838300ca01646418c91050e31e21dec0d30706019402c851f0a4a320c65b8c9118f20eac143437186fa0ef41b8806700d2005c09a845318b640b4203c5e308070c7458a43bd818e009c1df839e86e3) (q (ReplayFast.packedGroup 6 0x20c04384849abf04dc1624c5b9a4a1cba563c5a50585292e62d8a4a958b2b145638499159931de2528c7686cf14bc294850106cd2c462468b10825f1c1c09789ae98ef31dc24284c9032e032a6adc50303c614a20e7c1cf044d35660c581568477086411d4d51897a3eba5b1cb631482123c5194ac5891a123c5624d4f84560be26a6c351086211626a5cd4b1556123c54e4d4b8916125454d4ac98ae215ac5644d47842e3d1269ac0871a69351624984e099df0b44160414d829a33ba6a0c4350b4d13de02284f69a7f06540ab4d3d805e3e6a69ac331006908762ac821c866f0cdc1ce46ff8b5e1bfa174c26d05d125ce515897303b2273a174c2d305d134c6252843d029a34c463a84849a63129463b8481073e0534725414b829612023b5c01716ae1daa2ffc03d0bfd322669285a698e700ec0384b57991231cc5ab8d7a9a5f0a4c80d4d2d83b23ad2692c2971a4934ae22e85a69a3b10d463b4c899a3a3222692c2990069000e02f80029a3f125468f4d238322315268fc40509c1347610a820f18f5346e64f8ddb1a2b084c6da4d1388720a642d34d0f85261d02686c0a1047134262d282c0991336845ab8c889a0f0a6c199412380aa048a682c13908c5340e07c80fb0b4d340605f80c9036133fe2588f8298ef129423f433b886e0cea637cc77092631ba677c43d090133b621d839e943b28745d8c4fb1761338e10b83930ac1337e16882c68ab713ec2ad4c9987f6326265cc57b1c4532de591848f16011aee24689ea88331acc35d44138832104c06542e981d60ba23e3c3a10f8d1e262d587889963123c586458b8b161442063c5a70a0a031a657c34d08b12a3627d856715190cb61968510896f411c25b4ca38ace328a655c0d908150cb6374832c994b2aec3834ca19942170236ec5b70db9328e2dd8ca19c4e40ba223d031088d32760d080ca931b25ec247898c9933021c772478585221e12649c493148d1d160298eea8d8f04443058c570d8e1d1244dc4930222226a61ccc390ad6159c4f9455d89f6157233bc1dd0ced2d962e18b649923124c2458b1e991f076c41d4c8d83ba250233bc89d0cee40ba59fc1df10db411c81748318b8a170c59f45398b8a170c5a2441783ea14e2208c411082d1e260ef87888e9b20c44364515868a059c3a685148fa3005c3e843a187f20e82645c4370b4d321e4d88a2904f22542642cc4700a205ea641c11120661092640c80b0a4d31fe1ad852a98ef31dc5944c7d892a124c5194c7789322c3a63ac3f9073d31c62e186b098df12545804c6d89fe150a57cc111084928ee1488c5693ef13fc29546c993ee2be235bc6b70d91274e2e18b16935f26bc2b8856913c926be57f856b13a5220e4418a3b135d311e0bd80db014d2c7600f803306cd2be657c849509162bda57ccaf9091e2c72097c12f188d31ae2c488f898d327e4629c5af18a5313e62786b098cf2ccc2b589e6964317142e18b208df712c42b9809d0df50d862588573004202741b087da98cb059c52842ad852216dc1564b3d8926123459e4c638102021c05c80c320311cb6246872c98c3122c592409781c6025a62fc5a90d61293e2e285c3149d31762d48656947715c451d4c5b892a122c51a4c59817203040d84c578b5e391a3e3c3a10f8e118a62ac17b01b606c2629c5c10e121d042c8860a94db12542458a6c8fb71f6c1ec4c5186620e7a4fcc9f90ad215ac4ee4c4f968a15ac4f54c4996b615ac4fd4c4793f215a458447a38ad626e2213c4270b2e1e8a3a4c5730e911e8e3d1845894fb29f42478a6e988b39140f34c4383b2227258bc5b710092c462e28b1093f32c5c2b889f89883125c24a8908987b0cc41d14c3996a615bc4fc4c378e7e16142c887a4986b38a4383859520b9162e2c590468e631cc42e04c33892a122c5834c31892e057249ec1df03ba24f2617c5070b4d30b60ef81dd1285292e51b848f149530ae036813e949b29342458a5495072a0c468849114952a0e2458497119d1cfe2d4873e94ff2a0c2458a7e8b7b16a42de4b9f80aa0da24cac1d913292e7619e810908b12e6e5cd8495092e2412454c49d11512e6e585849d124d2dae5b58a37093a23425b5c495092e232a5b4c4a1085e015c02984588c1f183c2dd47cf8ace1f3c68b475784ee0bfa375c7570dd524e60ef81dd1271025e258809696cf123424c8b0496cb392468b4b63891a126451a4b5f8222111250bc67b142d2c4621488f88dbb0a4436e4abb868a164a546c1db1c51285e2c5829c93ef123424c8493160527c6088866a93b7036c05149d9893620824d4c5af0f11244624988e091f316b47e547fd8ffa3882478c04f015522fe0ef889d85220a7244dced50b9920c62b38830910715ac2b489a8876f022c1db486d90da15bc2b689da90db27c42b88b10906315ac2b489d89043044c335481b9036208447f84951221208624b849d15f1206e24c84930936240a408c04f0149203613b82588cd733bc335433986721422402c5af0b79200672485108ffb0a4482f47fb89fe169a3f9c3f308451f8675b829f052229923edc3a507e60f6a389c2e70e251f4e00b87d28fab04ac29747c7819204ea3e0c02f044d1ede0a08faa8f5700c401081228f47042414f4417882e032a3c2c111053d16fe08885be8ef3159c7d1477187fe12e23b6c3390749) (ReplayFast.packedGroup 6 0x1a44662805f00f609ac0738031005e089c66381bd05a6419410f855919a63f0c788864b029211bc72185eea0cb01ec13586611f863b3a348cff70d21418e01782068d2300bc102426b84d600bc102826b0d22336c13a901a8d2309ac01786908a8315042d3426b998a09ac3e08cc6a0c3032c14683fd19c941761f282751d51416e1098de4a0af197c74686ad0c260dd40038074a01733348058ebe843b09bc10e4f7981ae30a227accd109ea3de282ac37f1e9913d682a8cd507c213d4662818b031e30a46608ccd01ae1bf282accd9019202f47705053a00a332220fc3b9083d411e1f68cd0a08b0354614501b9fc23332348d01b040d13d661484f50d22336a7bcc18d197d1a468228cd88bef1b5435444f59f8606340c5818f197e330466684f51996331437e80d501ae33247bc8cd489eb332c02e80bd0bee035427a45f7831e333413a819119ae0fc40c58cc100f605f478886330d1a1a442bf85310416402415285f7198d3b861c78ee089eb13d46645045819214fc2c150439c3e01f4663503d854a0812316c0d70c5940e60708cc88403061402e82a90e423aa4300865900220802390c00b001a1c8281accbf057e3332819c3e119a140be09d8cbea05b061c0c18cbf1f123302106cfe1041a406e29f8cd8a0330e0c2728cd4a02f01f41368ea89fbb0ccc7ee427d9992085406c8269201209f41158cc6a01b3fb46148ffd042a00f4801500b860e332a802cebf0632332a801c0d700e53ff61c18c288deb3f3c66286f50d4e3fcc2988e709fef0aec6654ff387063fbe1f783789fc30adc6654d7d80fa35f27efc21318513f3e6148fcb81b209cc109838308053f0e1f78cd09f733aec07e8fa39982060c7d0c45f19ad052e252814a9a533fcc6944d339f4234cc1d78cd49f430ed41d48cd28c5f16c43174f9b80ae0db2777c0510b6216cc1988eee933307744cc4ec39d86102a7cbc2d116e93e4e00983728da3364c6da8211193d11de21486d108ed040e081814e928f251c49c896e995b0e0c1bf8cac95fb126c24e8afc9f230a54173901a9f1f12644024f838b8e170c3da4ee582263b927b3c5731ecd3dce214810f08893db67108e631c353d9e256835d1ac51fde2558f268f671ecc3d783950f691f662e285c70f651f5e3fb87d909161f5a3fbc48f092a1fda7b1c2ef1eb538be2bb8e2e9eb307b412b4f478c461a9c6f34c638ae6318c1aa8d628ed319fc6ee47638ee61d8c10c87688eff1dfc40e82190f7532c62b9852681e712b41ae80f308992aae2e18569093a1ac233bc5670ced23b62e58ebc897f12fc555849711d512fe248848b11d90e6e1cd84bf08fd30ce24a849d11d92ce66198cb116711c2e2ba83630e153d1612f80dd01493d0e28181e308993cde26585e89e670d1468b4f2d96fa30841c18c169e47056477346198056021400d80810c3208c252ac56d0b1527b606b80d517d504ce0748132932b253452a81db135924f649e899513d93c662ca829c9e1b16c42aa4f039e0e379a780c3bb01be0fcc20f4ed98ade3b62779cf0700e91a6e351869a9ddf0f041b64eeb87923e62773c0d31bce0eac7c84da381ae368a5b2c56716c9203648d811111ad16e66728da70779105e2dc841685f30b9c70d82f9042e2032772c49b18ad3b6e2d982e11ee5121e3298486835f06bc23f4ed983be162a2c9c5931f753b5600f8f329d7b07742c54eb38aea14a262dcc5b0069369e1fe8ffa9b0313542f644d99b02136463c4d819b02084c1088d8c9b03360410a8da69d5b06fc7c94ea58bba178412e4ea38ae614ba750c4af08b136560428d949ae301f403d8d7088070fbc2014e9d807e0c9c1d790551d2f033c0394e958b060ff42f64e839b26376c1078db49cf317cc6bc85ec9ce716b424d86b092a7267c4a981df128529760ec81db14b908ce11980ca9cd700e40464e679a060472732c0ef028d39860e682248f0f11bc1fc878684f73a0c13d4e4986560f9c1ba4e47807201c271cc29505ad19c633882d69a0f00cc0188d069c4f01f4131822b1cf1387e0e3820483e3063462a400f801e00540f84e17866231d2158c05d00be0ac2709c49f09821202708c49b0b7930d625083148b1730d42c3858a986b30d42dd46dd8b5e1b72400c5ab201a161c2c28800873b0fe41ce4e0f81b20f8c73c46578b52127432b4e0d80ae34d268ec4cb1a39382e29a8dfc9bf726846f8c569130137ae0c5814e900f05dc403462d80b618b23b1c0850102095c3b14de787ce0cac1b9430586220c142f141b3894206ca6f2c0d500e5378e36f84b309b512de0ee84b69bbf044c3a34ddd85260b5a6e8c3811c2537362578e5a9b8b018c21a84cb08c5370e2d182c49b8319cc2e382930b321ac424484268c2318442dd4dbf8a8a168c1644dbd8aea03cc2964dbb839a089a304c3e10c1117de0c085f699ff028467f455b8ace156a2aec5670ab9345e2b38d16889b15cc7e140d181a211326a8c49f1aa10536252814c9ab715d46ad41f980be07e26dcc2df1f9d0f5606f8f6c87a70f542ee83d29b4b14d41f58ea503fd368e1c2803f00e1366614280ca9b2f123c3054d9581c63aca6c7c1171cc23ada6c5c1a71af1362608687a49aff0e6c23f4651892210a408784450ca2045a6bcc2f10195359e5ad856916353596113825e9ac7020404383d89ac3))) (q (q (ReplayFast.packedGroup 6 0x8060de814919a906f682981eb198a09946148213208a13d47e5820107060f8466d81bd198e02140658063197e09f4394826a84fb061420f8ccc837b07ac6628c2920a6084c7e58cdb040206f4666827d083e32fc7a080831f45107e0c3869084fb07ac662807d07c230a41c1905304ca084c822826b80b63cc20dec1eb198a06f403e83e118520e0c82982650426411402d8f3107c230a41c1905303d633141328213043e07ec32f8e8d0c26416c0038f70843f061428f41eb80ca414c8228c2900b613d40f58cd51d36334c03f8cd1043e0f9c19582150292330c6658cdb1ce23a4473a82bb04d214c46668cbf030a183210fc1eb19aa019427a821f19ae0fd477f80cb198e052420f421f83d63354829802309ea052466d821f04d24114614805b1f3a19a427a82691d623aaa10fc21f030e40ba0f5ccd920a630a466883e104d614c429f8cdb04d209f40f5821519861bd42bf41eba08a30a426f8037000e00fc01e86f9199e330c3558523037e19bc38081ea84fb30a430986a31fe509ae668905304ee30a427a8e71198600f410a84df0c3619bc13e820704d6394220fccdb0ab21dca1c5c38b083d147e1528fb9197d137e1c1900285730ae480143eb87c20dfc77c420199a2331413280611ef20f747e78cdb07f60ff46698cd700fe0cac7fe86b5004613d40c38cbf1852379c35586ad1cfe1874100851e84d7336c1fd8cd307fa335c7fe832b00fe01847bc83dd038e331c13186b5205a087e0c3818920690806152813a833301fc669414999b2040607183f71dc1008e0188cd10292330401183dd07da0f9c66b8cd308f60e92011c023005213d40cc8cd70402336c1fe80cb1fda33447fe820119b6066466b84df1852040465f826b00ba087c1f58f31030a179c66644df8402336c26f8cc50332335c01180291b4e30a41098cc88403066466b86011992040465f84df198a087c1358cd10a6a0802300ccd109be33140cc8cd7004600a47268c291f96335226fc4df19a2040465f80e7005e30a41c190630a620de4354863d040a0a94342901a89bf066466b80230052393466a421f804600a427a80cd1ef2032c1fa8cd4833300bc0cc8cc5207a06646628101197e061c13580e7043e180403e8e8f198d087e01784df0a62081a0ccc101197e087c15481991999087e668821f19b614d40808cbf030e09ac07384df0e4218020ccc19919920a946658307059d0806100900a843f06646648101197e061c13580e709ea087c1f58601054a196a1f5c02f07d517e629a8fdf001d0666822802f03320fae03e83ea8333040465f826b030e332c0738601054a0aa474c8ccc801f3e7c007837a829306640a48cdb004600a427a821f1dfa052466d8101197e05fc03d8cd100ba09ac1ee83fb07ee18cc6698cd50d5a17e20ccc14919b6040465f817f00f6334402e826b1992411439186330d5a06641fd83f719a633542fcc32b1ffa0dca0ccccc9208a040465f817f04d601ec02e87230c661b640cc8cc50bf20aa4666814919b6179c66b8101197e05fc01884bb08de11d469c4723820232fc0cc8cc50bf20aa4666814919b633441f686918bce335a2fcccd1004600a427a869119924114391414999a206646628535020232fc27a85f90292411426f8cc90cb70aa4666865b1995052666883ef0332331429a8101197e05fc03d805d04d63ae43198e7f0d5a2cc46648fdf02912cc60808cbf033233145988ccb055233342fc84f50cb52cc65988cd08bf333441f78199198a14d40808cbf02fe01ec13580e7054a180426fccd1020232fc0738023005213d40668f79019633541fa83f319ae17e466941998282137c080802f0332082226fc02f09be3f8410244df820200bc26f8f79208a335466482051eca0a6476344df99b214fc26f8cd119b62cc61f78723820232fc03d817f01ce09ac300469187ba0f847f680ca8cb70c1c17a451f8a3e01ca2fbc21320b6147e00281fa89bf00bc81e419985321c8a0a4cb31004d0406668810119b60664014802309ea137c0658691198a09ac0668fed1ffa100c61441018052008c27a84df019603340a48ccd0d22331402f80fd198201ec080826b0062179c66b81830bee334c1f484751e221b5425d44df89be06663488cc50292333461482131996066466444df99a2196c66a8691198a147c3e08cc707ba017c07e8cc100f609ac26f8cdb07fa0fec66b8cd303063ff478444df837a0f7407e8cc104d6009c29a865f1afa1ab40c184df19ae0cac1fc8cd28cb7147c3e08cc707ba02fc0a48ccd0d22331407e8cc104d600a47a583f519a2336c66b8535030635f228fc149199a13d47bc8cd518520354664830d1d55137e37c8c28829303f466080e7005e052426f864b0cb60ff41fd851f19ad196e0a4810101fe2e0432d853b19b134e61d28cd28cb7160c0a4451f99a6147c16983ea8bef0e941cf84a30901137e0a4821f01fa33040c08691198a017c03d826b1e2240cc0a480fd1982060403d826b0d22331402f821f1e2200a401184f507ba411c66b865b005e33547878cc91852084c2c185311a720faa10fc023005213d40668f7901960fdc66a414981fa33043488cc5004600a427a8cdb029203347bc80cb19aa0fd41f98cd119ae334c23a821e87d7089c663421f87d617dc26f414999b603f4660818105ca) (ReplayFast.packedGroup 6 0x2cfe0c88f608e6700bc3994b3d892e057a32fc0e50cbd2cc61f090549657135c0f74abb848a39a244dc18d1d5521b62568cae8737127c1cd485f819e391a419c0391d2d13162f884c4850305bc14047ab81be3baa033c37f00cd1dce21a8c768ecf0b746b2474b8ace21b2399c01d1a611ca62b58b3e8a2b15b428a4723852e30ba390c0db1f3104d606d81348e0308b473542eb84ea0baa181c303061e178a318c1890c611bf682c8df88df312a42b9841506aa0f4219bc5c10e0e1b9438485a9186e2e7419b4593892a0d142c946f5883639b2374c50b0a9912de2f984b68db3081c73885030a5116362de85bb0b1a38b20e8c20303a11b1e2548f268d7315dc76d46b589fe11322d6c499157507ce2d681f28d23043c30846858b624122334c1411aa1197e1fb8422899b0b0409d414b899a052a283c507044d197607f829a8717115c1c5465b81c206c231fc069058912de25b85ec8c6715ec79b42958b8e0a5432e460d87c2102a300c5af0d821734374867b0a233c6428845f98b5e226a2fbc4930b5e1b1a2f2cfbf1bb9147e1c78242898b1314287c5810bd113d61aa8ea2896f17cc1908da70bd511f665483ab194d107e3ad8d5c871701543d5836a8153036c05440af8d4a18541b980af00e10dde1f48fe886bf137c1f0904e8683014c027817a866f182c2c6850e835f06bc809428181b60134052427d9f6614aa135c5af1c65091e6e48d9d042232f2110c345096d087e1af80b6841b1634714420189fe152463f41fd8b12161424d8fbc83f737bc6e782d31aed07e62bb825704c217843a583d683e7126c0878fbc83df0b5459d41eb8062008408e41c7838e043c08888d4838f24640868a46837b043c08888ce836f20cc42f4199810e0fe47fc4003800633d4674822b19e105266a98d21027a326a096cb090ada2d02058c19702ad01de1488d88804715d42964011967a3184595400f81be028a006c5771a19002e2d182c0800f0f8c0c486288007000c6e5822f1b19000e11a822d1b090006000814901c233241338ccd04c6331c1348cdb04ca08346624001800233440a483e11fd900060008cc50016332c15b8e988003002c66583091852000466181b702920334005800f0006184c74681fb054a00340fe8007197e00447ea81f902fe3302006c001198606dc00780030c263a340fd8ccb001605240668c2900b604b431483090019000e0008cc3185200f4007814900ee3fb2000c00f0046184c000865f0d5a30a40a48fed19a20e0c79784de8003003c0a480031fda008c30980b103f604b40008cd0816330a4002807789be3342011c00b1852001c65f800319960c240078149019a016c0118b811d1a0034314812d02fe061c0fd8e7b1982335c0da8cc7200208941108169048e1792006c07b001a33040f781fa8007003c0a480cd200a332400182f70502003c03b4003a00a3324007800b000e32fc0a48c290022000c0c38cd71fda33447e585e719b501de0a48fed019a30a403b8ffd19a1000e8028cc9000e32fc0018c288023001c65f8149019a30a403d80b1198207bc31f400f829230a410990388017052481c800b1852003c10a8213037a330c0df8cc4801f05240668c2900b6001c65f8ccd030a003c75486590c76066466282a9038e004434241998016001c65f8ccd030a30a402d8149019a003c31486131cea07ac661400f801633340038cbf029202ec011807d00fe00346638cd3001e330c0e08e0d199e06f40cc86131d1a071c73a8cc4838f0aa40fd41bd9852084c1028cc48333052461481bd1fd9003e0058007197e33346148215001e33141548766801f410c005cccd001e33140cc81f3199e008c03e8cc7038e01fc669814901763834661800b054a001c65f9005199207ac30986370d0907ae0f5814883e7052481c819900f6330403f8cd300fa331c0a48fed03e61a8c100900883e730a41c28149017e2e0435c8cd92012332c29e82b30b4e32ac23e83a7066d06660038cbf030a05240668c2900b618a475486130d4e07cc80281991992333c0de8215198639c4100ccd10a620faa0f9cfed029106660038cbf030a30a402d8149019a18a430980bb0172008c5c090051992332c1598199198607ae8068cd0833306fc7ee400f8292001c65f81f3199a0614066802309ea1bf41648cc10b4a055c614814901c233241098fed000e03346688463070609ac23d8198800f05240708cd11992080466282651852084c00386130d463a3400781eb04fa07f400a837683d7001c30986a3001e33241008cc504ca30a41098e8d004633541f08373002a07ec1528eba801f001c3098201198a30a41c18cd504fa117c0f58cd6800f008c27a813b1992080466282a51f420994614821302920fb47f68ffd09be17dc0038f710cbd00060a480cd1852016c007827d19aa0e0c0004201804613d47fb813a80033cc400084de83d70fb4351814918520de41c18fec837b00fc1c29002829333440a480b50401052601184f502920a9481782010292087c6668c2920a607ac662821304ca06f466a827d208a0d0427a818719ae332c80c8732825b0a9401184f5025a40ba0a4c1bd19aa30a4829904503d63314132821304fa052466d83410702333c66c8da519a60fcc1c5427d8a6a052466d4201a0a607ac6628265208a080466d83ef0bf1)) (q (ReplayFast.packedGroup 6 0x1da2365c0170d95213e00b884e8877005c21d4737802e1cda2eac0170ba906de00b81b6896f005c25b427d802e09f20ccc0170331031e00b80c690e3005c7064867802e418240ac0171939202e00b8c889013005c7d945b9802e16e23ffc0171cf11fd600b8d948467005c11947f1802e36623f6c0171af11fae00b8d8a8fd3005c6d34773802e1dca3f3c0171a69104e00b84128fcb005c6924411802e1042078c01701e11f4600b880a8f7b005c7fd47b1802e3ffa3cec0171dc5067600b819c8f2f005c72640cb802e032a01ac017006910ce00b84328f2313047098ced09051ce60a687388eeb3dec24147718aee394a2c4c8f90b1216f23a8c4cb19c91bae00b84c51cf1011e24c83450b26161c2c486eb008d1d3e2d68fba8e331dc427042a1891a10a408882a116bd1b6e2bb80a104bd184600b81a1109d158e1b1856308b102ae05587e9009a116228ac4c11fb511f62e38a98868f062c0b181a884370adc70f4043808608bc0dc808d1d82086a062c47d187502ee192834680cb16142c78610802f005c3ba40198222313200bc7d10e9e1e4400c8467002e12243f881110cd61ef433887fe8033005c23484a50031005e233801680c7083c5b740258c7a182200bc01708d2006605d80c50355005e234880900c61fd438c80170ea2124c2f98dc50ffe006418686db0bd9006600b82df00ca00640128d1b16ae074c7c685e310ce148471788150a2a1f9238cc06308d220243fa8493002e1d442f983091b8a17b43ff86db8966136c36d86c515f21e5a031c01705be11a43f5830900c6202424980170be6221a20dc41b09b5018e2d480170be6202403280630f62171c438879d0592167c6e287ed0bc61f9c36f856509161c62438c8091c421c3c36f87ed802e17cc6e285ed0fce12cc7e447eb802e17cc404806500c62204438879d1c421c3c36f8dc50fce122c26d84b308c617b42ce8305061a159468d8b570a42074c3f58ca10fd921c64048493002e17cc032887116ae0c34443c5c10bda378c3874871803200940f3801705ba00640128f8d2095219e0328019004a2d5c7958d1a90c73c7c672485989423f1a00bc2d1002d1f4e2ba8eda897b12f466e47c585ce353c70d479b8b8a365a3b5c2e1014215dc13046f7815a01c22c9c56d0b25005e00b84691629005e3e987c5002e1dac37b879a8ed7019403182c705ca0eb237bc6f71c421c4434b87fd05fe074c13b876a90a3115c091476b80ca1daa427cd79096d07860f08cbb1ba23852426c5b50b6e256a41bc5a30b4a1d842a241e183c232b46594105820a311a417c503037e14a2416c3ab080d20ae49e899485eb1d9417a457f87ca09a42bf482984f227ea23bc39508ed1da621984588eb70c9421e47379916316a21ec06107de3a9a21dc43d087600d220fc75b083e33841da8d688e6b24c42b4890a8e5b013c0f6471d892a22a2272c4e504851b3e663890b092e2c3a365c0851c811b0e05e80c9084519e62d98f4e80bf017402f8d488ca3071c41a811310c117961f2871c8bab17ac6d385ec80fb01f41318ea881cb0394211440d83d610322d5c4c105f90556523865110c105460aa8151020a118a2abc5ab16c914ce0cb815288f317b436f84b31cd9105e0c78d80866b152429942d9966615a458041a385ba068c65442d789fa105a0f9c569147907be55e8569153d06f654f856d157106de6ad8c80834707cc232846910ce0b8416e85e10baa177c0de81a3036e126c089866b098617b417281ef111621bc21281430bc907be089849b0cd6219c0f78aed15623adc33c8645027e01b44c941ef82260cd421241b7836e0b947ad41b7910a04340db8aa91b1e2c920dbc2fb0d261a5433987091f69068e523849b03461cd4406810f0e6e130c2f68859109e214c1728143036e07bc179884d198a38e20dbc4290b8a23e4221872d0d8619fc16c8557036d07be19e833f10aa104c79d83da8347068c4278a11098617b45c082e50669068e26b84c30bda0b940d18a530ca2218a0d1c2d703de068c2dd42d7884a050c36186cb0cfe1c3c7d882d6837b0b8446a82e108ca219c0de88e9123611e40e3882c88f30b5462641bd89ae11e4492882f11d607bc0de8c4c88f3123423c882911e511e63388479101919c6718842488f312343358111106907ce232886705c20b740f988f711ea23ec464882b091a27c20f9c4650baa07cc3b489d9159a21c4549810d098617b414981431d6e0b9433841f388ca288c5108a0b10a217142468429098617b40a18b8103e60b9436186cf0cfe11e416c855714c11da623285d515ae2b4c4068a97084a130c2f681430d860b943b4480d906e2034087810d149120de44388370226218a54eca9d092e239a664c5c718b9331e24a849d125533167318e2099870b9c71c4cc1892e317265fc49311a132be2d1863e90cf0b8443384350bc20b8418a465389960c56329831490cf0b7425e81ac905319ac43388e9022220a2433c113021a219a655cadb0ace2b7a138c8930ace2252136c27104da367a654c2e10359329e23281ac98ff2b7423f42a1a0620a8263bc56914c1040e0ca810298c324bc52d8b2f10422d5261ac45f1f0a3eba617c1411f8130a621a84cb0ca630d25cec59f0b4a36ea2d6c56d0b590bae0c482ea970312347b94477891a11da11dc56b0475) (ReplayFast.packedGroup 6 0xca441f8783114903b640288bf065203b24a3c5c318b9164e27d85670b6e23dc23389391e26289450f8593144124e64b6874f12d523de27d8567112a3c4c50e8a1e912b25ac5d8896890e721cc4b789c91886289a439c6431272251c0ed89a68dbb21945338a7b022206ea331c8950f0624c2238c46508e22ce2328ce5d0b4d181e2b489c68c072dac7f841c78ca2071c442455b8b8616dc6928a750bca15ac38989c2803321dc5148019152911ce2b589cc88e31ccc58a84cb02762d92220c569159510ae2db85bb0e0e19cc52d878511250ca62b38e210e0a170c2db829108822012158c5b70b761c1c33988730f0a289a0ebc5c31fe216dc2dd87050cfa1c1c37886810ce61b9468b864303ae26ac77a8a0e83af22fc076c04b1f4e13ec2e185b705221d1c0eb86dd05620ca407686070c06198c215847108e6156c3bc8cc304de3b2a26ac4d511ed328e1c08c9e920f159c4834c7d8ae2126419f858898db15a45394907994613ec3e781d3067a2be2480c4951fe1109e7f88489084d1436483890080ef225403b8930884f1ff419e850d084d1c060678700841b1614106478b8a9231b2228c5490f1503ee22880fa967f038c59f473380621cca263c5f1098d21b62808cb0886310c44364c4182e611540904b258b5e37022f2c4930b79100e13485e486bf0e0c1af420d8b92083203bc5b700ed09ce13984028ceb171c33a4af98db6338c67f49c185ce2702454c5c10e0e19cc37285c309f622a468b4a35892228d204fc021013e01543ed406598ba0194590436f95f20e7c064836f16492c9e29c86c918b91a463488c5c820716940818e12961b14e462e4b078fae31722ccc33d1a2d11062d484fb0f9e11042cc4a7595a229ec59989e70eae2a9a48fd01519e1237e2458497123d237646e849b091a237a46eca75092223724dbc8b5092e26da477cc91164d1a462e385850b1e170c4778aa50d2221aa490cb071242123c4844b07892212745834929988224a424e8b0c96a73d4426987ec820b17742d38d03020909565a98adb165e095452d410f8b52043c7084c71891a33124e9c7a5199a124c63e47a58f4a09c444a89d310c11e962d48e210f4a1c1c530862518e1322643287fd10c131f63d28a56968b159433c8286960b34d424e8b0495ff2c2457ec56916892bde71c8a1494df042442c4a3389222bda483c48b120524164828afd120d25f64be88cd0932232a4bec49b093a28ca48bc97d122e1264484497d8936127457f48ab99ea29ba1fac8ab093a25f217ac3f507ee0bd25c0c5d30ddd2d9e5b38919092e2ca25b3c493093624aa57dc5831c452a1e7838e4894ef356c102c2050f1529be580849d1231290e2db85b5150d20de2cf883692f7171c2e1896292232d9c57d848f163d18c63188910922b1684644880892232e04489490595fa2452470cc7d1486126451b4739962a10d439c48db91b6125c24e8a6e9147244453b849711b91c7638e897b092e228a318c49b093224121f8c3f10c61236e46d849511c124a66208928996732fc24d8cb298ff127c63f4c5b98b609626a8c0db04b9353e572849d11f935262bb86788207130408142fd94c226c451487571431040e08182fc9a7f34344fc8a19153e34e624a8b169a6b247c2478904960b12445824d318b6215cc3634d25969a2b6454289ef0eae2aca686c5c70b862af24bac1d912e9162622185889a0f1fac7ad4cf98b862a3a67bc5b7162e32d42e18113126133d624d84991215110e2c7844299e310d40634911893624423abc2191ed909562db85c31c4227643fe8711125e074c34b8757162609547c74477822211da3d2c5b7052204443d24ced8b8e170c4e04ce99c8617a263fc5a1098231fc28a4ce185c21a12658c34f196133760f98a6083fb07f446684971485322e01a88091915336e4f8884499b30d840f34cd78232046c13e4add99a62b7479b4ca186a2328266ac35d1961334e2658f8699a312ac2fa8e5a999f15d46b74ccd911e124c4424ccb912a15ac4254cc7947a29841ca8a50998b126458440fb81f6048a65fc977093a2292659c499114506de2ba81b6995b265c249898a995338744a0430186023cd2650c4ff06c610ca64ec0e30841322608c8ea0990304dc1644c5b90220972626c7e50a251b662d186d90589131e17984c70bd9241e24c8906987f12542de4c3b893e178a5c0c49d15f528462e38a1096cb10b42314b2583660fe457c4b15886a052a57cc42f094206ba56bc6a7202d2b4e2d9842f0b4d10ce2d9843310152b360d1825e95630964396825c95272aac3cd890e83fb126c65f410f821e07f2517cce507fa0ef2516c49b091a247a511c581019528462e18ab6886f10dc0634447891a10a42238eb694171a5c3ab499582261e92206c40d18e9264e2d98dcc92b7125c2de455d84321572377ce950bd51b8e37186ef0ab924f62568e5292372bbc47dca9915ea17043838673146240fc4ba48f9817e03240d448f789a6032a47ac5f3061a17521d7c3af0f971f2c1d583a919ed1f2e6f983b519f1031606287cb07520ed461f43af99f637fc1d78df48a1f134c28748f39ab205ea474cd3f1b02055a464c89d03a61d5a454c33d084f109c36e48879a0e0da23abc7570ed5220614f8a2f092a28b23b4cca114c11b6e17086da83e33e240f84017802e))))) (q (q (q (ReplayFast.packedGroup 6 0x21d62a5884290e716dc2f242a99aa637b41548db08f8f1f1c01883a28e5f388c1fb8afa886f1cbc21b803490e334cc6948d2690cb00c41b5483b848620ea202c405111d215e42b8c7a90b7015c1b44405880a21f242bcdad070636c242ac24303c108be6bd8ceb045e367a000c03b0072000241dce03193e0e146fb46fd8dfa20ec7048c9a90970d7412146798ae619e2421cc9f1c060e0c6fe483f880a2c6a41dd05106fe325241ac4a50d09209e6388cb6900b202462647759ece0d7448a4017802e03ca06fc495091e127448e40179ece0d7425685731a9a1f6c02780171e86028c05f80df074a3962322c645146623fa17ec2fd093a28d21cfc39f093a123c475439f95361244473414f898e127c26085150eea0fec1cf87910062053a3fbc7f7119e123446647f78936124452047d7914e123445247c1945a2c7c24889128f4b124424789028f0b36ec36d47838ed6206425c800d03821f04438475791ca29ec4ec8a068e9f3b6445a474782860bb2398c5c318da317238cca6d14f91c4e2b3856914e11b86456811313111b76042808120491a1e2e38ff083af04240eb4663810a020412f42058a920812322c5691525183e14889948b5b1b84799459391de32442468b368ab71cf43eb4471966e124449343378ad626c217ec8cb091e233a173ce6d185e30c2107c45f0bd9075e19e88588207040c2d3413f86ba2162095c57302563a8a076c5b70b8616f200cc019151e00640768875108616dc2dd87050cfa1c1c339886b05ce083c53040ed81da00642db85bb0e0e19cc3318a6081db03b409f85b70b761c4434b87050cfa1c1c34086730032298444e81d7041e310c4e041d7927e1f144b140ed803229842db85bb027e1c1c33987110d2e03b416781d700322682076c5b70b761c1c339813f0e0a19f400c82fd041e03b41738ab685fb04fc2db85bb0e0e19cc3888697119200643c282fd050e12bc38485a9133625fc3cd898f085e11c419b42fd965a03b44c4413f80322b7a076c1dd1139006600c886501da0064535895d13721704087c7110d2e3b22076c10f01da006450385c10e221a5c387864511ca257417f810d0e62085409f40ed803203b436e8a0681db03b400c82fd0ab603b217ec5c10e1e1b7c17e85cb0ad22a14539835d0e310bf650385c10e0e19cc2e185a90d620bf4539835d150a299c2458eb714de2a0217ec495150903b600c895d140e03b4545410f803229aa076c4fb0ace07741964019821e006407685b70b761c1c33985a9106a2aac43e82fd110a377c43042fd90c232243a381d3021203ca156c4ff0a25043e00c85b70b761c3c32287070ce6043c0d682ad08ca071c3a38c2b14610ab600c84690359043e457878312a1006600c80ed0b6e16ec3838673108a043c4258c4310c1043e2d885b70b761c4434b87070ce60b842ba87f7021d083e2db889d0c1e083c156410f911e21dc2e18861119221f42b48d388033043c2db85bb0e0e19cc00c82fd0f0a262c62189e680330064076855b8b6212ac17085751e4d006600c8441003228a2215cebf0ed5109e2a48a768033043c2db85bb0e221a5c38386730b8600643c2855b11920b646378804803316dc00c8ad0821f119408741d7913a074c0eb410f821e03b42db85bb0e0e19cc213842b08831c4c50c442b8b6e16ec16787110d2e1c1c339889d0e8e074c08480f303ae34943898d3e83af0b842ba81d705fd109e2e1899712a222743a381d3021203cc6f889011301043e232810e83af09dc5ab8e1f04b1043e4b884af01da16dc2dd87070ce628a462189cd021e11043a3889d06ba04240e98dbc821f28a456c80ed0b6e16ec38386730b862c5c3a3889d092a04240e980f3159503b608780ed112616dc2dd87070ce624bc3c18a5a821f03b42db85bb0e0e19cc37285c30ace190c0eb810f117e209c7398856821f075c07685b70b761c1c33986e50c8622fc2b385c3148e043c46a42b1871e1552076c1d701da10ac59740ed8b6e16ec38386e50c86159c07681db1d7a075c2dd87070de226c43a78a4683af11940eb40ed8562075c2db85bb0e0e1a04339846501da24dc3ab40ed8b6e16ec38386f10dca345c32185670e0a19f434086730b8603b44a442b195b6075c2db85bb0e0e1b9468b833d0c86074c27d85670de219cc4398af90562077450f85ad11ee119c51042b18b6e16ec38386e5127211ac44a41d783ae06b212ac4670aa9075e167825503ae246c2aa859308da12bc45442558b6e16ec38386f10b8609c412a8ff111262a3475e88471d7a241c42d849510a909562db85bb0e0e19cc37285c3108220ec68b8329084e20fa0ebc2b10b6e16ec38386e50b861e942338255187225a47f8864303ae124c415425593a6095452386871d791d3e3a7890714791e9623387a4926f16dc2dd87110d2e1c1c37886731192241c4a747a5995a1e944c548a9933a22a44a842b1859e24dc43b82b1123615542c9c06d193d0ac623385b70b761c1c372867310e61bc42c982b1159d24de2db85bb0e0e1b9433988730de225bc2c9c9070b251d5e3ab89370f0a24ec77a895e926f24dc77a894492db03cc226883d823604644044757907a1d5c41c496b81e6113408d81191ece20224b4c5b70b761c4434b8713137e3b244b047e789721f9c006494992961d3c4a448bf83ba) (q (ReplayFast.packedGroup 6 0xc7e68d1c8e6b04dc31f41678b5231746a58a4b02ce34b43eb412f8b8204bc593472b91c2220c483460788ca113c25585f119c203ec2d48afb1eb6388c17283fb099217041d685390e0e181c56286b08e1b013447b444f889e03ec65346079592181c4e544fd826e0b4427e44438b52110c38385bb0b0a31aa221c6c508851ade2e385c31549113e03b82d9089d12f615e8462893f127c61a84bc85b3172c16c444f8eee073e4558157829e01960328c5d0b8a170c527872b164103ee03b81cf089e1c3427f89150a92080419a8eb301f504161a585b10fca04143e840fb8bba0d2c1ac84ff05be16c43aa880b0fca03ec0828c85123e055a348c5a1107a3a82335c5f30ddd13f62d08cae889f073c233891d1036073c38683350aca1a421b7c023071a3aca16cc2d919ba113c089873486070d8c1a88804839f0dbc16f88c900ee1e6c257866b0aea1f541b18351039e020411f87e5060604dc15685b10aa60c4c27e43038d6e00d475981d10aa5073e2ba825f0606154c0e7466b86de23240d0828a889f0b643358cdc86df232403b870d09fe0dbc14280231f32249c181c57505ba097c04284ff004616c438583510fca1d9c74781cd089e0c0a493c36f0aea0b7438684ff004623241428f99106a097a48ecf6300ed236e2448c5c919301dc38684ff11920b7c46d857504b20984011879f013620d41a88c4c91b7232403b88db034a28bc0d0819b019624164fc88b491df13fc650822303a1236e46481a508d9232638684ff06de15d416e82610e42008a41acb1d044d0dbe41a80770e1a13fc11181d10f3627e42e087070ce622d465087d506de177429c842d0a2611641478109053e241245ac73d10fb3e0c583436f86de216241ac4650f3701dc7b1846c8eef206c34841d1852e07423abcde1086d1c6629585a119ae3a82386c0770ddb17cc17786ee86cf154c3ea805106cd1b666ad822689fb1b64294430386060c4c160429585de12da083c94d0bca252a03bc10709fa0a5467c80770e32317203bc73900ed19f638c86b08b1317cc4c944fd98da2a3a083c107052a13f42db85390b1113f627e807700321294307c5b1209916262248dfb0b79059e0b384950916275227ec295020e16dc4fc897b0b7a11264cb849513010b5e4418a3d148e12642c4416d895e008c41e8dbc820f041c03b816d00320b5c224857509fa1f4a224c5b70b761c24481817999da27e42d489ef206e27720b6c465020d059e4f4879b13ad04a628788c8820f01dc00c84490aea16c416b860f0b6e16ec382867d19a21c1c36282911ca617cc0b3833d004616842d1850309fe1d9c3bb816d02f21adc08381290ddd059e59382d902ce2bfa35bc5750a06202404d87668c1f01dc22482e1106a15d400c84fd85c20c7c12c8e8f063e0c745ab444985ae240c14a89f90b6e33b44f385e513dd0b5e16b8a3c876f0d6448a42d78b6e0a5453081f314c2170c61f8a56852b01dc0d2801881db3194523407780ee1d5c03b88ab052a2ccc16c80ec852b16dc14a85bb0e0e19cc39a8ddf19b90a562db8077115621f451e8295146216ec19f87070d8a071c224429590fa298430785b7003216c42d482d705ba15d4477833514a2297c21484fd0b760a5438342d790fa2544530801900ee22ac30786b70b6e16ec38686ed076e297c65c82d6876f245445a833d076d21f603b88ab19ed1ade07689308c1f01dc43e86b70b6e183a43ec5b7126224ac2e185e48e7f044c39f4731a03e283a367c9e71bbe230a03bc46500ee236c3988a8e80ef16dc48e80770b8621f43678c5c923b2dac48bca610b8607cc62e49158a9227da094c2e50251244e2328a56920f193462e436f83d60dba482c2fd18b921f663685690522242c6c4887c8d6f29845238a57140e170c43943b7947a29441db86b702cd0a5614a8a18876f27e44d88cc7076d240e0ec87fc91ff16a447f89af16021e6c59148ff82ce23fa480c5851f4923fe5848aeb18fa27aa221c4430d6123de11388928a57154c29548ef8bea30ea475c7a3151d23966198a9c917f22fc4e1453b8a76237e0f083911235233e4f7849313cd1b8e37189a2832b34240ca82c89163021404080b91e71222e61c8c5c841f083c164487f91160e5443f48299162260c04589428dc720a457146438dc6190a465c341188d1ce62658738919313543ff47d78fae263245fc571153d04fe09f899c91770c1c3774487886a132c79b858307f6121a45acfb70982069c37548ad8ada29ca09fc56d1301005e09f80168faf122c24a897889231f5c248849b130911c646f8470913b23cc44e8c849153104c71f487996b6159c5aa48759bfa328c6fb476d90ea246a328c3fb0bd1191626a84628aaf10e432844058b8e170c55f43339daa0ccc2844197868a155a0cac43908c239f42f6415382a606540cb85ec87a32d2c2b68b0e8147101443c400f8fb6013400780a307a202fc3b6424b849616d4482424b8b5216f42dd891704961c1c3848644914f27e462e44df807a137a438c871093612444f048a5957215bc4e1489d80a2055a44aca9f09322a9a438c8b9091a22ea3f9cab309262a9a20fcaf315ce0e5457640c590e2031409e841e87b31fcc1ec415791e6029c05e815691273d1412c488f892e2c0a442c1871ae921de6dd82568f9b021c04083af0f99) (ReplayFast.packedGroup 6 0x1a0c0eb42d785ae0d142d9811307e315dc49e434594c22a3c2db87fd196a077437042fd9146317216bca611db226e464687fc84c721c44f388211185075e3fb85c1148e294438384290d8a071c22241d1934a27f4501856f0b8e33020e7c8b3118e231446688d10ade171c43941798ffa22b2089c113008e074c3fe804703a622b42c54113947a044c24e856d008e074c400414f84c6383a089c8d5008e074c52a4047808e044c0118b128227011c011811302f2053c2328b9b186e073c08681d10b8622420e8c113029e11940118047173631720e7c04700462e6c4a3892c82f3011c01188d307a229842e1865682cf171462e4113808e008c3188c6082071c346b240658b521a4c34a89010d61011e0818065008e053c0b38ebd0226171c38e8c5c8227239408983f103ae30da0b3ca0d16d633220a7c023050d044e1cf8c5d0b8a2a6a032c465008f019440d8103029e05e408980470b81053e032802302ce0952032c40d00ca172c0e74065881a040c0328023029e0a1c089cebd186e044c4bb414f9212159c0bc406594c2053c2b3806482f3332447341038ada103417e8179068a123c08181d101be24a42e081bb0e0e042437282d683a3053c59589210b761f3c27d81d0868b05e417e856d186e0fc4084833d10b22c320bcc40d02f2127424784991036053c48741798ada0fc41a2817885fb103432684bd16d6053c17e44bd8ada3172081c5b3073e23942178c7f02051036021801887e316a42c685870b0a409a1e8cc7714710b5e2cc8858808f206c2d48707008e1cc212ac4c314b508ce06f850c837b122c3d2419787f210320abc27507e1010e0ab819b0046055c0cb81bd046617cc16b8edb04a209045178285077a0bbc0d2842102b2219c18c808304aa37bc6c98e031b9e35dc67e80d300850956011825505af065c0de802302ae08cc14282df19ca135401580810eaa17746b242338af216243a88539034a1b241438c5c837b065c0118157145e33941de82df0342066c365879d01960a1c12b8f830af2162446d8754832f06f47fa819707a2055c16f879f0466160416686108467008c0ab81970a9a082c16b82870a7208ca16bc58307f634720cbc1bd1fea065a154c4d30ec9065e0ab83d1037a068416f85f30f3e1fb428781970046055c29c82870a9a082c119c1a5059a3a0c16b41bd87a2008c0ab82df0be602541428f51034a06f433585ed0b0208cc76d8241059a12dc04187bb04aa07ea119c3a1084217cc6c084d50466006c0168081059a40443f187ad06da1f2c15441bd85be17cc2528e950bda160426881bd10290f4601181570e9a0f442bc8589034a2c9a1fac2cd096d0f4639c815685af1f5c42685bc841b153408241bd8e7a1d520cbc5f31e6d055e0118157027e06f438e820c82af008c0cb82871d7a055c0de8ce50966295c37a88d4837b3d8c0ab419782ae008c7b18b9b037a0f4467284b30dea24ba0abc02302ae065c38e813f041b25ec62e419782ae0b5c0cb81dd041a23b41fa88ad0c010fd60ab82d7032e07743fe4197940e055c16b864d0986180a023c5a916d61c1c0cb804716d6329451b42d780462e6c14381bd942231720abc02302ae04fc0de897b08ca16a46598ff10c162a3c4aa85ad12ad06f609f83f505ad055e01184bd02ae0b542dd870703ba19cc75a81bd1d79055e25e864d14c211940ab4197a03e28320abc15709fa16dc4ff8197140113f62de84c38ada28f225ec02314b61194318844f850e284455c8ff10526238c7728a7888873b644a0436f8432284a196c1d913e50b5e4b0868712b10a3627d85670659097e3e781d18e0e1c1419e8b2482cf206c2b6890b10422c020abc8ed12f9041610586d0812b0b7c166832080ef020c0438482804701dc07d812f020a025427f870b00460d4445887e50559025609784ff020a008c2ba833501f6068c58e8d6500a220d404a8892820b04144fc81570a72059a0b6c6fd0f99055e0b6812f020a0edc2e087070ce603ec03b84ff05a227e45698859051e042414f864d02ae31720b6c12f020a01dc4fc88ef08ca22d20b3c5c10e0e19cc384846502cd055e24484ff085a1cf456988ef051e119422c824302121bf4440410581f60b4409781570a9201dc19a85df0446373c27f81d10512376c6c98915067a080412f8c9f042a1d8c0828cb282af04bc03b84ff051a14b42ef85dd0ba2055c236812f00ee13fc2d884c31eb6209c6a084350979055e28789f902da055c3aa819c851b04bc16b846d067a0a3216bc33d04bf27e412f416d93f21cac62e8c5302da33b2146c5c10e0e1b1438488ff098a12242e087070d8a1a042d5879105ca050444a8ddd05ad097e22181798d6e3172097c44f02f20b842ba80fb025e008c281822704be025612c8095051904be07d817900ee04bc1ad88b10b6213f4097836f02f304bc233817886cf07646c341798c0e1704384872b13f205e46378c5d18a605b60ec897a825f181c22780fb00ee04bc1b38c5902da0d8c2d885531d6613f627e880886cf04bc2ba87d5089e04bc58e82e10aea0d9c6b2412f8aa604bc303844f13f201dc2e089050e0e1c2438c867306c60d443f2852b0a72059a295c73310122b4a097c12f0c0e27e43ea852b0ba2177456e8b26825f03ec14485530c0e113c58e8225067a1704097870902f2))) (q (ReplayFast.packedGroup 6 0x17c2c942fd98de233c2bb82c116ce12243b8902b0b3a05e40a587f1020d0a5616f875505290b061608c6e842f05ec10b87b6858310ac26188cf069e10ac5a782c105fa0a4c4cc874a8857233c5b3834f0b9610ac0e9867687b30a4c2e087410dd61c421a7cb67001a07f2160caa909262ad20fecb2f09262d2a0a6c2f11b01025e123859709b100c63f282c0801b00342d882e109e6134a006c6d90962318c680800d00620e9404b86fb029a356c21d814b0cb6089c40c414d89721b64291842a812f1b642588c63167e05343864031814212c42ba803300620084436834f0fce025c0fe83d8801b003407187048e1b1a6c21546d98db21c342918cff09720fcc0d281fd0e851c36258876b0aea16c47b546d9896216c42ba86d91ed62062382c00d19fe0d5421146eb83a6282a208c577082202743f345358b5e407a23dc75903ae20321cec53f1ce1009e23d839c802b007c7ae400587de14d482b8027002a001477983748dd3017c54546e183d22f0c364c6c912a51b4e26c89a28d931b2452e8c2d13651b264cf8a5d13e911f616f85b10be6134a07dcaf514622a6414980fb03a61d0207dca9901f62b0c518891b08fa23f457a80231a1e1b242e08a0b0e211b264e88975146115a62d88c8a81f7246c57a85b108fa23f416f85f309a603ec0e98a311a1e2a6223eca3115ea0564364804703a6353c2d4847d0ad2173450b85bc8ad31b24572856915e11b2657a86c913b22ba2364c15911f62bbc57a8017021206ec54c45979dda160a14fc6730d8a0a7c2cb8b5e84f309e436446cd83a640ea364c1d904763c94696458d8b1a2b6a34fc4c5098e032a34dc1e503c600d2000c00100e119762d381c30cb9150606d881080d301a42a0853f056620da34ac06100fe0f9c7544693876a1a1e1bf86230d3e1a9c19283eb069214c4374468380ae01446b246778b161da21ebc081010e0f5a20cc5730e3501be33b841900dd19de1ef83a90e0518361bf860c8caf18dc35183ed1f260512328c253119519366b28f1504b1191600e88648c6334043a1461180b6018464b412f825e181e1ae8ea28c0703cc09746019b5a0fb46d945ad8f32207c3c085af1a5d16663f18569103916364ce827913e515262a487d08b1315d46b245858b62168428085668adb0b7418685268acf1f9439a80348a93081c1b7452b8aea07941b187d48a5315d428181e30a59149e6a88c5a8a230a643934507885e141a286c35d0255141e2d98b69188913f628c869088e711cc56f44fb8a4e14a402b873689a712c474244d1952e08ec57044cf96a2130e2498b3486433bec19044c185ba0a5225ecc9314ad127656c849315a1123e13c89b0881b10347498940881b076c0ef895087b30f6412142a985521032222c45d1e91103641c81dd108d0e6e0a18a5286df0a646af436b82720644563846283d707ac21843578da60e8a1a2cb51092a2c6a194c5c70b8621aa17eca590926292216bcb51107e2bd2119c1cd1125037e06f82328553077c6474233846606f4447428d8d3602ea126c577049a011a131c0850102097212fc5071d1e1512106c01b005a0dac6b1409d896202741ab41d780be00620e8c42d0c8905e62678d7e80bf02dc0bc805f0b6607442bb8cd10b821c1c0eb833d0dca345c34080b702f212c402f85b303a215dc05082df14c208340bd81411ed6206410b8fab15790836084867314c21dbc0ee8eb712c5075e05b805f02f2074425c8cff07e6119c072810683a302dc2f9823103a223d404a41d1816e06840cd805f0b6617cc118850b0fda13540e88b64829f0664328405f816e05e402f84b10aee40ac47a810790323a243b5405f8be602dc0bc84b105be142c0d08755059a017c2f18bfd109e143c2a6405f816e0b3428581e905be05e425887550342066c2f981d705ee15942eb88f5096e213c11184d30d06143c0e882f5055232642a6820d0416213412f8dcf1bb635c47018e0500be041c131814e83a304ec07f81d084c7098c4428d3a84c705fc0c18d5484bf347428788e91fc6155a0e8c50f0aad041e76c81d11db2076c326810683fb0e341c784b883af069405b41798b821c1c339804303a6075c37281790a21075e02181d303a30a3453041cf80661b320d7c1e90085044e46a849b148d02de00c8113039e16cc2568771016e075c16b85670b863b640d785b7136e31720d7c2d7016e075c76c81cf0ace170c0fe89bd12b622da05bc1d705ae159c2e180b70b6e074205bc2d70ace075c0e7811304be12b42b385c30b7a16ec3e78a830e0e0cf421786f1016e1de41c981ae84bf170c12f895b06de26b212fc8c7043222ca0fec4fb0ace097c2dd41d788ca073e16b85670b86073c0fe82630b6e075c4ad86770652261a131c1cf05ae159c2e182fc83fb073c16b85670b8607f47f881d1918a330450141cf85ae073c0e88263065219dc4c542638ace170c1318ebd12ad098e24d873e83a3073c16b81d103af0ca448c41d191b20a4c3a581dd113d073e0e782dd022617d471284a90aee40ac0eb84c10736069c3ff41cf85ae159c2e18263039e074476c83450b6e0a444ad8ee513c50d164ec89b483a3159c2e1874f0b6e0a4439488bd0bca22e20e7c2d704c6159c2e181cf03fa3fc40e84263846217d41a28ed904c613040d386eb090d0d1608982311a0e) (q (ReplayFast.packedGroup 6 0x2663d80291b6201641dd8daf07960e9c01781651ada05bc68880eb02ee05645e5813d1a86226c037845f060a3dac6d98da91b420fa423a826701aa002202cc059005236c4121807b805236c402ec38f1b690166014803189e236c2017c0291b6202f401784f1035500be63d805b005236c43d58dab02fa062c0c8818f031a35b46d98da91a8601ec09e8d11049e0a046d083a7077603541338daf064e0fa43158376805331ec018802f017a00a427681aa805300c40178029031e06340548d43035a04f478d8f751a2100c60178dad07c200a41ff80bd00ba135c05481a90062215c056807d017a00bc02e80a9035200c405680b30bea0bdc5e580291b5a08a402c825304a236845ab827b085502a60c68d43005e31ec09e8d11014f1194090403180ba135c0178dad07c200a41ff8c7b10ae035c018807d8152276c1d38051081236ac14a86bc80632f2c05e8029005e01740cf8c7b01ae17d417b8dad07c2018412980591af60924128803080bb02f401781ab031a350c0d68029179631ec09e8d1105021dc473b402f9b5a0f84030802907fe02f45e5815902de05940bb8d111ada03ac63d885701ae04f401d8d43031a00bc0d8806f00ba36ac192845f1b6601f46d4837300f61a94353864920ba051c6db84750f3a0fec6d7407d82ee00ec18284ef062211741af8d1b16ae013c29082531e1501be0c1845f1b65017617b8c7b01ae01ec5e5805d060a3dac6d48da10c0a099c6cf862d1a362d5c2918aba80bb014405e8e9f079e35ec8038fd1049200c66d08b571c4e367a017c02918f6035c0b28d6d02ea05dc6d683e100c202f45e584e709e636cc2f18183005e36ac0288e9f079e3f44053842b1b420924757807d1b3d00be01481651ada05bc6888c7b09ce36cc27984d700760ffc42b8dad005e00c46d7847500dd00c60148177179605d42f18c7b01ae05bc68881651ada03ac0ac8dad07c201841e183bf0ca2367c5ab86051ea636a2017c0d707c20ae2014c02f0052350c0688dab18f604f4688845701fa04840cd8ebe805f03f40148d4300ba33ac06980bd179631ec09e8d111ea636a401781a90cb60d1c0ac817102e6139c2798d6d0bc636cc0778030805f03446d580291a8631ec09e8d1108ae015401781a5024d00be07e831f0052350c5e580bd18f604f46888f531b52061402e8ceb01a606ac0ac81631b7235b4077802f1b6600c61f186051b3e0904111402f81a601e405e8dad07c218146cf86cb033236dc6d782750caa3faa014cceb031a00c430b8d1100823e246b6815b01fa04ec01482c101a60ffc6d68061005e36bc42b8ee6805f063430b8d111f1235b40ad813b01ce00bc05e814f1b521814066414f831a04ec01487b109de17c40a7403199d603446d580fd02d20a0c0ac8d110082034c03c83ff18f6016c22e845f1b5a215c6d986011dce36bc043833105163d4c6d48031031209b402b8629045e3f92145cbcb1b750a0e688836f054a063405e81a905ee0c346d484cd1bd60a5c6b6815b05d20332116cc7b007201541ff83311b5e36b442b8f231ca905a606880f51b5503f61ff885702d205646758c7b0072368407e8d7b16ae3c5c766900281fb05a40ac8ceb01a236ac63d80391b42034c02b80fd1b5e0cc4141834f0c2a1884380822d01190a0e02b838d0a4607a41b486af103103f60b4815919d631ec01c83ab07be03f2116cd9f04523b4207ac0f510a105a60688dab1b6a0e3463d816900db01b407d4169817a3c7c6d983e318f6368467583ff10ae00e406990031142186c30e866f0d7e102c20784d7011606b417b828281fb034c761808e81a333ac1da833d07fe034407e8f53045903f61608c7b00b60ed4069807917963d4c6d4828b04523df431386210d7e1c0c26b8ebf063e0c5c07e8efb02fa06347678d4304da04f41208d111882178a07ec317063e08a47be861f1b520b045e5819b0fe203f41368275048236dc2f18db90fd20fec0b48d111b6636bc2fe8d6c81fb36a40698079017a18a40038185030236cc6a18d6d07f203f43b98d58851702f4145422d9b52020c04280871ada367c1e982d30f5d034663d8da119d60f941da8623080e0344114822c87cb1a9c1bccb311b590b061f283e31b6e1fa46d942958d4e3d3211ac23f044903361138d9e817b036c67580e31b6236b41f080bd058202fc05c8c7b0f7a368414a8235087603341bc8daa893b127431140cd81c636c4066860d0d7a12763538b30887736846bd842b1d9a03421bcc38d0a46246a14ac3a7017a036c67580e31b620eac6d783b51c2e36aa05ec0bd1b5908d616080e31b62033476e834e817b02f405f80e31b6236cc3ce8ceb052a36bc21d80bd017e1e7467580e11b4208d405e80bf01c636c43ce8ceb18f603846d083e30582101c31186a71d5e0d3c2158b3106f236ac2988523071a153a14ac0e31b6203846d080bd017e1e746758c7b058208d47a3882c846b08a411a822d845a0a546bd443b874e0ed46288daa885731ec5ab84df1af50d3e68a883285fb0e1463d42c181c6215a14acfa91b3d09e622f8d4283fb2e842f14011897a07f4008849d0fe60a5413c8cac83fb31bc65682c1099e07f447684bc858311f45b342959666124c5a640118022233c63782c116ce122414a8319020d004617e82c116ce31bc46786d90022) (ReplayFast.packedGroup 6 0x5e40654007806200a400082a506fa327c01d800719fa00e46e7403180520094018836f0b62013c40481b71cde1f9469582c4800f00ec64f802908a200940188001054a142c1be81c11da6152467e8df7106608f474e86131bb63804746826503fe0dc4003403b807600942d88041038a070c6954041806200a41b78451004a01040f28585036d010601484511a360a2477b8583077900ee0148d1b00620dbc6e182c7036e3da201cce81106500c601484510062000400380c3005211442c14031810e030c04288170b060b2a014c02506fa06fc0148531040a0a94308803101060214040808719fa327c6e78e011bfa35dc0678e4907ce1aa4353863d0de6355c15f8def0302405a018c5b1005213fc01281bf040a344c3a4878b0fa211a41c883f7193900a6738802589ea008c4d184f5004600a42d88025122a080427f8451069600e421a802508a20cd410085b109fe13d401180290f1624541a580390b4a10dc10180310bbe17742e883b70b0200ec070843910a20b34020889d101901066858d19042a312a01dc417019500e64058760804b00c401d857b004a0a2401c8f50804b13d4011803b0af600c426c80250bd6082c15b82ef0dc6376a012c4f5004600a42e885f30a5e20bc16880248077012426c80410b0600ec05f80c908d206c2024c03105123bdc2c18247077a082a020cde9197a08546ce403b8be6082c1778e9480730a241de8307020900c627a80230052356c0d18eb30aea13fc10380310072096406e89a30da200ec2bd800905a100ee3688097063622ea01cc23f0da500c62ba8d5b03463592014c0850102000c2ba8acc80070204042900f00061e02012c549041100265a98764800f382c7034001807200c40ac8007031a009468880bd179631ec01d800106fa1f7c6da84f11d56040481482f71b6e00240148ceb00820e9c1e283c7011e117c0bd83050c3e36cc7c48da90d160a941754041807236d4278851e805313c41e4851e8013033c67583c9048500060128d11007600e40188159000236bc6d6832b00c201fc0048bcb0052379c0578ceb0d5a18d40b2861d1ada01d463980eb01aa17ec08a8da103aa0f546bd804f089500e642b8db1008200046d78dad1bce1ab430e80251a2200246398c7a806336b40008daf004a344400480391b6231ec42b803b01ae00c201cc4f1000e063405e81aa800f350c6d680011b5e0094688800918f600ec00380591bcd001e0128d1118f600ec01c8d4301d200046d78dad06560f9c030807f00120df442b8db5020236dc0038db3030e051479e86390c8206d435986ad07320dec3d4857d1d0e03540678da1046a33aa01cc0251a22350c0008daf1b5a0f9c00480391b5631ec3ef80491e9a016635486ad0c7a187437b81308073350c01c8db1074e0e247b74039874e00046d780bd07560ea46758dab00a21c84803813502b235b401c804181ae31ea01cc17f004a34440748dad000236bc01c86390c76192434a814708ea36cc0c8879d07fa36dc134826f1b4208fc6cf403982fe009468880090261004e0dc821c800f02f471d4001817a0004675800707e60eec2788420800f36c40038dab0012004c30980388027001c0518daa8003022463d80cf18f6001c6d580251a2200246d687df0002184c35186371e9a02d4300813104f1001e009800719d500c67818070804f127427b40138782014419880091fa6004c780807a800f001c009c38d1b69001e0038db107e60ee478e400798f6034c0188dad07c2009468880410662002430480710c96184c30a861d0d46188435f83730026009c6a1845f1b66001c6b6818302b61df4047846f074e30f2003c3311b5a00c40698009004a344402080710c3a1afc1f086130d460dcc00980271a86064c22f8db308ba021c05e8f89000e0fec06540079b5a00240128d110082034c038861300c201e46db8db500b236a413a800680b32f2c7a485191235009e00486090c7a0f8412d81451ada36cc778802680630ffc42b4025804a029c018816f19d500e66d18c7a806331ec01c80311b5601540ac80250012058c6b6805d1a8613c46d8822d10ae01641d38fd280bb00240bf805d09d236cc12d86390c92399423784751c6a36ba02ec0ef02fe00243928db118f600e4067861f1fd6023c6d783a706623f4a018c02502b2002463d84eb0061016642f80cf1ead0096012805d00dd00966d8806f06fa016400480bd00fa36ac02a8c7b1b5a02a478f811f1c7a36cc0738d43004a0512054cdb118f6035c6d6800902b205bc0b18ceb1ada00e442f86130c2a191c310808f1fd60e9c6d7885101ea039c6a1817f0cae051c3c38db280fb31ec02c8121001205640b7807c81471a8c1bc407d89d633aa03dc0a31b6101be02c846c808b2cc402283b50519016623380591b6201bc02c8db108ae36ac17e843f001231ec01f8da30c2a1a7405d8dac80df115c6d5810900120ec41d98c7b070a214c61b887a80b30164233824280b30e9c21f800908ae31ec6d5803f1b5a1f7c05d86a10c3a217c0388ceb01aa093c6d0402986560f9c827885e801300a46d8805d017a00a46d884f100121b0c0d54009805236c4278800919d631ec01c80cf017a056403d86310846090c1ee83f307ee0e9c6d68daf011e0cac30f8699073236d43d482230db21552017c1f708d9)))) (q (q (ReplayFast.packedGroup 6 0xbbc3ec8065019e166402287c90f321efc2d681a30aea03d2032c7490ae63d9c63185e1104a019436e901c80cb004403285bd0b6a0bec3e140fd800e03f43a48b8118c503f60039021104a01162cc887c804b021c042808303f61ecc7004007808a0bbc2f98025000e245437740cd8b9a315c33d82930546259c0ec89c4808b00940038915008a033429685d10ddd03360128007122a0b440228503040e002a022c025000e0b9402285750a52089c066404585a2119c008804500de0eb423940cd83461932022c40505121b8c5ef8c490dc6049c7198972800f001c02285b1038a111402281bf000e0bbc14b82d1058902762e087070e1e19cc36f84db009f03f452b404588ce1bfc008800705de0bcc17281d3004a16c40228d13019a04c429c813b009e16c46898569013a00d209dc41119b104c62d88435099635047a48de0819b001c17781ac813b169415e833b0742118a027c1e513f23174093400788ce001c27f866b008b074c02280d10022013c04e80af98ce27c4665409d8022314a027c011080a2cd46248675156617e4437404589fe140c0f282d10b09001e01280af08ce001c67287510b62116c2d3828f01a2074c14e867b0e2217040e98899166a0a845a3400783ca0a24029804f03a616c416880070a420e3c09880cd0dc606b46ea8d191bae3764679809d11320ed40228111147d03362e087070ce60332098cd2b05850336147813e815f03347378575026202bc7384131819a009419d8451026204ec1b885ee80b30a7402c413f853a018209dc45f19bd04c61b883bc819b16c468987e5006a169c0df8cef059211846724025819a0e3401241278dc61b04719866709a2273a066c35b06961f942d885250a46147427d85a7037e001c16885f305de033208fc8791ace003462441179732178a08ac6931ef9044e0df872c82170e5c7f34105878e090a007c1eb001d040626c803a81fb3ad455940eb81d6059447c40f58b5e09ac33a85cd04ee074c3448d4704b103ce0ee803a81df0b7433c40ed8956338205dc1d3021203cc01140b38c0e1ad423385528077268c4b2803b021206ec4a8403b934600ec4b280bb089225442e38c5d0b8204fc38386cd004500ee4b280ed12a2268c2e087070ce61a0475a81d301e62674206803b016503b64a889a30176262c0088cda81d7062c3ce404586fe011206ec18f06d5032606482f481a7128c0bc40d180c2298a067c55b002103362d28194817b14cc0a840bb815226444d182d512a211944c585bf108902ce0598844816b0cfc07d40b3915e268c4a8810d03762592057c34b0ebd00be01781ac815b2df460b8381182102a67db80a9033a127a054c51507f63dfa053c44d0045028e25f8c5c812f172c1254091926624941ca890c811f21fc44b407f80a63d7a03ec87109221fdc48188dc80f716c43fd4039855200e203cc1a7033e1314065407199aa0d747b3869080c3298403881f300ea235450c805914a201840aa407180c2291c02c8a510b821c1c24685c518bd01762d88cce80b329842e1805919ba01845238a3d0932317202cca61094601c42d8806100f223540898907066e01ec52b805d0ee20164514407b94c201842e080790226241c19b87110d2e128c03885730b6235bc5148fad0b5501e62e087070de21a0450c8a610b86128c0388061148e003403a89b10432334c1c985610b0e16542f282db0cd2295a038ca5b00e2295c03c846901f501e60308a470b821c1c372834314c101c60308a4709262984312894680c3018451e846514ae125448b406f9a1a3172030c07114a201bc52d806114c216cc02e8e2f136228642e087070de218cc2ae407180de29842e1862508ca295c2458c5c80c301bc52d84ad0b6602dc530806114521dc41de89b1143215ec10c840d0c8501be037835d0b821c1c33287950d2211340e9800d1362298450c847d190e08ea037c465002e04241ae857311aa12b452b849703d6170437a87070966193c0ae8161028202240d987da80c3244c46a805900bb16a41d3878f0f2617c42f98a57145201bc15285c10e0e1c3c388864f0dbe1a5c02e88d5092e39b41d684e105fe062413383e301b23ae47888ecf0d1e1b5431082ed203e12ec08b814310c2042c59e82370121017603885f30b821c4434b87070de228a42e9806114a210bc26583ad05fe0b9413b805c80e301c42f880110b52170450c87070b8e1ac403aca610c4a003419b40718ba2174c2f985f114ae004403888d5086a1704383870f0c9e1b7c0e382e680e328a446a8a470f1e1e4c5288071054a17041d687070e1e1c4432786c50dbe1a5c0768d451cda0bfc19e83ff07c6036425a826707b63ae4044868f0e8e057a038ca290882281a037c5f30031018653185f114ae17cc514848b0b821c3c36f84e107fe1c4434b87090b8a16a430582ff04ee29843c1833680bb28642f7847f0af6041c1c98a6113620cdc2af4059875a170417284790e1d012609d80ff0aad01060fa8000807712c417080a1042e1b6a01cc84910ba0764420403183d200c44f98a5b05a200ea018c039081a010401889b10b1617043838673207e2292018c039008210340f48289009228a4247803080933b6401c40418886254201dc2890b1a0d9c4ce403985121b8c0f486c900630b446c34029886a06842588d610296) (q (ReplayFast.packedGroup 6 0x16ec38386731d6a074c03280ce81c3248c4ec84671645037652889eb1db22d02067c007003101962f885b100ca008c2d185010df21cec67440bf817e0672060cd490f81027e0fc80468137008c1b08775014d024e088829e812306343fa408f8e8a3f9a032c4190045015651f88d7011626ca028c0510b82208a028c7b90e0e1a0420080611045012609085b31ccd00d60ec803a80673b64068401d98ae0342004c00908ca4104005842d0346007400c85f31a9200242d980330aea0b3425b8dbb0ad900ce005801d003200be0d185f31a92002402385b3085a39140f68467123600740d1800b003217cc6a48009008e119402b82cd00690026005801d003217cc0d187d31a92119c0eb84650b821c3c36f891b003206840cd80091006347c3ee4009803216cc0048a230092074200ec00b003a1ce400e84af08ca119c00581a3085a00bc1678d010c6200cc16b87c7013637fc20f86fd08ae12bc0f88148806715dc050823909720d341d2402f803a12bc2328467001616cc307877104860b5c2aa82cd1c05007623284670346329c2f98d490486002c21681a3194e17cc6a4846718521f1c019801f003a0a6c47485b308ca014416682d71ae637fc6908091005e023a028c5a71b76008400d801f03460154029804d0b12095c28482850a760022019c00b059a068c65385f31a921194233800b085a16cc6dd8243006615d448d88870df900ce0d184171df6149a017c10d0736286a012ced704c1002e233800b017a10b4012846500ae014c10f82430aaa03f2012c42d0b6602f479f800b88ce0094216803308ca0304017800b1d420a9c289804701c2011c07a82bb05ae0192005c02f018200cc232802500160144021851305ae019412182bb1c05019676f84e51a6e32ec6b5813d1131014601785b307e1002e00580c1005e068c012803308ca10b42d980f5095a15dc10f866300a20dbc0784051834615dc3318301190203c2017c0c100661194216802f0bba116408282d100c900be0198465005e024c00580bd00a20094232842d0b663f641b480a10359024e060800b04be2b32005c0bd0aa200cc23280bd004a068c21685b3012612b42bb84310a26352428481cd0396096436d81ad06260c3c005409388ca02f4121891b017a00942d9851306660782019c0330aee02f4012842d0b66024c7ec8b9f08ca090c06080fc812702f401985770a9603ec232838b10a900ce04981a3017a009421685b308ae144c019809f0392142429e8455019e0b0c11382ab04b1033e15b8100813f024c01282c90a26370c0d185b308aa0c2c2f14033804a144c04981a30b6600cc28284550bc6027c6e1802501b9027e01285130a0a00cc103409388ae033c09b81a3085a16cc04984ad186a027c08e40938126040a070c243024d033e0608465017a117c06780e119fe03aa080c87501f503ae12188de81c300942d980e101420d5a070c42d0b6636ec56640cf823612bc09c8137017a009421685b315a6247c23f81b3067205ac0e68acc813f12b404f40c18aaa02f623380bd0aea068c33180c1026e0c0c3ea40c18346009428980c10a0610b403d80cf08a61a1406ec20706160b22067c467017a15d43ea40bd804a144c28e84650a36079423380c10a02140c0d180dd019e3f1442c80bd0d36392c05c841d01f902f605e851081bb14742ba85b3095e1a441558262819f03041688025085a01ec2ba85b30e3e11541808e710591030623380250a261404281842d00f6068c2d980c1094e12b4067852b0acd033e2ba80b90186198c20e851d02d903060d185b3004a10b403d85130a0614042ba852b0182159c02e86dc818316cc012842d00f618fc09b85130a0614042ba852b0ace40ac067409b99a6023c6ff4093803e08ca01ac555107500b6147813e804b0a5c0d1802500361194016805700a21a0c2e88227082e095c2ea830d0cb500b6012846708ca00b402680930136218c017402d804a119400d842d0b6600b4029811b035a16e443b402d804a119c23285a30e16006c216802f08b216e42ee80dc804b11940168035004a340421685b301820a5c2d185e90bda160c7a48756818303042ba8297173a00d40128d0103221e743de8f58818300d40168edb035900d601284c101820a5c14c8025006a0acc18c81cf08ce155408040dd852e068c21685b31b762ac2060c5a30aea009414c83030a5a068c0168d490fa615042d98e8b01c238dc0988de0804b00b40d180c108ca00942ba87d31df6098a012c1a3005a35242328c590e7a119c2aa879f061a0c6401240458bba07b4331402d88ca17440d1802d0fca098c18f8c58805b174c2e881a30b6600b47b5804503d62e7429340458ba617442d9802d1ed601146a685d1052e068c1138ab0808b16cc2e985d1005a3dac0d1842d02de36ec12e402d852e00b40a185d10b46068c2d981ad01d603740b78045027206440c782c70eae39c206ec5d3035a050c2e881a3085a10c409d80dd026a011632d804481d7174c14b81ad0ba2068c21685b31aca1e1414080eb0275050e18e82d0827f011c62e85c103a6417c12a413b9a46341462a413182720af415a8320824f0b5c70140fd83c203ea07ac04305ae090c6cd8cbb1b8e084401d40cf98b200d2032c84301f5016662e859100b101165ce825c800f001c81080fd05ca) (ReplayFast.packedGroup 6 0x292015c02b061a006c014860f05ba15d401680231e4209841e680ce805b006c01481e30c1e00b40bb82271d4900b601580290036078c16e857505e2089c12e8e4f0f3900ae015801b0052183c01682cd1e3500b601482850be617ac2f68033003600ac16e85751b0213542c186cb0106020404387bb059a198c21381fb01ca148c1e9816c8057006c014802d19ca12cc05e802a805b17cc00d8007005203bc2364029803600a4016847d0a7200bc7b1800f0022317405780d0805f00a400d802d08fa00bc007c01700fe003a017c53900fa17043838673005e317465480d102720764093402f826a3172007c5730d6a029c256860306ba003a016c02d08ca00b44fc80290a7200bc26281a5012e3172017c02d005e08c43f58f5b005900be7b1802d805214e401680df114d00b6014801b00460b7c1578e6f1a7a00b467284b3016200ac2578341100900ae00d802303a600aa016c0290036008c0e989f90a72170438380610ce616a414e82910cf900ae008809c803717cc0a6802f035e006c02f802b005a00a441882df0be601145a28065021200e2032c02d0be600bc00d823111ea068403287ed012901962f98045003600cc18480c9054e0d4c287876c808b00bc00d802b0052017c4188011111500e662e8a7f0e2a2932017c02b0036017c01680290be600bc0d08f510bda12cc36580090022106c40180390baa206201cca57166e2c2c4468b4908ee2ca2019c5ed07fa17aa017c02d003600ac7fa805f00521704383802f002200cc08382870a6a0182019ca65142a2ab455188690b6e16fa015c1a50059006e01681a5005a0b7c019803900ca00ac00d80450ea9019601c802d19ca066c1de81a10d9600cc51787e9144620642a680430842073c7cd88de807300cc2e0870f0dbe1c1c3398ce5096601ac00884da8067170438786df0e0e19cc67284b3005a00a400481af00d6136c2458032805b00a401c837d00ca00b403b805f1486119c0344077805a1bb2034c05f08f616ec38386730d8a1f84034406b9056013a034c425148900b601c8469005a0bbc02f85f300d20b740358b4500ed01ae02f802908e200e41be816700c901a601682ef00be00a4238803906fa01942e2888a805b17cc6c085f30bd61604014803906fa01942e2806905ba01e451187f1034e01ac06580db08ce027c0088e89039e3f5c7cd88df073a00b410740798f3e408c126866280d70b7405c83f480d330e42f985eb0b0201a4014803906fa01942e28d0708ce018401485c10e0e071c3398eb7014501a605c82311ec606aa01cc03900d617cc16e8d4900d20ef402f8077925e01844ec8b2e80d700a403483bd00be20c42f9803905ba030402381d300ed01a62aa8069008e01ac0e7885b11bd01ae1fb8f1c80d300e416e8555123615dc034831917fa1b1c32f884280d300e42bb82dd04c601a479483f701c61ffa034c03900d2339427380e080d3155448d82cd108500e603080790dd201e402f80690ffa0a44521806b1b1200e2065c79719c901e61de8a2f0b0601a60348f63019601a41188078819701a426280d305ba131c0d380cb0056006c022879f049a40aa069c2dd005217cc02f80d30183030458240d380be00a441880d30f4e204c7f840d380f201a6014806900be11c403085c10e0e19cc014805f10621f8462e847b0aca0a1c61c85b3127901a62f980290aaa034c67283bd05de36fc0a9853904be11b4070845b0b6630e403481fb0145034e22f8ce480ef01dc62e4029899600a203bc0d304a900a6014807719ca017c09880a9020a04fc0a081b3028a1d740a141458022113a09fc105005201dc672805f026202a42f985ed0eca0b940a284a5028e1d7409f414787f613220a2c047173605140e980d38ffa1c4c54440778be6128c3b8807701a504160148ce500be04c42f9878d020a128c3b880d38b3a034c24085ed0fda0a147eb81070dcd0416672805f026228142db8a110152295c51c849507a216f2014c13119ca017c50880a90b5217cc118810502860504014874d0af2264c00885ed0b9a0b94344814515ee28120a2ca110b5217343448ff11bba2992014c0290209050e25285f30eca120c1fd85ed027f06843f641058262041421a84a3062904ee4418eb5117d04e62b586cf0f4504d606887fd11d504c609a81310ea2132c21a81390be613fc24341398b6219742314131804604c4054813906aa11b209cc023094615cc23e852d0b42194a098c131004611f461441318be604c442c8525132630a2098c131026b1d4439c413196d212843078f5e814b316c113801f014a0092097c12f09fa029a096c5c51ea9049e46089d913c90176254805c820b07a4023405180a21d6a081c051087903f6028815681eb014420140f19632277c10c8aa081c3002c23640cf8a52089a032cb4700ca033c07d40dd93b22c8a067ca51019e0384019ca510be611f45a08889132200cc47689f113d61ae459140cf955e11a40218b091676125452881d315fa19d2032c06514a22abc07d80cf165617c407880f51682037452840f58046074c3d040f1961204b42b889eb08d603b4075cb2313b2248a067caaf14a203ac067812c81d72c2459d84950cea074c0118b4101bb3af401d406580ca29445578ad501ba002459189d907b2248a032ca51155e03ec3a48b430b6a))) (q (q (ReplayFast.packedGroup 6 0x3cb2019c5b103d214c4019853f1842305c5e182150bfd00ce07d859b071a150a012c5b1004e07a40098531000a00cc29f8555004a0df40328c1480673cb41c880fa804b009429885b10b36150c2aa837d006630646098bc507d63c1c02c4033807608545de80331775009e0098531000a16c40138b7d0a7e15545bf838d16f62de45bb803387d61aac36b857e804f004c00285b100b6009c60a8c170a7e155460c837d007608545fa8bbd0096044c748807718122e346018bab076a061407a4027802614c400280290bb6175c013853f18423cb407d8391009609845e18eef007a016402f8c1c804f08a40098531000a16c42cd85430aaa0df40218065004e304c01f83eb0d4a1ab4310861d1efa01645c981131789009e1f08029000a27b400985310bb216c42ed85cf0bae034401d8215008a2edc5f9811300663e2c5c48027022d011611482cd07c216c415b82bb008a2e8c5d4811300663e2c5c18b95004f043401340458b6201445dc8c0102260112028c26900b6061407e80f5020601442a38c0f074e0c8c63a8c0a80cb00a44f68c23181a09a40288bf9059a0adc15d8c05030a2eb2021c0290bb6175c025826104b23bbc0218bc1183600f454380588087010c5e28c1f007a016402fcf071dd1010e70f8269007608545df8bb70a8e086c15d8bb9030a2e8a009c531000a00a42ed85d717da2fac5b9853f01ae2f9c5f7838300ca019c5c3801304b2387c5f0821b05762f8c5d38275030a01442a3805f17c9004e01480050a622dcc5f68be70a7e2fbc5f58067170e01945da85b100621b2402183a700d201ac5f28eef17d23ba471586a517b61984009406b81ae0fac35386bd0c1901a60148b73007a00145f58be7070603ec06b8531071a2f9419283eb0d4a1ab434e861d0692076c039406780522fb45f58065176a0e0c07d85d90b62176c2eb808904c200c43648043071a0f6a032c0290b62012c317811303d22f9401b8b870452045202fceef17d1012e02b862e800b0014014804b00be0df41c4838f004a30445be8bed1786305c02c86130d463d341f683ef184a179c6134059842a3792025c04b16fa0e3c786404b809614c4014805900be0df41c4838f182e30445f68325042a03547bb86130d460dd472483ed183a3094043879680bf16cc278846c80b300142d882b11785012e2e786ee804b01645bb804b16d90016012806506fa017c01485d90bb6173c2eb806700d22fb46088c17007e0c9403581fd000a2ebc03b8bd900de185482d4077805216c42ed85d7037e0aec70f8075956207a2037c02917da035460b8bd9042609cc613809117ba3c1429b82a501ce3aea035c02917da03542d885b31d5a023c0908bd91fce08a40ac905b01ce185429b862117ba02341228b90800b00a45f680d5027a31cc3098637000a0a940994005982e01ac002838717b1001609e802917da035463986130cae309431b80e9042600147c08c270bce301a035c59b1cea1512034c38f00c9019e032838f16f9019607d8f0d0159009602b80290b62176c2d985d703d2073c7c6836d0792009202fc5b105622ff202cc03f007a2eea019c0530c5d00a675f859f006600a47a98ec4808b019c5c5402980663afc2cf8059008a16c42aa8033057e3afc15d8029008a2fd429f8bff17e20a9417b853106fa3fbc354868d05d6117c5fd405986320c3416140459d7e0c645fe40339d7e18640198029050a173c09440339d7e16c40f480450d920c645db40298b62153402c8bfd060e173c6c08059008a017c5fe83070052173c01987f080bf16c4370405985a22ff2022c5b3005500a62ec85b10b66021404380c3202a2d745ee8c1d0b06204c6138559102e207c3f78a610f6a1fe440785b5052600a201cc7fd01761c52016c465005500a62148028805700ac00d802d035900be696803a805b00ac016801101a2170438386c5015e31742c786b716be0ca2016c02b00360044016806f0b9200ba016c0390056170438386730022003401181d3005a016201cc02b0b821c1c3398011008a003401181d3005a00e2022c5390056006c008802f8b821c1c2d486b101a20a1c655827101260f64553402b88d200ac0178019095617c4670891b005600bc1be84ab0be23384054804505c219141b28123014223ca022c37d005612ac2f8802f19c20b8402280bf0d3e152c39781e0808b12ac3aa402f80321704054801b005e011402f805d80ba2b5202fc5c1091a2b4402ec10f0075011635d89e6805f1704383802b015216a40178a4f0d6201d4441402f8b821c1c2d4802f0b8a02bc358402f805e01742e08707005616a42b985b1098e17c40548e23008a3e0c627405d8b821c1c339802303a60172022c413033a0fec4038238805f006c018402b803600ac01782e31a6200c2017c061008e074c0548045005e19ec38885c0808b00ac022405d8276314a022c04703a631a201cc5a90d62314c527402f96c63ad41cf402d99ba3ad40f7402b803602a429c80190b821c2438385f10b52068c015804703a600b43428489005d00b62d482870d6219dc488402b834615dc698802d005623e457d402f85b2182a016c4a9041a10541eb402b898a15dc26380a90d3e104c04c8f95115100a624684f88033006400dc0290be6006c01580ed00ba183c16e857509c6069c6728f5b1fea) (ReplayFast.packedGroup 6 0x4440464003801a00fa000c003001e000400480d10032077c02e874b0045000e00082cd000a119c00184651f8a02041218e02800b00041668003000a023421684590a32119c2328fc50102090c0008149008a03fc75d400588ce000c2328fc50102090c00080050a460b340494005800a000c7e28074800b002c002846700063f1423280d1002a002400c40158102090c045803519cd002e2578072800b119c2ee87d5000612bc7e287208007119c000800506ba000c16681008007000c0058e5708ce10b403d855280170014001805308ce10b40048119004e01c2002c109000200244fc84651a1a006c0438a3b01a1000e233850d08ca119c0028455000210b4121808100063644005807b010a0024068803701560104041809c8017001400a800101f20a6a002c96b08ce002400080230056119400282cf048625ac040810917ee01b4023400580120004118846708ca25b4121808108ae024c001c2cd00030094005842d011a007c000846506ba0d441ac80950102000c27f8039044610cc0f3807d00ca1dfc03381d91b05000e0408553013232ea000c00308ca007c012800b085a00042ee857308ce116408e8049026e03dc27f809f0086023c0024001804a10b4005801f0002119c3ea4003801610b400f800108ca002c6868467004a00ac2168ea1021204643ea812b00ea000c28b8029051e018c24a801c8007000c13e401f804a10b41b1805708ce00941b1801f00a604ac2328069001601fc084804d0046170c121808100aa0224068401f8016007c1128465004a0d8c010808d085a3f1422c82430bba01bc048808f09fe0ab4296807511e20ebc15a80c4811f154c047409f885a065c23140939bea326c0498df880db021c04b402588ce0234005802503d2155401d806d18f10276040824319f5026e05a8b10811f008c04082431ba638641ca808e813301b401d40978ea6018202dc06f00b502561ac884a81270e0407d409188de0e8a002c485000901de252800480df1284002406b886a001202ac5af00aa2e3a034c06b08ca01a2035c03d093601ca034c063092e01ca01bc03704110176149829100b9011e03b8a5700d201ac023806f092a3e42027c4cb000901060ec8041009d003e0078b54811f003c0784055801e0152046c00f1131022600780cc810f003c1a24003801e000a042c00f16b1020e00788288103003c16b407f801e312203ec00f0f3101e60078ae280ef003c51f4075801e2c6a039c00f126901be0078a2a80d7003c50d4069801e2822033c00f0ef50196007878080c7003c5a84061801e2b0202ec00f14d1013e00789ba808f003c4d9403d801e2cd2018c00f1acd00b608887528057003c08f4023801e2d6a00dc00f1521006600789fa802f10bc002400f8056003c00d80090061003e0158009002e00ac00c802303a6003c2838005005a295c0de8c68802f00ac00c8023002e014c004842d0001008e05980468033003c01580190136008c35a873d025d00660e9802b0b821c1c3398465009d003e0158009003600c400780190b821c2401585a9007a008c4fc850700b900f601584af1ece01c4059857309fa39bc21685630079003e2e08709005616a40308005025a30e400789f880c300ac00d8507008e02cc018405f90b2001202ec12d0009016e23f800480b306cc002405782363a82028c0a9000900060008c44809700046dd4045800234aa021c0011cc100fe0008770807b0004405403980021c8a01bc001039100ce00085e2805300042d3402780020abc0f385530386031a006c4a3000b00cc5a08005004e2d1c2e087070ce6003401181d300522942013c9eb168e1704013805c806700cc01d81dd14a100ce5288b470b821c1c33980299d6a2aba013c01b168d004e2b78788800b29440028b470b821c1c33989eb007634b45574005804e00140058012804f01845a3401381d62d1a002c005168e02dc5a04005968e2944540892300720372000c03b006e009c0098005006600f40008b7b16de2dd45b8826501b216c40f482290a623e5c16682f7054a0cbc32c866d04fd00062eb80290bb616c40f48ab1003e09740e783970a6216cc02d89ed04262f545ec8001178e155401f810b05a22e5c09e8ba5071a0c2422f8bcf17a22f345eb83e107d6062456b403f86fa14c401f8bcf1b46184c35183eb17a100fe2d885b31dde3e6c5e88bd301423ba409286ad007e2e5a01ec037005216c40098027000a2fac5ed8bc917c22fb42aa803d071a2f9201fc61d18e500f6298802917ce0fac3558e7f059a0a941974037800a00a42d8803d03d2070476982291f1a00dc02b803f17d62e1c5f28f7d076a2fb43438be6807f00ec01e81c11f1a015c01b85b103d208a47698013000a00fc1098bd5170a2f3c5ec8f7d076a1a1c5e8403f800a00f476981c11f1a015c01b85b103d208a45bd8b6116ee3df41da8b7d0d0e2de201ec013007600ce019803d16da084c5d9403d842a018a019c02916e62ed41088bc8804f004c01485b10a9a2df45f68bd9042600ea009c0290b62176c2eb80130a9a40245be8bed004e00cc5e18259042a2502019c0290b62176c2eb81bf00e9009e2d8822903d200a45f68bc304562f72009c5b1004e07a40098b6d004b034401d840d0659004e01e8027002600140198024807b00142d8837d0aaa)) (q (ReplayFast.packedGroup 3 0xc437f860b1cbe00bc00c4007800a01842e3803101a2001c01e85f70119001e00284d701a2018404380310b8e16bc00384b308ce020426e4007800e001426b80d100c2021c01885c70526315c084805f002e16bc38b867f00b2016c0a08c511bba0fec17285ee800f001426b80d100c2021c01885c7052616bc2e686970e2e19fc03c89a900ea000401e809b000e03cc0074007801600640d1806101a20a4c01880050b8e135c04389a903a615d400382f90035002e03080d1052600c400285c709ae021c4d480130f8a003c003801a800b018403a80d100c60144000803d08d2001405a844680130b7c03b8032800b) (ReplayFast.packedGroup 2 0x40688003011a00f403081110ce20142001c08d002200f400181110056025a001c061011a00f40888011000a19c4016807f000606b2002c02300c203441498001007a01d400280070be600ec110800f0aea0234641806b009e0024025856d0bd9001606880610b8e001426b80010022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24731 : (runProg 6 (evenMask 217) (s24731,get4 s24731 0) p24731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h52 h56 h64 h68 h76 h80 h84 h87 h90 h93 h99 h107 h108 h117 h120 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24731 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4650,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R Z5317 u90 90),Z943,Z943⟩,⟨Z2031,Z6570,Z2031,Z2031⟩,⟨Z3322,(R (R Z7757 u28 28) u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4862 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1207 u56 56),(R (R Z5485 u56 56) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2344 u125 125),(R Z6813 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3591⟩,⟨⟨(R u65 Z428 65),Z5004,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1633,(R (R Z5714 u56 56) u120 120),Z1633,Z1633⟩,⟨(R u121 Z2541 121),Z7011,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3835⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,Z6030,Z1822,Z1822⟩,⟨(R u127 Z2868 127),(R Z7499 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4722 u56 56) u120 120) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5342 u90 90),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R Z2080 u120 120),(R Z6682 u52 52),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3373⟩,⟨⟨Z293,(R Z4909 u84 84),Z293,Z293⟩,⟨(R Z1312 u28 28),(R (R Z5540 u93 93) u124 124),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2380 126),(R (R Z6847 u28 28) u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3641⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5032 u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1654,(R Z5764 u117 117),Z1654,Z1654⟩,⟨Z2599,(R Z7132 u28 28),Z2599,Z2599⟩,Z3878⟩,⟨⟨(R u80 Z798 80),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1921 u117 117),(R Z6162 u52 52),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2961 121),(R Z7578 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4762 u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,(R Z5374 u90 90),Z1106,Z1106⟩,⟨Z2141,(R Z6726 u68 68),Z2141,Z2141⟩,Z3430⟩,⟨⟨(R u71 Z324 71),(R Z4933 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1389 u123 123),(R (R (R (R Z5584 u56 56) u93 93) u120 120) u124 124),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u127 Z2430 127),Z6885,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3703⟩,⟨⟨Z599,(R (R (R Z5070 u56 56) u84 84) u120 120),Z599,Z599⟩,⟨Z1724,(R (R Z5825 u56 56) u120 120),Z1724,Z1724⟩,⟨Z2652,Z7210,Z2652,Z2652⟩,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨(R u65 Z843 65),(R (R Z5231 u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z6382,Z1957,Z1957⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7613 u99 99),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,Z4442⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1128,Z1128⟩,⟨(R u107 Z2228 107),(R Z6753 u68 68),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3519⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4959,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u126 Z1546 126),(R (R Z5648 u117 117) u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z6911,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,Z3763⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z5109 u84 84) u93 93),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1757,(R Z5954 u68 68),Z1757,Z1757⟩,⟨Z2744,(R Z7272 u99 99),Z2744,Z2744⟩,(R (R Z4112 u56 56) u120 120)⟩,⟨⟨Z885,Z5269,Z885,Z885⟩,⟨(R u7 Z1984 7),(R Z6494 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3209 126),Z7707,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4542 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4662 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z967 u84 84),(R (R Z5325 u90 90) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2052,(R Z6602 u99 99),Z2052,Z2052⟩,⟨Z3326,(R Z7769 u99 99),Z3326,Z3326⟩⟩,⟨⟨Z247,(R (R (R Z4880 u56 56) u76 76) u120 120),Z247,Z247⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5495 u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2348,(R (R Z6829 u28 28) u68 68),Z2348,Z2348⟩,Z3596⟩,⟨⟨Z440,(R Z5008 u117 117),Z440,Z440⟩,⟨(R u80 Z1638 80),(R (R Z5729 u56 56) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2556 u117 117),(R Z7061 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3860⟩,⟨⟨(R u7 Z725 7),(R (R Z5153 u84 84) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u108 Z1855 108),(R Z6062 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2940 57),(R Z7515 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4737 u76 76) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R Z6713 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3382⟩,⟨⟨Z297,(R Z4914 u84 84),Z297,Z297⟩,⟨Z1358,(R (R Z5549 u93 93) u124 124),Z1358,Z1358⟩,⟨(R u126 Z2388 126),(R Z6858 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3647⟩,⟨⟨Z493,(R Z5038 u117 117),Z493,Z493⟩,⟨(R u1 Z1668 1),(R (R Z5771 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2608,Z7147,Z2608,Z2608⟩,(R Z3903 u84 84)⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5197 u90 90),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1925,Z6202,Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4778 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,(R (R Z5380 u90 90) u124 124),Z1112,Z1112⟩,⟨(R Z2162 u44 44),(R Z6737 u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3443⟩,⟨⟨(R u71 Z331 71),(R Z4939 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1393 u123 123),(R Z5604 u117 117),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u107 Z2438 107),Z6890,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3712⟩,⟨⟨Z625,(R (R Z5077 u84 84) u90 90),Z625,Z625⟩,⟨Z1735,(R Z5839 u117 117),Z1735,Z1735⟩,⟨Z2695,(R Z7225 u52 52),Z2695,Z2695⟩,(R Z4018 u76 76)⟩,⟨⟨(R u65 Z851 65),Z5241,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,Z6406,Z1963,Z1963⟩,⟨(R u62 Z3181 62),(R Z7632 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4464 u124 124)⟩⟩,⟨⟨⟨Z159,(R (R Z4820 u76 76) u93 93),Z159,Z159⟩,⟨(R u7 Z1139 7),(R (R Z5429 u93 93) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6759 u68 68),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3545⟩,⟨⟨(R u1 Z389 1),(R Z4969 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1574,(R (R Z5669 u56 56) u120 120),Z1574,Z1574⟩,⟨(R u80 Z2489 80),(R Z6957 u52 52),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3780⟩,⟨⟨(R u80 Z682 80),(R Z5115 u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1761,(R Z5959 u68 68),Z1761,Z1761⟩,⟨(R u62 Z2780 62),Z7278,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5285,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6510,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7732 u52 52),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4682 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R (R Z5332 u90 90) u93 93),Z973,Z973⟩,⟨Z2057,(R Z6622 u52 52),Z2057,Z2057⟩,⟨Z3337,Z7809,Z3337,Z3337⟩⟩,⟨⟨Z270,(R (R Z4890 u76 76) u117 117),Z270,Z270⟩,⟨(R u57 Z1239 57),(R (R (R Z5506 u56 56) u120 120) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2358 62),(R (R Z6837 u52 52) u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3613⟩,⟨⟨Z456,Z5014,Z456,Z456⟩,⟨(R u80 Z1642 80),(R Z5739 u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2582 u52 52),(R Z7097 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3864⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z6094 u52 52),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u57 Z2944 57),(R Z7526 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4745 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1083,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1083,Z1083⟩,⟨(R u121 Z2117 121),(R Z6718 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3388⟩,⟨⟨(R u7 Z308 7),(R (R Z4919 u84 84) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1365 u28 28),(R (R Z5564 u93 93) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2394 126),(R (R Z6866 u68 68) u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3661⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1692 65),(R (R Z5780 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R (R Z7156 u52 52) u99 99),Z2613,Z2613⟩,Z3947⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1935,Z6245,Z1935,Z1935⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7592 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4786 u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1118,Z1118⟩,⟨Z2171,(R (R Z6741 u68 68) u99 99),Z2171,Z2171⟩,Z3454⟩,⟨⟨(R u7 Z337 7),(R Z4945 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5614 u56 56) u120 120),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u127 Z2443 127),(R Z6894 u99 99),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3737⟩,⟨⟨Z647,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z647,Z647⟩,⟨Z1746,(R (R (R Z5850 u56 56) u120 120) u124 124),Z1746,Z1746⟩,⟨(R (R Z2716 u84 84) u124 124),(R (R Z7250 u28 28) u99 99),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z859,(R (R Z5255 u56 56) u120 120),Z859,Z859⟩,⟨Z1971,(R Z6422 u99 99),Z1971,Z1971⟩,⟨(R u126 Z3201 126),(R Z7660 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4502 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,(R Z4828 u76 76),Z163,Z163⟩,⟨(R u7 Z1146 7),Z5458,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2300,(R Z6794 u68 68),Z2300,Z2300⟩,Z3563⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u127 Z1589 127),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z6980 u52 52),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3803⟩,⟨⟨(R u80 Z690 80),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1771,(R Z5982 u68 68),Z1771,Z1771⟩,⟨(R u62 Z2792 62),(R Z7341 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4162 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5299 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z6534 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7741 u28 28) u99 99),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩,(R (R Z4578 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4700 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),Z1032,Z1032⟩,⟨Z2071,(R Z6650 u99 99),Z2071,Z2071⟩,⟨Z3355,(R Z7835 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z289,(R (R (R (R Z4901 u56 56) u76 76) u120 120) u124 124),Z289,Z289⟩,⟨(R u121 Z1277 121),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2365 62),(R (R Z6842 u28 28) u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3620⟩,⟨⟨Z473,(R (R Z5018 u56 56) u120 120),Z473,Z473⟩,⟨(R u80 Z1649 80),(R (R Z5748 u117 117) u124 124),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2589,(R Z7118 u28 28),Z2589,Z2589⟩,Z3874⟩,⟨⟨(R u71 Z748 71),(R (R Z5176 u84 84) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1894,(R Z6130 u28 28),Z1894,Z1894⟩,⟨(R u57 Z2948 57),(R Z7547 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4308 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4751 u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R Z5367 u90 90),Z1095,Z1095⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6722 u68 68),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3424⟩,⟨⟨(R u71 Z318 71),Z4927,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1373,Z1373⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6875 u68 68),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3689⟩,⟨⟨(R u107 Z538 107),(R Z5060 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1704 65),(R Z5819 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),(R Z7170 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5219 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1951,Z6366,Z1951,Z1951⟩,⟨(R u57 Z3033 57),(R Z7598 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4411 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z4791 u76 76) u90 90),Z88,Z88⟩,⟨Z1124,(R (R Z5401 u90 90) u124 124),Z1124,Z1124⟩,⟨Z2187,(R (R Z6746 u52 52) u68 68),Z2187,Z2187⟩,Z3501⟩,⟨⟨(R u7 Z344 7),(R Z4952 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1471 u30 30),(R (R Z5635 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6899 u52 52),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3757⟩,⟨⟨Z652,(R Z5096 u84 84),Z652,Z652⟩,⟨Z1752,(R (R (R Z5866 u56 56) u120 120) u124 124),Z1752,Z1752⟩,⟨Z2735,(R Z7258 u99 99),Z2735,Z2735⟩,Z4082⟩,⟨⟨Z875,Z5262,Z875,Z875⟩,⟨Z1975,(R Z6442 u52 52),Z1975,Z1975⟩,⟨(R u126 Z3205 126),(R Z7692 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4528⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1193,Z5467,Z1193,Z1193⟩,⟨Z2320,(R (R Z6804 u52 52) u68 68),Z2320,Z2320⟩,Z3569⟩,⟨⟨(R u65 Z421 65),(R (R Z4988 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5710,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6995 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3824⟩,⟨⟨Z696,(R Z5140 u84 84),Z696,Z696⟩,⟨(R Z1790 u43 43),(R (R Z6002 u68 68) u99 99),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7370 u99 99),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z935,(R (R (R Z5307 u56 56) u117 117) u120 120),Z935,Z935⟩,⟨(R u71 Z2018 71),(R Z6550 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R (R Z7749 u28 28) u99 99),Z3318,Z3318⟩,(R Z4636 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4652,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R Z5320 u90 90),Z958,Z958⟩,⟨Z2035,(R Z6574 u99 99),Z2035,Z2035⟩,⟨Z3323,(R (R Z7761 u28 28) u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4864 u76 76) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1208 u56 56),Z5488,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2345 u125 125),(R (R Z6816 u52 52) u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3593⟩,⟨⟨(R u65 Z430 65),Z5005,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1634,Z5725,Z1634,Z1634⟩,⟨(R u121 Z2542 121),(R Z7017 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3854⟩,⟨⟨(R u7 Z720 7),(R (R Z5146 u84 84) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,Z6034,Z1825,Z1825⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z7507,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4723 u56 56) u120 120) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5344 u90 90),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2081 u120 120),Z6686,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3375⟩,⟨⟨Z294,(R Z4910 u84 84),Z294,Z294⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5545 u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),(R (R Z6849 u68 68) u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3642⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5033 u56 56) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1659,(R (R Z5765 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2602,(R Z7138 u99 99),Z2602,Z2602⟩,Z3879⟩,⟨⟨(R u80 Z799 80),(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1922 u117 117),Z6178,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2962 121),(R Z7581 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R Z5375 u90 90),Z1107,Z1107⟩,⟨(R Z2157 u44 44),(R (R Z6729 u52 52) u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3434⟩,⟨⟨(R u71 Z326 71),(R (R Z4934 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1390 u123 123),(R (R Z5595 u56 56) u120 120),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6887,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3707⟩,⟨⟨Z609,(R (R Z5071 u84 84) u124 124),Z609,Z609⟩,⟨Z1726,(R (R Z5829 u56 56) u120 120),Z1726,Z1726⟩,⟨(R (R Z2660 u99 99) u123 123),(R Z7217 u28 28),(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,(R Z4006 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1960,(R Z6394 u52 52),Z1960,Z1960⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7615 u99 99),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4452⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4797 u76 76) u90 90) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R Z6754 u28 28) u68 68),(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R u107 (R Z2241 u99 99) 107) u123 123)⟩,Z3524⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4960,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z5650 u56 56) u120 120) u124 124),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u80 Z2484 80),Z6912,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3775⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1758,(R Z5955 u68 68),Z1758,Z1758⟩,⟨Z2745,(R Z7273 u99 99),Z2745,Z2745⟩,(R Z4124 u84 84)⟩,⟨⟨Z897,Z5270,Z897,Z897⟩,⟨(R u7 Z1986 7),Z6498,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7713 u99 99),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩,(R (R Z4544 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4664 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5327 u90 90) u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z2053 u56 56),Z6606,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3327,(R (R Z7780 u52 52) u99 99),Z3327,Z3327⟩⟩,⟨⟨Z267,(R (R Z4881 u76 76) u124 124),Z267,Z267⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5496 u56 56) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2351 62),(R Z6831 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3606⟩,⟨⟨Z451,(R (R Z5009 u56 56) u120 120),Z451,Z451⟩,⟨Z1639,Z5732,Z1639,Z1639⟩,⟨Z2560,(R Z7085 u28 28),Z2560,Z2560⟩,Z3861⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1856,Z6066,Z1856,Z1856⟩,⟨(R u57 Z2941 57),Z7517,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4738 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R (R Z5350 u90 90) u124 124),Z1077,Z1077⟩,⟨(R Z2105 u43 43),(R Z6714 u68 68),(R Z2105 u43 43),(R Z2105 u43 43)⟩,Z3384⟩,⟨⟨Z298,(R Z4915 u84 84),Z298,Z298⟩,⟨Z1361,(R Z5559 u93 93),Z1361,Z1361⟩,⟨(R u126 Z2390 126),(R Z6860 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3649⟩,⟨⟨Z496,(R (R Z5039 u56 56) u120 120),Z496,Z496⟩,⟨(R u1 Z1672 1),(R Z5772 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2610,(R Z7152 u99 99),Z2610,Z2610⟩,Z3907⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5198 u90 90),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1928,(R Z6206 u99 99),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7589 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4358 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5390 u90 90),Z1114,Z1114⟩,⟨(R u108 Z2164 108),(R (R Z6738 u28 28) u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3446⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4941 u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5605 u56 56) u120 120),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6891 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3713⟩,⟨⟨Z629,(R (R Z5078 u84 84) u90 90),Z629,Z629⟩,⟨Z1741,(R (R Z5840 u56 56) u120 120),Z1741,Z1741⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7231 u99 99),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,(R Z4022 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5243 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1966,(R Z6410 u28 28),Z1966,Z1966⟩,⟨(R u62 Z3191 62),(R Z7641 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4470⟩⟩,⟨⟨⟨Z160,(R (R (R Z4822 u76 76) u93 93) u117 117),Z160,Z160⟩,⟨(R u7 Z1141 7),(R (R Z5440 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2279 108),(R (R Z6762 u52 52) u68 68),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3546⟩,⟨⟨(R u1 Z392 1),(R Z4971 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1578 u63 63),(R (R Z5684 u56 56) u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u108 Z2491 108),(R Z6961 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3782⟩,⟨⟨Z683,(R Z5116 u84 84),Z683,Z683⟩,⟨Z1762,(R Z5962 u68 68),Z1762,Z1762⟩,⟨(R u62 Z2781 62),(R Z7285 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4142 u84 84)⟩,⟨⟨(R Z913 u84 84),(R (R Z5289 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),Z6514,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R Z7734 u28 28) u99 99),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4684 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,(R (R Z5333 u90 90) u93 93),Z976,Z976⟩,⟨Z2058,Z6626,Z2058,Z2058⟩,⟨Z3351,(R Z7810 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z285,(R (R (R Z4891 u56 56) u76 76) u120 120),Z285,Z285⟩,⟨(R u57 Z1242 57),(R Z5511 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2360 62),(R (R Z6839 u28 28) u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3615⟩,⟨⟨Z459,Z5015,Z459,Z459⟩,⟨Z1643,(R (R Z5740 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2585,(R Z7100 u99 99),Z2585,Z2585⟩,Z3866⟩,⟨⟨(R u71 Z742 71),(R (R Z5170 u84 84) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,Z6098,Z1871,Z1871⟩,⟨(R u57 Z2945 57),(R (R Z7529 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4747 u76 76) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1086,(R Z5363 u90 90),Z1086,Z1086⟩,⟨(R u121 Z2119 121),(R Z6719 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3390⟩,⟨⟨(R u7 Z314 7),(R Z4921 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1369,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1369,Z1369⟩,⟨Z2401,(R (R (R Z6867 u52 52) u68 68) u99 99),Z2401,Z2401⟩,Z3663⟩,⟨⟨(R Z517 u43 43),(R (R Z5052 u117 117) u124 124),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1694 65),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,Z7158,Z2629,Z2629⟩,(R (R Z3963 u56 56) u120 120)⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z5206 u90 90) u124 124),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1936,Z6350,Z1936,Z1936⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4787 u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R (R Z5395 u90 90) u124 124),Z1119,Z1119⟩,⟨(R u108 Z2173 108),(R Z6742 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3491⟩,⟨⟨(R u7 Z338 7),(R Z4946 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1461,(R Z5615 u124 124),Z1461,Z1461⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6895,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3739⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5086 u84 84) u90 90) u124 124),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1749,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1749,Z1749⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z7252 u28 28),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩,(R Z4058 u90 90)⟩,⟨⟨Z864,Z5258,Z864,Z864⟩,⟨Z1972,Z6426,Z1972,Z1972⟩,⟨(R u126 Z3202 126),(R Z7680 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4506 u124 124)⟩⟩,⟨⟨⟨Z164,(R Z4832 u76 76),Z164,Z164⟩,⟨(R u7 Z1148 7),(R (R Z5461 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2302,(R (R Z6796 u28 28) u68 68),Z2302,Z2302⟩,Z3564⟩,⟨⟨(R u1 Z402 1),(R (R Z4977 u93 93) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u127 Z1598 127),(R (R Z5703 u117 117) u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z6982 u28 28),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3806⟩,⟨⟨(R u80 Z691 80),(R (R Z5125 u84 84) u124 124),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1787 u43 43),(R Z5986 u68 68),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 Z2815 126),(R Z7357 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z917,(R (R Z5300 u56 56) u120 120),Z917,Z917⟩,⟨(R u71 Z2007 71),(R Z6538 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7742 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩,(R (R Z4580 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R (R (R Z5338 u90 90) u93 93) u124 124),Z1044,Z1044⟩,⟨(R Z2077 u120 120),Z6654,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3357⟩,⟨⟨Z290,(R Z4904 u84 84),Z290,Z290⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5534 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2367 62),(R (R Z6843 u28 28) u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3632⟩,⟨⟨Z484,(R Z5019 u124 124),Z484,Z484⟩,⟨Z1650,(R (R (R Z5750 u56 56) u120 120) u124 124),Z1650,Z1650⟩,⟨Z2590,(R Z7121 u99 99),Z2590,Z2590⟩,Z3875⟩,⟨⟨(R u80 Z787 80),(R (R Z5179 u84 84) u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1899,(R Z6142 u99 99),Z1899,Z1899⟩,⟨(R u121 Z2951 121),(R Z7559 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1098 u30 30),(R (R Z5369 u90 90) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),(R Z6723 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3425⟩,⟨⟨(R u71 Z319 71),Z4929,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1375,Z1375⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z6876 u52 52) u68 68),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3690⟩,⟨⟨(R Z540 u76 76),(R Z5063 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1706 u99 99),(R (R Z5820 u56 56) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2640,(R Z7178 u28 28),Z2640,Z2640⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u1 Z821 1),(R Z5220 u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1954,Z6370,Z1954,Z1954⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7605 u99 99),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4792 u76 76) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1125,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1125,Z1125⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6747 u68 68),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3503⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4955,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1472 u30 30),(R (R Z5640 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z6900,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,Z3759⟩,⟨⟨Z657,(R Z5097 u84 84),Z657,Z657⟩,⟨Z1754,(R (R (R (R Z5869 u56 56) u117 117) u120 120) u124 124),Z1754,Z1754⟩,⟨Z2740,(R Z7265 u99 99),Z2740,Z2740⟩,Z4084⟩,⟨⟨Z877,(R Z5264 u117 117),Z877,Z877⟩,⟨Z1976,Z6450,Z1976,Z1976⟩,⟨(R u126 Z3206 126),(R (R Z7695 u28 28) u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4530⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4847 u76 76) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1203,(R (R Z5470 u56 56) u120 120),Z1203,Z1203⟩,⟨Z2336,(R (R Z6808 u28 28) u68 68),Z2336,Z2336⟩,Z3570⟩,⟨⟨(R u65 Z422 65),(R Z4989 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5711,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6996 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3825⟩,⟨⟨Z703,(R Z5141 u84 84),Z703,Z703⟩,⟨(R Z1791 u43 43),(R Z6010 u68 68),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2825,(R Z7491 u28 28),Z2825,Z2825⟩,(R (R Z4184 u84 84) u124 124)⟩,⟨⟨Z938,(R (R (R Z5310 u56 56) u120 120) u124 124),Z938,Z938⟩,⟨(R u71 Z2019 71),(R Z6558 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,(R (R Z7751 u28 28) u99 99),Z3319,Z3319⟩,(R (R Z4638 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4654,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5321 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2041,Z6582,Z2041,Z2041⟩,⟨Z3324,(R (R Z7766 u28 28) u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,(R (R Z5491 u56 56) u120 120),Z1222,Z1222⟩,⟨(R Z2346 u125 125),(R (R Z6819 u28 28) u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3594⟩,⟨⟨(R u65 Z431 65),Z5006,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u80 Z1635 80),Z5726,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2547 121),(R Z7046 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3858⟩,⟨⟨(R u7 Z722 7),(R Z5149 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,Z6050,Z1831,Z1831⟩,⟨(R u57 Z2938 57),(R Z7510 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4724 u56 56) u120 120) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5345 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2082 u120 120),(R Z6702 u52 52),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3378⟩,⟨⟨Z295,(R Z4911 u84 84),Z295,Z295⟩,⟨Z1341,(R (R Z5547 u93 93) u117 117),Z1341,Z1341⟩,⟨(R u126 Z2384 126),(R (R Z6856 u68 68) u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3644⟩,⟨⟨(R Z491 u90 90),(R Z5034 u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1663 1),(R Z5766 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,(R Z7145 u99 99),Z2605,Z2605⟩,Z3881⟩,⟨⟨(R u80 Z800 80),(R Z5193 u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1923 u117 117),Z6182,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2963 121),Z7583,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4344⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R Z5376 u90 90),Z1108,Z1108⟩,⟨(R Z2159 u44 44),(R Z6731 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3437⟩,⟨⟨(R u71 Z327 71),(R Z4937 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1391 u123 123),Z5598,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u127 Z2435 127),Z6888,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3708⟩,⟨⟨Z620,(R (R (R Z5074 u84 84) u90 90) u93 93),Z620,Z620⟩,⟨Z1729,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1729,Z1729⟩,⟨(R (R Z2663 u99 99) u123 123),(R Z7220 u99 99),(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R Z5233 u93 93) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1961,Z6398,Z1961,Z1961⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7616 u52 52) u99 99),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4458 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5425 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6756 u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3528⟩,⟨⟨(R u71 Z370 71),(R (R Z4963 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1553,(R (R Z5660 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u108 Z2485 108),(R Z6922 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3776⟩,⟨⟨(R u80 Z680 80),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1759,(R Z5957 u68 68),Z1759,Z1759⟩,⟨Z2772,(R Z7275 u99 99),Z2772,Z2772⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z909,(R Z5273 u117 117),Z909,Z909⟩,⟨(R u7 Z1987 7),Z6502,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z3247 127),(R Z7715 u99 99),(R u127 Z3247 127),(R u127 Z3247 127)⟩,(R Z4546 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4666 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u87 87),(R (R Z5329 u90 90) u93 93),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2054 u56 56),Z6610,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3328,(R Z7798 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z268,(R Z4883 u76 76),Z268,Z268⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5500 u56 56) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2354 62),(R (R Z6832 u68 68) u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3610⟩,⟨⟨Z452,(R Z5010 u124 124),Z452,Z452⟩,⟨(R u80 Z1640 80),(R Z5734 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2570,(R Z7088 u99 99),Z2570,Z2570⟩,Z3862⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5165 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u108 Z1858 108),(R Z6074 u99 99),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u57 Z2942 57),(R Z7520 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4741 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R Z5352 u90 90),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6715 u68 68),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3385⟩,⟨⟨(R u7 Z304 7),(R (R Z4917 u84 84) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1363 u28 28),(R Z5560 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2391 126),(R (R Z6861 u52 52) u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3651⟩,⟨⟨Z499,(R Z5043 u117 117),Z499,Z499⟩,⟨(R u1 Z1674 1),(R Z5775 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2611,(R Z7153 u99 99),Z2611,Z2611⟩,Z3915⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5201 u90 90),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1930,Z6214,Z1930,Z1930⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7590 u28 28) u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4360 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4784 u76 76) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1115,(R Z5391 u90 90),Z1115,Z1115⟩,⟨(R u108 Z2166 108),(R Z6739 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3447⟩,⟨⟨Z334,(R Z4942 u90 90),Z334,Z334⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z5609,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u107 Z2440 107),Z6892,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3715⟩,⟨⟨Z632,(R (R Z5081 u84 84) u90 90),Z632,Z632⟩,⟨Z1743,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1743,Z1743⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z7241 u99 99),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z5244 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1968,Z6414,Z1968,Z1968⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7647 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,Z4472⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z161,Z161⟩,⟨(R u7 Z1143 7),Z5456,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R Z6772 u68 68) u99 99),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,Z3547⟩,⟨⟨(R u1 Z396 1),(R Z4972 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1579 u63 63),(R Z5685 u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u108 (R u80 Z2493 80) 108),(R Z6964 u99 99),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,Z3789⟩,⟨⟨Z687,(R Z5117 u84 84),Z687,Z687⟩,⟨Z1763,(R Z5974 u68 68),Z1763,Z1763⟩,⟨(R u62 Z2789 62),(R Z7322 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4146 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5292,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z6526 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7736 u28 28),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,(R Z4574 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4686 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R (R Z5334 u90 90) u93 93),Z982,Z982⟩,⟨Z2067,(R Z6634 u99 99),Z2067,Z2067⟩,⟨Z3352,(R (R Z7825 u52 52) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z287,(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),Z287,Z287⟩,⟨(R u57 Z1248 57),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2362 62),(R (R Z6840 u28 28) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3616⟩,⟨⟨Z461,Z5016,Z461,Z461⟩,⟨(R u80 Z1644 80),(R (R Z5744 u56 56) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2586 u52 52),Z7102,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3868⟩,⟨⟨(R u71 Z745 71),(R Z5172 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,Z6102,Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z7539 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z5365 u90 90),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6720 u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3413⟩,⟨⟨(R u7 Z315 7),Z4922,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1370,(R (R Z5570 u93 93) u124 124),Z1370,Z1370⟩,⟨Z2405,(R Z6869 u68 68),Z2405,Z2405⟩,Z3666⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5054 u56 56) u120 120) u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1695 65),(R (R (R Z5786 u56 56) u120 120) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z7164,Z2632,Z2632⟩,(R Z3974 u76 76)⟩,⟨⟨Z811,Z5212,Z811,Z811⟩,⟨Z1937,Z6358,Z1937,Z1937⟩,⟨(R u57 Z3020 57),(R (R Z7595 u28 28) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4788 u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,(R Z5397 u90 90),Z1121,Z1121⟩,⟨(R u108 Z2175 108),(R Z6743 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3498⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1469 u30 30),(R (R Z5629 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6896,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3754⟩,⟨⟨(R Z650 u93 93),(R Z5091 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1750,(R (R (R Z5860 u56 56) u120 120) u124 124),Z1750,Z1750⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z7254 u28 28),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩,(R Z4060 u90 90)⟩,⟨⟨Z866,Z5260,Z866,Z866⟩,⟨Z1973,Z6430,Z1973,Z1973⟩,⟨(R u126 Z3203 126),(R Z7689 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4514⟩⟩,⟨⟨⟨Z165,(R (R Z4834 u76 76) u117 117),Z165,Z165⟩,⟨(R u7 Z1149 7),Z5465,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,(R Z6798 u68 68),Z2310,Z2310⟩,Z3566⟩,⟨⟨(R u65 Z415 65),Z4981,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5705 u56 56) u120 120) u124 124),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u80 Z2500 80),(R Z6990 u52 52),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3821⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1788,(R (R Z5990 u28 28) u68 68),Z1788,Z1788⟩,⟨(R u126 Z2816 126),(R Z7359 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨Z926,(R Z5301 u124 124),Z926,Z926⟩,⟨(R u71 Z2012 71),(R (R Z6542 u28 28) u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3306 126),(R Z7743 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4582 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R Z5340 u90 90),Z1046,Z1046⟩,⟨Z2078,(R Z6666 u52 52),Z2078,Z2078⟩,Z3359⟩,⟨⟨Z291,(R (R Z4905 u84 84) u90 90),Z291,Z291⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5535 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2368 62),(R (R Z6845 u28 28) u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3633⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5029,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u80 Z1651 80),Z5761,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2596,Z7123,Z2596,Z2596⟩,Z3876⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1919,Z6149,Z1919,Z1919⟩,⟨(R u121 Z2952 121),(R Z7566 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4330⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R (R Z6724 u68 68) u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3427⟩,⟨⟨(R u71 Z320 71),Z4930,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1379,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1379,Z1379⟩,⟨(R u107 Z2428 107),(R (R Z6883 u52 52) u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3691⟩,⟨⟨Z548,(R Z5066 u84 84),Z548,Z548⟩,⟨Z1712,(R Z5821 u124 124),Z1712,Z1712⟩,⟨Z2643,(R Z7181 u99 99),Z2643,Z2643⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z5228 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1955,(R Z6374 u99 99),Z1955,Z1955⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7607,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4414 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4793 u76 76) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,(R (R Z5406 u90 90) u124 124),Z1126,Z1126⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6750 u68 68),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3505⟩,⟨⟨(R u71 Z363 71),Z4956,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1541 126),(R (R Z5644 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6909,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3760⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z5099 u56 56) u84 84) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1755,(R Z5947 u52 52),Z1755,Z1755⟩,⟨Z2741,Z7266,Z2741,Z2741⟩,Z4092⟩,⟨⟨Z879,(R (R Z5265 u56 56) u120 120),Z879,Z879⟩,⟨Z1977,(R Z6486 u52 52),Z1977,Z1977⟩,⟨(R u126 Z3207 126),(R Z7698 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4532⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1205 u56 56),Z5481,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2339,(R Z6810 u68 68),Z2339,Z2339⟩,Z3572⟩,⟨⟨(R u65 Z424 65),(R (R Z4999 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5712,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u57 Z2518 57),(R (R Z6999 u28 28) u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3830⟩,⟨⟨Z705,(R Z5142 u84 84),Z705,Z705⟩,⟨Z1818,(R (R Z6022 u52 52) u68 68),Z1818,Z1818⟩,⟨Z2838,(R Z7494 u99 99),Z2838,Z2838⟩,(R (R Z4242 u56 56) u120 120)⟩,⟨⟨Z940,(R (R Z5313 u90 90) u93 93),Z940,Z940⟩,⟨(R u71 Z2023 71),(R (R Z6562 u28 28) u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3320,(R (R (R Z7752 u28 28) u52 52) u99 99),Z3320,Z3320⟩,(R (R Z4640 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4658 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5324 u56 56) u90 90) u120 120),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2048,(R Z6594 u52 52),Z2048,Z2048⟩,⟨Z3325,(R (R Z7768 u28 28) u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4866 u76 76) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5494,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2347 u125 125),(R Z6821 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3595⟩,⟨⟨Z436,Z5007,Z436,Z436⟩,⟨Z1637,(R Z5728 u117 117),Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z7048,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3859⟩,⟨⟨(R u7 Z723 7),(R Z5150 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6058,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2939 57),(R Z7512 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4735 u76 76) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5346 u90 90),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2083,(R Z6710 u52 52),Z2083,Z2083⟩,Z3380⟩,⟨⟨Z296,(R Z4913 u84 84),Z296,Z296⟩,⟨Z1355,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1355,Z1355⟩,⟨(R u126 Z2386 126),(R Z6857 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3645⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5036,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),Z5768,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2607,Z7146,Z2607,Z2607⟩,(R Z3895 u76 76)⟩,⟨⟨(R u80 Z804 80),(R Z5195 u90 90),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1924,Z6190,Z1924,Z1924⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7586 u52 52),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4768 u76 76) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1109,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1109,Z1109⟩,⟨Z2161,(R Z6735 u68 68),Z2161,Z2161⟩,Z3441⟩,⟨⟨(R u71 Z329 71),(R (R Z4938 u90 90) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1392 u123 123),Z5600,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u127 Z2437 127),Z6889,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3710⟩,⟨⟨Z621,(R (R Z5075 u84 84) u90 90),Z621,Z621⟩,⟨Z1734,(R (R (R Z5835 u56 56) u120 120) u124 124),Z1734,Z1734⟩,⟨(R (R Z2665 u99 99) u123 123),Z7222,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u65 Z849 65),Z5236,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1962,Z6402,Z1962,Z1962⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7625 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4460 u56 56) u120 120)⟩⟩,⟨⟨⟨Z156,(R (R Z4816 u76 76) u93 93),Z156,Z156⟩,⟨(R u7 Z1137 7),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R Z6757 u68 68) u99 99),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3531⟩,⟨⟨Z387,(R Z4968 u93 93),Z387,Z387⟩,⟨Z1554,(R Z5661 u124 124),Z1554,Z1554⟩,⟨(R u108 (R u80 Z2487 80) 108),Z6954,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,Z3778⟩,⟨⟨(R u80 Z681 80),(R (R (R Z5113 u84 84) u93 93) u124 124),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1760,(R Z5958 u68 68),Z1760,Z1760⟩,⟨(R u62 Z2777 62),(R (R Z7276 u52 52) u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4131 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5274 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z6506 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z3257 127),(R (R Z7716 u52 52) u99 99),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4680 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R (R Z5330 u90 90) u93 93),Z971,Z971⟩,⟨(R Z2055 u56 56),Z6618,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3333,(R (R Z7801 u52 52) u99 99),Z3333,Z3333⟩⟩,⟨⟨Z269,(R (R (R Z4886 u56 56) u76 76) u120 120),Z269,Z269⟩,⟨Z1235,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1235,Z1235⟩,⟨(R u62 Z2356 62),(R Z6834 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3611⟩,⟨⟨Z453,Z5013,Z453,Z453⟩,⟨Z1641,(R (R Z5735 u56 56) u120 120),Z1641,Z1641⟩,⟨(R Z2581 u52 52),Z7090,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3863⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5168 u84 84) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u108 Z1861 108),Z6081,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u57 Z2943 57),(R (R Z7524 u28 28) u99 99),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4301 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4743 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R Z5356 u90 90),Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R Z6717 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3386⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5563 u56 56) u93 93) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2393 126),(R (R Z6864 u68 68) u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3656⟩,⟨⟨Z514,(R (R Z5044 u56 56) u120 120),Z514,Z514⟩,⟨(R u1 Z1675 1),(R (R Z5776 u56 56) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2612,(R Z7155 u99 99),Z2612,Z2612⟩,Z3931⟩,⟨⟨(R u80 Z808 80),(R (R Z5204 u90 90) u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1931,(R Z6226 u52 52),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7591 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1116,(R (R Z5393 u90 90) u117 117),Z1116,Z1116⟩,⟨Z2167,(R Z6740 u68 68),Z2167,Z2167⟩,Z3452⟩,⟨⟨(R u7 Z335 7),(R Z4944 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5611,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u127 Z2441 127),Z6893,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3733⟩,⟨⟨(R Z646 u93 93),(R (R Z5082 u84 84) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1744,(R (R Z5848 u117 117) u124 124),Z1744,Z1744⟩,⟨(R (R Z2715 u84 84) u120 120),Z7243,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R (R Z4038 u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z5245 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1969,Z6418,Z1969,Z1969⟩,⟨(R u126 Z3200 126),(R (R Z7650 u28 28) u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4490⟩⟩,⟨⟨⟨Z162,(R (R (R Z4824 u76 76) u93 93) u124 124),Z162,Z162⟩,⟨(R u7 Z1145 7),Z5457,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,(R Z6776 u68 68),Z2295,Z2295⟩,Z3550⟩,⟨⟨(R u1 Z398 1),(R (R Z4975 u93 93) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 Z1586 127),(R (R Z5695 u56 56) u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u80 Z2495 80),(R Z6972 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3801⟩,⟨⟨(R u80 Z689 80),(R Z5121 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1764,(R Z5978 u68 68),Z1764,Z1764⟩,⟨(R u62 Z2790 62),(R Z7333 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4150 u84 84)⟩,⟨⟨(R Z915 u90 90),(R (R Z5295 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1996 7),Z6530,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z7739 u28 28) u52 52),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,(R Z4576 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4696 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1023,Z1023⟩,⟨Z2069,(R (R Z6646 u52 52) u99 99),Z2069,Z2069⟩,⟨Z3353,(R (R Z7830 u52 52) u99 99),Z3353,Z3353⟩⟩,⟨⟨Z288,(R (R (R Z4899 u76 76) u117 117) u124 124),Z288,Z288⟩,⟨(R u121 Z1276 121),(R (R Z5519 u93 93) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2364 62),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3619⟩,⟨⟨Z462,(R Z5017 u117 117),Z462,Z462⟩,⟨(R u80 Z1646 80),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2587,(R Z7108 u28 28),Z2587,Z2587⟩,Z3873⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1893,Z6118,Z1893,Z1893⟩,⟨(R u57 Z2947 57),Z7541,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4306 u90 90) u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z4749 u76 76) u124 124),Z35,Z35⟩,⟨Z1092,(R Z5366 u90 90),Z1092,Z1092⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6721 u28 28) u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3422⟩,⟨⟨(R u7 Z317 7),(R Z4923 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,(R (R Z5573 u93 93) u117 117),Z1372,Z1372⟩,⟨(R Z2423 u43 43),(R (R Z6872 u52 52) u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3675⟩,⟨⟨(R u107 Z535 107),(R (R Z5057 u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1703 65),Z5817,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2633,(R Z7165 u52 52),Z2633,Z2633⟩,(R Z3976 u76 76)⟩,⟨⟨(R u1 Z814 1),Z5215,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1949,(R Z6362 u28 28),Z1949,Z1949⟩,⟨(R u57 Z3022 57),(R Z7596 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4410 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4789 u76 76) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1123,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1123,Z1123⟩,⟨(R u108 Z2177 108),(R Z6745 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3500⟩,⟨⟨(R u7 Z341 7),(R (R Z4950 u90 90) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1470 u30 30),(R Z5630 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,Z6898,Z2454,Z2454⟩,Z3756⟩,⟨⟨(R Z651 u93 93),(R Z5092 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1751,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1751,Z1751⟩,⟨Z2729,(R (R Z7255 u28 28) u52 52),Z2729,Z2729⟩,Z4064⟩,⟨⟨Z873,Z5261,Z873,Z873⟩,⟨Z1974,Z6438,Z1974,Z1974⟩,⟨(R u126 Z3204 126),(R (R Z7690 u28 28) u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4524⟩⟩,⟨⟨⟨Z166,(R (R (R Z4835 u56 56) u76 76) u120 120),Z166,Z166⟩,⟨Z1182,Z5466,Z1182,Z1182⟩,⟨Z2316,(R Z6801 u68 68),Z2316,Z2316⟩,Z3568⟩,⟨⟨(R u65 Z418 65),Z4983,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,Z5709,Z1606,Z1606⟩,⟨Z2507,(R Z6993 u28 28),Z2507,Z2507⟩,Z3823⟩,⟨⟨(R u80 Z693 80),(R Z5138 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1789 u43 43),(R Z5998 u68 68),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 Z2818 126),(R (R Z7360 u28 28) u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨Z932,(R (R Z5304 u56 56) u120 120),Z932,Z932⟩,⟨(R u71 Z2013 71),(R Z6549 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,(R (R Z7746 u28 28) u52 52),Z3317,Z3317⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4716 u117 117) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1049,(R Z5341 u90 90),Z1049,Z1049⟩,⟨(R Z2079 u120 120),Z6670,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3372⟩,⟨⟨Z292,(R Z4906 u84 84),Z292,Z292⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5539 u56 56) u93 93) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3635⟩,⟨⟨(R Z488 u76 76),Z5030,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u80 Z1652 80),Z5762,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2598,(R (R Z7130 u28 28) u99 99),Z2598,Z2598⟩,Z3877⟩,⟨⟨(R u80 Z794 80),(R (R Z5181 u84 84) u124 124),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1920 u117 117),Z6151,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2953 121),(R Z7568 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4332⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4758 u76 76) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R (R Z5371 u90 90) u124 124),Z1105,Z1105⟩,⟨Z2136,(R Z6725 u68 68),Z2136,Z2136⟩,Z3428⟩,⟨⟨(R u71 Z322 71),Z4931,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1384,(R (R (R Z5582 u93 93) u117 117) u124 124),Z1384,Z1384⟩,⟨Z2429,Z6884,Z2429,Z2429⟩,Z3696⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z5069 u84 84) u117 117),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1723,(R Z5824 u117 117),Z1723,Z1723⟩,⟨Z2646,(R Z7208 u99 99),Z2646,Z2646⟩,(R Z3992 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5229 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1956,Z6378,Z1956,Z1956⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7612 u99 99),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4416 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1127,Z1127⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6751 u68 68),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3506⟩,⟨⟨(R u71 Z364 71),Z4958,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1542 126),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z6910 u99 99),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3762⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z5105 u84 84) u93 93),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1756,(R Z5953 u68 68),Z1756,Z1756⟩,⟨Z2743,Z7267,Z2743,Z2743⟩,(R Z4108 u117 117)⟩,⟨⟨Z882,(R Z5266 u124 124),Z882,Z882⟩,⟨(R u7 Z1981 7),(R Z6493 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3208 126),(R Z7705 u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4857 u76 76) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1206 u56 56),Z5482,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2342 u125 125),(R (R Z6811 u68 68) u99 99),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3589⟩,⟨⟨(R u65 Z427 65),Z5002,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5713 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z7009 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3833⟩,⟨⟨(R u7 Z716 7),(R (R Z5144 u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,(R Z6026 u68 68),Z1819,Z1819⟩,⟨(R (R Z2850 u56 56) u63 63),Z7496,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨Z942,(R Z5316 u90 90),Z942,Z942⟩,⟨Z2030,(R Z6566 u28 28),Z2030,Z2030⟩,⟨Z3321,(R Z7754 u28 28),Z3321,Z3321⟩,(R Z4642 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24731 ok24731)
