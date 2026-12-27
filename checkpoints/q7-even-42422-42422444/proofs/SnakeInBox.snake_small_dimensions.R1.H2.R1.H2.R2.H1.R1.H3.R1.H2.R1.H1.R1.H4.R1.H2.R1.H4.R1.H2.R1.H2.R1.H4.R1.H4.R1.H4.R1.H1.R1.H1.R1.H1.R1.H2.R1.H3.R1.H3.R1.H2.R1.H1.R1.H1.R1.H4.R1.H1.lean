import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s36682 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391869) (lf 882793497827508244) (lf 155653)) (node (lf 12013854883) (lf 9150611964845915668504) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 981901273039798330) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960551) (lf 134705073881182) (lf 7449960551) (lf 7449960551))) (node (node (lf 79791760605864921497911300) (lf 3892740107) (lf 765699907918315546) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 1026937269984591912) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 8486511190180933402696) (lf 14698586323) (lf 14698586323)) (node (lf 17249018041) (lf 138001461477438) (lf 17249018041) (lf 17249018041))) (node (node (lf 11879587985) (lf 1008916276754251848) (lf 828755801064947750) (lf 11879587985)) (node (lf 1387172460461703188) (lf 9150539918246993887276) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 1103472077786349576) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 720658412878348296) (lf 3293463) (lf 3293463))) (node (node (lf 101715094462601) (lf 819738698689445912) (lf 101715094462601) (lf 101715094462601)) (node (lf 5033746499) (lf 1117012562409111604) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1103486372243030036) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 855758702970912776) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204359) (lf 83571943882776) (lf 101165002719252) (lf 1204359)) (node (lf 1026915284114751620) (lf 3892740136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 1117018059967332410) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 1103490771363348516) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 136347495333899) (lf 747687708834709540) (lf 1663115)) (node (lf 130303739076749) (lf 136347495776296) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832804037) (lf 1035940071595622476) (lf 14832804037) (lf 14832804037)) (node (lf 1941693) (lf 138001460822078) (lf 1941693) (lf 1941693))) (node (node (lf 12013756563) (lf 1035944471856726100) (lf 8191246172719034187814) (lf 12013756563)) (node (lf 105015777091735) (lf 954863182198259764) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087583) (lf 1130512367248523272) (lf 6376087583) (lf 6376087583)) (node (lf 3227941) (lf 738678308946083848) (lf 3227941) (lf 3227941))) (node (node (lf 50031738740763) (lf 7822239225953552613400) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042086981) (lf 1035927976698921014) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 134702523662358) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424597) (lf 6493920523659648335884) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 94560953106439) (lf 882793497961725974) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 100062672109608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 981901273039798336) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1130514568285077542) (lf 2056371) (lf 2056371))) (node (node (lf 385041) (lf 112159514787898) (lf 882802294725836848) (lf 385041)) (node (lf 7449468967) (lf 9150404810258172526636) (lf 7449468967) (lf 7449468967)) (node (lf 14966907031) (lf 8486511200076538052698) (lf 14966907031) (lf 14966907031)) (node (lf 3219847) (lf 1103512763877933126) (lf 3219847) (lf 3219847))) (node (node (lf 954846693886673028) (lf 1117015862219309152) (lf 891809490222497840) (lf 954846693886673028)) (node (lf 136351858475160) (lf 109955995140148) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321377) (lf 1103472078054785036) (lf 15101321377) (lf 15101321377)) (node (lf 3522861) (lf 7305649318299359805448) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 954846689523925016) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 9150503894947532996662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738601) (lf 1130493676758532122) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539297) (lf 8781325796003048243212) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1105927) (lf 119856096297000) (lf 8781415873493153955862) (lf 1105927)) (node (lf 58827831877675) (lf 7114063912) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 7822338331533634011208) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1130525563669954602) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695879) (lf 109960223064128) (lf 108862389420102) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 7822320301741961707564) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295834777) (lf 16845635701) (lf 14295834777) (lf 14295834777)) (node (lf 3293449) (lf 828739306377019400) (lf 3293449) (lf 3293449))) (node (node (lf 10671562903) (lf 83567179005976) (lf 8781541999571487998020) (lf 10671562903)) (node (lf 4228341815) (lf 1117002666804314164) (lf 4228341815) (lf 4228341815)) (node (lf 15504007331) (lf 1103503963892465676) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 7453250292487068925960) (lf 3391803) (lf 3391803))) (node (node (lf 1008894837821472912) (lf 8486421091800106762264) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8486430125394151096454) (lf 7114063930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164155175485482) (lf 137999850668070) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3309935) (lf 101164465848332) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 3506557) (lf 87970863185940) (lf 286731)) (node (lf 8338730055520019054755) (lf 94561892663336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 116555346772026) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 134706147623022) (lf 16040911023) (lf 16040911023))) (node (node (lf 7379382255801213173892) (lf 109960223064116) (lf 891800697484918810) (lf 7379382255801213173892)) (node (lf 59926672416781) (lf 1008926169741606952) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728707) (lf 9150611991234194735176) (lf 1728707) (lf 1728707)) (node (lf 25502318700) (lf 138002266783818) (lf 25502318700) (lf 25502318700))) (node (node (lf 1543675923) (lf 109960223342664) (lf 792724800862027814) (lf 1543675923)) (node (lf 34638307680295) (lf 9150566939844758159404) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224362949183415074970) (lf 1103475376321282056) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490073) (lf 7231799291609604079624) (lf 3490073) (lf 3490073))) (node (node (lf 10805780629) (lf 918817891967991832) (lf 10805780629) (lf 10805780629)) (node (lf 13624713411) (lf 1117015860944044084) (lf 13624713411) (lf 13624713411)) (node (lf 65427989127207) (lf 1103492969312894996) (lf 65427989127207) (lf 65427989127207)) (node (lf 3342663) (lf 7453376393276635529224) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 900803497686532120) (lf 882786897804951572) (lf 1335435)) (node (lf 1368103) (lf 119852807651368) (lf 1368103) (lf 1368103)) (node (lf 59928551710733) (lf 954873077803057216) (lf 59928551710733) (lf 59928551710733)) (node (lf 13651122103079349665842) (lf 1130525563267301412) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5167521805) (lf 100064886734902) (lf 765703206855852070) (lf 5167521805)) (node (lf 8707709976289488486540) (lf 918828887084269612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002017000365523092) (lf 8486484175180238897236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986864191) (lf 1130514570298343492) (lf 7986864191) (lf 7986864191))) (node (node (lf 3556941843) (lf 1008926169741606923) (lf 8781559997477323096102) (lf 3556941843)) (node (lf 105015642742935) (lf 100062672109620) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321375) (lf 1130525561388253192) (lf 15101321375) (lf 15101321375)) (node (lf 3260711) (lf 855771899257929736) (lf 3260711) (lf 3260711))) (node (node (lf 119857371897994) (lf 83567179153432) (lf 119857371897994) (lf 119857371897994)) (node (lf 125907571876035) (lf 954863182198341686) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 1103489670912180246) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391835) (lf 7305577262904345001996) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630814725) (lf 9060122664) (lf 6493992586751244533782) (lf 4630814725)) (node (lf 26940786663433) (lf 116553870164008) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 116555346772032) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 1103512761730449446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647215) (lf 119852807700491) (lf 107764488863812) (lf 647215)) (node (lf 12819243183) (lf 981879282807029804) (lf 12819243183) (lf 12819243183)) (node (lf 2040021) (lf 1035947768177016922) (lf 2040021) (lf 2040021)) (node (lf 3293443) (lf 134703731245130) (lf 3293443) (lf 3293443))) (node (node (lf 30238247673875) (lf 1117018061242564708) (lf 999903583229689918) (lf 30238247673875)) (node (lf 32439015923739) (lf 123151745286196) (lf 32439015923739) (lf 32439015923739)) (node (lf 2105569) (lf 1130496974353940492) (lf 2105569) (lf 2105569)) (node (lf 3309873) (lf 6272640657369000624136) (lf 3309873) (lf 3309873))) (node (node (lf 10805829783) (lf 83569997774872) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167501956) (lf 954863183674900534) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13282196222757367775272) (lf 134702523695130) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457381) (lf 792721504743063564) (lf 3457381) (lf 3457381)))) (node (node (node (lf 581639) (lf 126453166161960) (lf 101165136936982) (lf 581639)) (node (lf 90068884478223274941366282) (lf 981894675969933352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679561) (lf 9150503904843137646664) (lf 1679561) (lf 1679561)) (node (lf 16712130791) (lf 138001058758704) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842271574581133446) (lf 119852807749643) (lf 747687705076613156) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 8486403088396713525292) (lf 11879686289) (lf 11879686289)) (node (lf 16711950489) (lf 138003608412254) (lf 16711950489) (lf 16711950489)) (node (lf 3244301) (lf 8190984947447971807240) (lf 3244301) (lf 3244301))) (node (node (lf 6715326495144419672198) (lf 981868287690604568) (lf 8781560015069509140550) (lf 6715326495144419672198)) (node (lf 12819284142) (lf 112157300195380) (lf 12819284142) (lf 12819284142)) (node (lf 59930430971941) (lf 1103512759985618956) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277119) (lf 7305703361494888349704) (lf 3277119) (lf 3277119))) (node (node (lf 123156108083344) (lf 8265096191712208519192) (lf 123156108083344) (lf 123156108083344)) (node (lf 57729259986953) (lf 981894675969933370) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742765) (lf 138000521756720) (lf 7315742765) (lf 7315742765)) (node (lf 3391859) (lf 6272568606372032331796) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548899) (lf 3408255) (lf 7305658332095684329492) (lf 548899)) (node (lf 55528357437477) (lf 954857684640038952) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385855918090) (lf 1035947767908483130) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2105521) (lf 1103475378200330276) (lf 2105521) (lf 2105521))) (node (node (lf 1138699) (lf 116557561364532) (lf 828753601236353050) (lf 1138699)) (node (lf 97318390292645) (lf 1026943867054456872) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 954875278302806092) (lf 1744981) (lf 1744981)) (node (lf 2056381) (lf 138004682702958) (lf 2056381) (lf 2056381))) (node (node (lf 5570256915) (lf 1035940073810214988) (lf 909828290939273254) (lf 5570256915)) (node (lf 65424633159703) (lf 1026915280154820652) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853197) (lf 134702523547656) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 6051225685288554807304) (lf 3277083) (lf 3277083))) (node (node (lf 101715631349897) (lf 1026904284635496472) (lf 101715631349897) (lf 101715631349897)) (node (lf 14161600707) (lf 1117019159478976564) (lf 14161600707) (lf 14161600707)) (node (lf 65428391780391) (lf 1130488178931875862) (lf 65428391780391) (lf 65428391780391)) (node (lf 3260747) (lf 8191264170624869285896) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597603) (lf 981868290979348504) (lf 999880488116797460) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 7113965608) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495254455082844172) (lf 1035937872303685696) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2007251) (lf 1130496976098770982) (lf 2007251) (lf 2007251))) (node (node (lf 95117487743109) (lf 981884783653765174) (lf 882796797167697958) (lf 95117487743109)) (node (lf 3288719403) (lf 94565113954348) (lf 3288719403) (lf 3288719403)) (node (lf 1827015) (lf 8486511196778003169364) (lf 1827015) (lf 1827015)) (node (lf 210014640652350) (lf 138001863475268) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 46732801155093) (lf 1035947770391609434) (lf 101166479114282) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 112155286782004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 1130534357481406472) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 999887087334047752) (lf 3457321) (lf 3457321))) (node (node (lf 19059130388) (lf 981868287690752024) (lf 19059130388) (lf 19059130388)) (node (lf 125907840344261) (lf 100062672191542) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 1130525562327777302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 8781316788803793485836) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 9328607272) (lf 8781388851895389683734) (lf 13221568645)) (node (lf 57727649128485) (lf 126450682773544) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695943) (lf 119853881704512) (lf 1695943) (lf 1695943)) (node (lf 958549) (lf 138001058709546) (lf 958549) (lf 958549))) (node (node (lf 1302673) (lf 125353654517818) (lf 12349341800) (lf 1302673)) (node (lf 16040452267) (lf 1116987273641410604) (lf 16040452267) (lf 16040452267)) (node (lf 1843353) (lf 9150612004428334268512) (lf 1843353) (lf 1843353)) (node (lf 3449251) (lf 138003608305758) (lf 3449251) (lf 3449251))) (node (node (lf 10256632915856673923090) (lf 1117019159478976523) (lf 107764488405060) (lf 10256632915856673923090)) (node (lf 1414162721943142426) (lf 136347495432244) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 138001058463756) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 7305658325498614562824) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 8043681219631762702360) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 1026920777712959542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930565173291) (lf 1130512368456482842) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457383) (lf 909815095054909452) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 819749699509993516) (lf 8191246163922941165590) (lf 1630343)) (node (lf 783720904639398026) (lf 1117002666804314152) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1646737) (lf 954873079279550536) (lf 1646737) (lf 1646737)) (node (lf 16577781943) (lf 1130512369932877872) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 126453166161984) (lf 7305703376888051138596) (lf 3288473609)) (node (lf 3959857203) (lf 8043699245025388494892) (lf 3959857203) (lf 3959857203)) (node (lf 52232909905995) (lf 1103463281693196296) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 6493920521460625080328) (lf 3244303) (lf 3244303))) (node (node (lf 153933305774088) (lf 83569997578264) (lf 1071967769371410506) (lf 153933305774088)) (node (lf 105015575691422) (lf 1026937269984591924) (lf 105015575691422) (lf 105015575691422)) (node (lf 107598678076773038304280612) (lf 1130488178797658132) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408193) (lf 891813890416492552) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 9150539907251877609496) (lf 2886000675) (lf 2886000675)) (node (lf 1646791) (lf 109958276907066) (lf 1646791) (lf 1646791)) (node (lf 13429720636300764741676) (lf 134702926397502) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3424633) (lf 720660612706942996) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 83572212170776) (lf 792714905257377812) (lf 1204357)) (node (lf 125905692565667) (lf 1035922479140667432) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 1035951066443415610) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958547) (lf 134702523777060) (lf 958547) (lf 958547))) (node (node (lf 614411) (lf 125353654517812) (lf 101165405372442) (lf 614411)) (node (lf 103915728511141) (lf 125351439925288) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308434414017740820) (lf 1008918473831350348) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007277) (lf 1130512370872401982) (lf 2007277) (lf 2007277))) (node (node (lf 14161191059) (lf 1026937269984591883) (lf 7305766428382346068006) (lf 14161191059)) (node (lf 105015777091763) (lf 1116987273641803820) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008927827197329612) (lf 1130507969201946632) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3440925) (lf 7010456377123196321800) (lf 3440925) (lf 3440925))) (node (node (lf 6789122479188201341064) (lf 819738698957897752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 954863182198292534) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 1130493676490096662) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457357) (lf 720657313635139596) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409359877) (lf 1035911486507892760) (lf 747685509140365334) (lf 1409359877)) (node (lf 819750800901554310) (lf 900819985864507432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 981896874993221696) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1130507971215212582) (lf 2023635) (lf 2023635))) (node (node (lf 7527046280383705464964) (lf 4295442443) (lf 101166479573034) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 7822239236948668891180) (lf 3154468903) (lf 3154468903)) (node (lf 1630359) (lf 9150611997831264501844) (lf 1630359) (lf 1630359)) (node (lf 2105569) (lf 1130514570432561222) (lf 2105569) (lf 2105569))) (node (node (lf 117108257235077) (lf 1026943869403299936) (lf 891813893100847152) (lf 117108257235077)) (node (lf 12416630936) (lf 125351036928052) (lf 12416630936) (lf 12416630936)) (node (lf 23623114846) (lf 1130488178260787212) (lf 23623114846) (lf 23623114846)) (node (lf 3260715) (lf 6272631650169745866760) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 83569997725720) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 8412616117599299239990) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755017) (lf 1130534358420930582) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408225) (lf 6493929530858903093260) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074183301) (lf 109960491499560) (lf 6494019608349008805910) (lf 11074183301)) (node (lf 10920940888539839889416) (lf 116553870213160) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14966972619) (lf 125351439925312) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 1103490771766001706) (lf 2007253) (lf 2007253))) (node (node (lf 1433739) (lf 7114014731) (lf 1071961175657136190) (lf 1433739)) (node (lf 8781505959783715651750) (lf 1026915279751872556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101239497) (lf 1117018059967381604) (lf 15101239497) (lf 15101239497)) (node (lf 3178761) (lf 5460866824533992112136) (lf 3178761) (lf 3178761))) (node (node (lf 87421443301523) (lf 774702701744554008) (lf 130854232637544) (lf 87421443301523)) (node (lf 4362592315) (lf 1008916274136809524) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 1103490769752735756) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 6494019600652427411464) (lf 3408183) (lf 3408183))) (node (node (lf 14966841503) (lf 900803495471939608) (lf 14966841503) (lf 14966841503)) (node (lf 113812943986883) (lf 116553870213178) (lf 113812943986883) (lf 113812943986883)) (node (lf 58830516477995) (lf 1130534358689366042) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 828755799320117260) (lf 3457387) (lf 3457387)))) (node (node (node (lf 40134926016521) (lf 1026915282369413164) (lf 8781559988681230073878) (lf 40134926016521)) (node (lf 1417261) (lf 112157300195368) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 8486484168583169130568) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 138000521297968) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187981) (lf 136348770959424) (lf 101166076461092) (lf 1187981)) (node (lf 12282388643) (lf 9150503889449974857772) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 1130488177992351752) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162391) (lf 7453151213295266594824) (lf 3162391) (lf 3162391))) (node (node (lf 10268893333) (lf 774702703086764056) (lf 10268893333) (lf 10268893333)) (node (lf 21475369008) (lf 1008926169741606964) (lf 21475369008) (lf 21475369008)) (node (lf 1099008066820260036) (lf 1130496974890811412) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3547567) (lf 7231979435594699227144) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 9150566928849641881624) (lf 11476967587) (lf 11476967587)) (node (lf 13490495625) (lf 1008918473160097850) (lf 13490495625) (lf 13490495625)) (node (lf 15906676941) (lf 134703463268422) (lf 15906676941) (lf 15906676941)) (node (lf 3539321) (lf 765699907515662356) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 891800697082265620) (lf 286725)) (node (lf 15235080355) (lf 9150620972045170425880) (lf 15235080355) (lf 15235080355)) (node (lf 58829174317131) (lf 1008922871206674490) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960527) (lf 138003608764510) (lf 7449960527) (lf 7449960527))) (node (node (lf 79791760605869319544422404) (lf 9328607284) (lf 792721505682587674) (lf 79791760605869319544422404)) (node (lf 59926403964941) (lf 1035944469373550632) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916739) (lf 1008916274808094792) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284664) (lf 134703329247300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319057) (lf 1026930675263766600) (lf 828759099599880230) (lf 1319057)) (node (lf 11363716796102272647188) (lf 8412697176895033917484) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029675210) (lf 1130493675550572552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326231) (lf 6272568599774962565128) (lf 3326231) (lf 3326231))) (node (node (lf 10268893321) (lf 83566776451096) (lf 10268893321) (lf 10268893321)) (node (lf 5570650179) (lf 1026943867054456884) (lf 5570650179) (lf 5570650179)) (node (lf 57731273482279) (lf 1130507970007253012) (lf 57731273482279) (lf 57731273482279)) (node (lf 3227975) (lf 8781505937789120135176) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 83572212318232) (lf 1071957876316946452) (lf 1335431)) (node (lf 125355399856260) (lf 4295393320) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 126450951569466) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 1103492970386636836) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 136348770959412) (lf 792723705108496420) (lf 1155085)) (node (lf 6936768500368374268044) (lf 819749693805723692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832803989) (lf 1117004865827848268) (lf 14832803989) (lf 14832803989)) (node (lf 1810621) (lf 1130534361105285182) (lf 1810621) (lf 1810621))) (node (node (lf 14161240211) (lf 116555346771979) (lf 891803992664358950) (lf 14161240211)) (node (lf 101717107859607) (lf 981884780365135924) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756454942) (lf 1103492968507588616) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162407) (lf 747685508200841224) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897410068490) (lf 8412535036313332006936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926090784102505085681668) (lf 100062672142390) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 138001058545686) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490133) (lf 828743704692031500) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630618117) (lf 94567060045864) (lf 891800697216483350) (lf 4630618117)) (node (lf 26940786663461) (lf 1116992771199516712) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 1008922871206674496) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 1130525563401519142) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 116553870163979) (lf 891809493980594224) (lf 647185)) (node (lf 7449600047) (lf 900814488306401324) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568218308758) (lf 9150593986731289870426) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227907) (lf 1130534361642156102) (lf 3227907) (lf 3227907))) (node (node (lf 116558232961156) (lf 1035953267681312868) (lf 8781541988576371720240) (lf 116558232961156)) (node (lf 16644513944) (lf 112155286831156) (lf 16644513944) (lf 16644513944)) (node (lf 1843421) (lf 1130493675819008012) (lf 1843421) (lf 1843421)) (node (lf 3178801) (lf 7453223270889304653832) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 981868287690801176) (lf 6375596055) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 8043735279319965663286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139051561) (lf 1130494776270176282) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375461) (lf 738678309214519308) (lf 3375461) (lf 3375461)))) (node (node (node (lf 73735) (lf 123154362794024) (lf 7305703369191469744150) (lf 73735)) (node (lf 58827831894059) (lf 136347495432232) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695949) (lf 8412634141893413404744) (lf 1695949) (lf 1695949)) (node (lf 974951) (lf 138000118644778) (lf 974951) (lf 974951))) (node (node (lf 1433759) (lf 109960491499584) (lf 130852622024808) (lf 1433759)) (node (lf 11215841098488869093392) (lf 8043681230626878980140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711852185) (lf 138000521404464) (lf 16711852185) (lf 16711852185)) (node (lf 3326217) (lf 7010393326728413020168) (lf 3326217) (lf 3326217))) (node (node (lf 12282175639) (lf 900803493189976088) (lf 1071964470836527172) (lf 12282175639)) (node (lf 4228341791) (lf 954875276826345524) (lf 4228341791) (lf 4228341791)) (node (lf 1035953273856082082) (lf 1130525561656688652) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440955) (lf 8191120055436793167880) (lf 3440955) (lf 3440955))) (node (node (lf 123156108132504) (lf 918817893981454360) (lf 123156108132504) (lf 123156108132504)) (node (lf 1646665) (lf 136347495432250) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 134701584220202) (lf 1941613) (lf 1941613)) (node (lf 3342703) (lf 7453376395475658784780) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548875) (lf 3539325) (lf 1071944682177413140) (lf 548875)) (node (lf 1351717) (lf 94562295316520) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 1117009263874179130) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 138004682506350) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 900799099506311300) (lf 109960491499572) (lf 909815095994433562) (lf 900799099506311300)) (node (lf 59926403915789) (lf 1035947767908483112) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728659) (lf 1035937872572366920) (lf 1728659) (lf 1728659)) (node (lf 2105595) (lf 138003608961118) (lf 2105595) (lf 2105595))) (node (node (lf 1812111379) (lf 1117002667811340360) (lf 855785095410728998) (lf 1812111379)) (node (lf 30239992635415) (lf 8412724198492798189612) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 1130496974085505032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522841) (lf 7453160220494521352200) (lf 3522841) (lf 3522841))) (node (node (lf 101715094446217) (lf 954846689523826712) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161584323) (lf 1035953265466703924) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1103503964429336596) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162443) (lf 8191246156226359771144) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 918817896196046872) (lf 8191246162823429537812) (lf 1597579)) (node (lf 56628540153895) (lf 123151745187880) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551661581) (lf 981894675969933376) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023669) (lf 134701181108260) (lf 2023669) (lf 2023669))) (node (node (lf 5167489029) (lf 100064618348598) (lf 792724804620124198) (lf 5167489029)) (node (lf 8707709974640019669132) (lf 954857684640104492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1827027) (lf 981901274113589332) (lf 1827027) (lf 1827027)) (node (lf 7986733119) (lf 1103503967650562116) (lf 7986733119) (lf 7986733119))) (node (node (lf 5704425491) (lf 1026940568519524363) (lf 999890383721447462) (lf 5704425491)) (node (lf 7010591510958326464662) (lf 1116992771199516724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967070927) (lf 134699302060040) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 882793497022201864) (lf 3309863) (lf 3309863))) (node (node (lf 119857170497674) (lf 900803493190123544) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111747289283) (lf 981884780365217846) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071983720075411622) (lf 1130512368188047382) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440987) (lf 7453151215494289850380) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9463472261) (lf 9328558120) (lf 828752501456273430) (lf 9463472261)) (node (lf 57727649128487) (lf 119852807700520) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731143) (lf 1117009263874179136) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 1130534359494672422) (lf 2007157) (lf 2007157))) (node (node (lf 81605370723245044590002182) (lf 119856096297018) (lf 108864000491590) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 1008900880973905964) (lf 16040468655) (lf 16040468655)) (node (lf 1745049) (lf 1117012562409242714) (lf 1745049) (lf 1745049)) (node (lf 3318163) (lf 138002266128458) (lf 3318163) (lf 3318163))) (node (node (lf 30238650343447) (lf 126452897759334) (lf 104465953521726) (lf 30238650343447)) (node (lf 1414164371814629418) (lf 125351036977204) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843361) (lf 1103478675124649996) (lf 1843361) (lf 1843361)) (node (lf 3375413) (lf 6494001586253917896712) (lf 3375413) (lf 3375413))) (node (node (lf 12819112095) (lf 1116976278525181976) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 8265123229802647207990) (lf 1630279) (lf 1630279)) (node (lf 13282196222757233557544) (lf 138001058578458) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3506533) (lf 101165808320524) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122439) (lf 9329000488) (lf 8191210135125922136086) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 1026930672914726952) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1843405) (lf 8043735289215570313288) (lf 1843405) (lf 1843405)) (node (lf 2040055) (lf 1130507971886301232) (lf 2040055) (lf 2040055))) (node (node (lf 1187857) (lf 119856096297024) (lf 6494019616045590200356) (lf 1187857)) (node (lf 97318457409680) (lf 900814490588217388) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711753881) (lf 138004682154094) (lf 16711753881) (lf 16711753881)) (node (lf 3326221) (lf 5682263782215928414216) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 1008889885857480728) (lf 999907975907491910) (lf 1253401)) (node (lf 12819284126) (lf 1117004865827602484) (lf 12819284126) (lf 12819284126)) (node (lf 57731139018789) (lf 1130534357749841932) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309887) (lf 792708308187611144) (lf 3309887) (lf 3309887))) (node (node (lf 1335331) (lf 8412670144302153367576) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 1008916274136809530) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693645) (lf 12349341813) (lf 7315693645) (lf 7315693645)) (node (lf 3252619) (lf 6493929535256949604372) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 747678908983590932) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 981879282806915112) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233317385788735498) (lf 119853881704506) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753462198448) (lf 1130496975964553252) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 106507) (lf 119856096297012) (lf 8191120065332397817882) (lf 106507)) (node (lf 97318390292621) (lf 1035951066443415592) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 9150539935839179931724) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105589) (lf 1103489673596534846) (lf 2105589) (lf 2105589))) (node (node (lf 10134659219) (lf 1117004867103031372) (lf 999900283486847014) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 9150611975841031946284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 138001058430984) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 6272586614173472079880) (lf 3293467) (lf 3293467))) (node (node (lf 10805780617) (lf 1035911484024455192) (lf 10805780617) (lf 10805780617)) (node (lf 15235342531) (lf 136347495776308) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 134700913049622) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293515) (lf 1071931485487693832) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7158066364012550996100) (lf 1008889888475185176) (lf 1071938082557460500) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 136347495333928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980293) (lf 109958276907072) (lf 13758980293) (lf 13758980293)) (node (lf 2007219) (lf 1130500274633703462) (lf 2007219) (lf 2007219))) (node (node (lf 112711552835717) (lf 1035927979182309430) (lf 891803996422455334) (lf 112711552835717)) (node (lf 3288719399) (lf 1116987273641361452) (lf 3288719399) (lf 3288719399)) (node (lf 2023647) (lf 1008922871877861460) (lf 2023647) (lf 2023647)) (node (lf 210014640521278) (lf 1103512763743715396) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5704425477) (lf 119853881704459) (lf 7453376411968333201450) (lf 5704425477)) (node (lf 9076653869361651826838) (lf 116553870164020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 23623114846) (lf 1103463281961631756) (lf 23623114846) (lf 23623114846)) (node (lf 3162411) (lf 87970057879560) (lf 3162411) (lf 3162411))) (node (node (lf 19059130380) (lf 1008889885857628184) (lf 19059130380) (lf 19059130380)) (node (lf 125908377215173) (lf 1116992771199598646) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 134700241584150) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293535) (lf 720658413146783756) (lf 3293535) (lf 3293535)))) (node (node (node (lf 10000375941) (lf 9060220968) (lf 6494001593950499291158) (lf 10000375941)) (node (lf 57727112224777) (lf 7114014760) (lf 57727112224777) (lf 57727112224777)) (node (lf 1827023) (lf 1117012562409111616) (lf 1827023) (lf 1827023)) (node (lf 958517) (lf 1130507971483648042) (lf 958517) (lf 958517))) (node (node (lf 1433745) (lf 126450682773515) (lf 130854233047150) (lf 1433745)) (node (lf 12819226791) (lf 918828887084367916) (lf 12819226791) (lf 12819226791)) (node (lf 2040009) (lf 9150621011627589025888) (lf 2040009) (lf 2040009)) (node (lf 3514795) (lf 1130534363252768862) (lf 3514795) (lf 3514795))) (node (node (lf 10256632912558071889926) (lf 1117019160754192486) (lf 108864000032838) (lf 10256632912558071889926)) (node (lf 1548460) (lf 918844280247222324) (lf 1548460) (lf 1548460)) (node (lf 6913040483) (lf 1103486371706159116) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 7453232278088559411208) (lf 3506485) (lf 3506485))) (node (node (lf 14966579355) (lf 8265042148516679974936) (lf 14966579355) (lf 14966579355)) (node (lf 12027736542807803314182) (lf 1116992771199942710) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 59930564976683) (lf 1130514567479771162) (lf 59930564976683) (lf 59930564976683)) (node (lf 3178857) (lf 87970326315020) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1122313) (lf 94561892663303) (lf 8781541974282720559126) (lf 1122313)) (node (lf 95669055742090) (lf 954875276826345512) (lf 95669055742090) (lf 95669055742090)) (node (lf 1843345) (lf 9150539933640156676168) (lf 1843345) (lf 1843345)) (node (lf 2023607) (lf 1130514568956166192) (lf 2023607) (lf 2023607))) (node (node (lf 9731940489) (lf 7114063883) (lf 7453277329477995986980) (lf 9731940489)) (node (lf 3557187619) (lf 8265060173910305767468) (lf 3557187619) (lf 3557187619)) (node (lf 52232909905947) (lf 1130484879457419272) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260687) (lf 828743704423596040) (lf 3260687) (lf 3260687))) (node (node (lf 88520954929301) (lf 1116976278524985368) (lf 1071978764487688286) (lf 88520954929301)) (node (lf 175926223028272) (lf 1035944469373550644) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678058756990325784612) (lf 134700913033236) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440961) (lf 909828288926007304) (lf 3440961) (lf 3440961))) (node (node (lf 3422904355) (lf 8412697165899917639704) (lf 3422904355) (lf 3422904355)) (node (lf 13490512009) (lf 1117002666804314170) (lf 13490512009) (lf 13490512009)) (node (lf 1941733) (lf 138001461280830) (lf 1941733) (lf 1941733)) (node (lf 3449251) (lf 7453178241490100633620) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 83571943833624) (lf 855785094202769428) (lf 1335429)) (node (lf 125905692565637) (lf 94565113888808) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 123152416636986) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958515) (lf 1103486373316771876) (lf 958515) (lf 958515))) (node (node (lf 1155211) (lf 126450682724363) (lf 7453340374375221149722) (lf 1155211)) (node (lf 97318390243469) (lf 1117018059967332392) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531287650685190164) (lf 9150593979034708475980) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2007261) (lf 1130514569895690302) (lf 2007261) (lf 2007261))) (node (node (lf 10403111059) (lf 1026937272601968724) (lf 855775195645329446) (lf 10403111059)) (node (lf 101717107957927) (lf 100059450884148) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1103489669972656136) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 7305604282303086018568) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 819738699360550936) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 981884780365168694) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526567) (lf 1130494776001740822) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490125) (lf 6051198665889813790732) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483101701) (lf 83572212711448) (lf 765699907649880086) (lf 2483101701)) (node (lf 1035923583015338118) (lf 954863182198259752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832738501) (lf 1008918473160097856) (lf 14832738501) (lf 14832738501)) (node (lf 2023603) (lf 1130511269750145062) (lf 2023603) (lf 2023603))) (node (node (lf 918828891648401546) (lf 9328656442) (lf 891806195445710890) (lf 918828891648401546)) (node (lf 4228243499) (lf 8043600165833586163756) (lf 4228243499) (lf 4228243499)) (node (lf 2023575) (lf 1035944469642133588) (lf 2023575) (lf 2023575)) (node (lf 3162371) (lf 1130525565549002822) (lf 3162371) (lf 3162371))) (node (node (lf 83572884127876) (lf 1035951068658057312) (lf 101166881767472) (lf 83572884127876)) (node (lf 16644513974) (lf 126450682773556) (lf 16644513974) (lf 16644513974)) (node (lf 2883681) (lf 87970326421516) (lf 2883681) (lf 2883681)) (node (lf 3309867) (lf 6493992579054663139336) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1116976278525132824) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 8486403093894271664182) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500754985) (lf 134700913082394) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440993) (lf 828744804203675660) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 112159514787880) (lf 828755799991205910) (lf 13221666949)) (node (lf 10920940892388331913224) (lf 119852807749672) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 16040714443) (lf 1117018059967332416) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 1130512369530224682) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 9329000506) (lf 891820489096872004) (lf 1695883)) (node (lf 1450033) (lf 94565114052652) (lf 1450033) (lf 1450033)) (node (lf 16711950549) (lf 137997837049864) (lf 16711950549) (lf 16711950549)) (node (lf 3211529) (lf 5534653800828964536328) (lf 3211529) (lf 3211529))) (node (node (lf 100615582834835) (lf 83566373699608) (lf 7305793463174249873470) (lf 100615582834835)) (node (lf 4362592311) (lf 1026930672914726964) (lf 4362592311) (lf 4362592311)) (node (lf 15369789635) (lf 1130512367516958732) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 828755799051681800) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627843104918) (lf 9150485864056349065240) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503794375) (lf 119852807749690) (lf 15503794375) (lf 15503794375)) (node (lf 13355938164705535475786) (lf 134701181567012) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3539307) (lf 8191120057635816423436) (lf 3539307) (lf 3539307)))) (node (node (node (lf 40134926082057) (lf 94567328989228) (lf 1071939182069088278) (lf 40134926082057)) (node (lf 26941055131685) (lf 1117004865827602472) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933443) (lf 981894677043822664) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161204) (lf 1130534360165761072) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805715081) (lf 954873081225707592) (lf 1071957877390688292) (lf 10805715081)) (node (lf 12282388627) (lf 8265096202707324796972) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 87970057986056) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211543) (lf 8191020976244990836744) (lf 3211543) (lf 3211543))) (node (node (lf 88520954929289) (lf 7379472332187444281368) (lf 88520954929289) (lf 88520954929289)) (node (lf 1597507) (lf 1026940568519524404) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 1130500273425743892) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178821) (lf 7305766411889671651336) (lf 3178821) (lf 3178821))) (node (node (lf 12013838499) (lf 8412724187497681911832) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 1026932871938015290) (lf 13490495625) (lf 13490495625)) (node (lf 15906676909) (lf 138001998151750) (lf 15906676909) (lf 15906676909)) (node (lf 3187075) (lf 792721505279934484) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 909815095591780372) (lf 548869)) (node (lf 12013887651) (lf 1116976278525526040) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 1026937269984591930) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 16442982504) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 79791760605869320014209030) (lf 4295393291) (lf 101165808435226) (lf 79791760605869320014209030)) (node (lf 26941055082509) (lf 116555346772008) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 8486529204579442917448) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 134703463465030) (lf 2056411) (lf 2056411))) (node (node (lf 1450129) (lf 1035937874518523976) (lf 7010555472807673069606) (lf 1450129)) (node (lf 1387172460461588500) (lf 8486484153190006341676) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224371956933029675162) (lf 1103473177297993736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408153) (lf 828744803935240200) (lf 3408153) (lf 3408153))) (node (node (lf 12416393367) (lf 83567179104280) (lf 12416393367) (lf 12416393367)) (node (lf 6644392003) (lf 1035951066443415604) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616135) (lf 1103489670777962516) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 7305793433487435923464) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 83571943931928) (lf 855765300040679444) (lf 1597575)) (node (lf 1026915284114751620) (lf 109955995041832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551710789) (lf 1117019159478976570) (lf 59928551710789) (lf 59928551710789)) (node (lf 811059) (lf 1130514568150859812) (lf 811059) (lf 811059))) (node (node (lf 24740152582149) (lf 100059450884103) (lf 101166076919844) (lf 24740152582149)) (node (lf 8707709976289488486564) (lf 94562295382060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295802005) (lf 8265123246295321624660) (lf 14295802005) (lf 14295802005)) (node (lf 9445858999802391134396) (lf 1103490773510832196) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 7748434236364146507923) (lf 116557561544788) (lf 8781541983078813581350) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1008906378532012084) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321435) (lf 1130514566271811592) (lf 15101321435) (lf 15101321435)) (node (lf 3211559) (lf 792721504474628104) (lf 3211559) (lf 3211559))) (node (node (lf 120407194820755) (lf 8486322012608304431128) (lf 120407194820755) (lf 120407194820755)) (node (lf 97926681079912863791333380) (lf 1116992771199549494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 1103486372377247766) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539285) (lf 7010429357724455305228) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483200005) (lf 94560953106443) (lf 87970997403670) (lf 2483200005)) (node (lf 22542605918217) (lf 4295442472) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 1026937269984591936) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 134701315325990) (lf 1859763) (lf 1859763))) (node (node (lf 385055) (lf 116557561364538) (lf 96767761514544) (lf 385055)) (node (lf 11879702699) (lf 918828887084318764) (lf 11879702699) (lf 11879702699)) (node (lf 1843413) (lf 1026940568922259546) (lf 1843413) (lf 1843413)) (node (lf 3252619) (lf 1103503968053215306) (lf 3252619) (lf 3252619))) (node (node (lf 116558434312324) (lf 125353654567012) (lf 891817192172601406) (lf 116558434312324)) (node (lf 34638576115739) (lf 116553870213172) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101304993) (lf 1130494775330652172) (lf 15101304993) (lf 15101304993)) (node (lf 3211569) (lf 8191093033839028895752) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 1008889885857677336) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 8265096208204882935862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 1130496975293464602) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391845) (lf 747685508469276684) (lf 3391845) (lf 3391845)))) (node (node (node (lf 188423) (lf 125353654517800) (lf 7453277321781414592534) (lf 188423)) (node (lf 58827831861283) (lf 918844280247222312) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695945) (lf 8486421118188385828936) (lf 1695945) (lf 1695945)) (node (lf 974903) (lf 1130534359763107882) (lf 974903) (lf 974903))) (node (node (lf 1695903) (lf 112159514787904) (lf 6494001601647080685604) (lf 1695903)) (node (lf 11215908654132681310224) (lf 8265042159511796252716) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711950537) (lf 138001460928574) (lf 16711950537) (lf 16711950537)) (node (lf 3178765) (lf 7305541231908302716936) (lf 3178765) (lf 3178765))) (node (node (lf 12282159251) (lf 918817891967893528) (lf 8191264204709729747014) (lf 12282159251)) (node (lf 96111964126363120197550110) (lf 1008918473160097844) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 134699570495500) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 828759097586614280) (lf 3506491) (lf 3506491))) (node (node (lf 123156108132496) (lf 9150503878454858579992) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729259987013) (lf 918844280247222330) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742821) (lf 138000119103530) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 8781541968785162420236) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3359103) (lf 6494001592850987663380) (lf 286739)) (node (lf 55528088969251) (lf 900814488306286632) (lf 55528088969251) (lf 55528088969251)) (node (lf 99739700883462732043010058) (lf 1008926169741606970) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958065) (lf 1103473179177041956) (lf 1958065) (lf 1958065))) (node (node (lf 900803497552822404) (lf 112159514787892) (lf 87971265839130) (lf 900803497552822404)) (node (lf 11068532859376786292772) (lf 119853881704488) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 9150620998433449492552) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 16443179112) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 1117002668079775816) (lf 882806693175001126) (lf 1812127763)) (node (lf 34638307581975) (lf 1008900881645305900) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 1103478674856214536) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 8191029983444245594120) (lf 3195163) (lf 3195163))) (node (node (lf 10268876937) (lf 981868287690702872) (lf 10268876937) (lf 10268876937)) (node (lf 15235326147) (lf 125351439925300) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365607) (lf 1103512760522489876) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195211) (lf 891787499989942280) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 954846692946640920) (lf 891794097059708948) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 125351036878888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495254455082893380) (lf 1008916274136809536) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2056437) (lf 1103512761596231716) (lf 2056437) (lf 2056437))) (node (node (lf 5167751181) (lf 100064886784054) (lf 101166211137574) (lf 5167751181)) (node (lf 8707709976289488437388) (lf 1008900880973856812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728711) (lf 9150566961834990714964) (lf 1728711) (lf 1728711)) (node (lf 7449862207) (lf 1130525565414785092) (lf 7449862207) (lf 7449862207))) (node (node (lf 3556974613) (lf 1026940571136852058) (lf 8781650069469870669862) (lf 3556974613)) (node (lf 9076653869361651925158) (lf 4295442484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070879) (lf 137997836943368) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 891800696276959240) (lf 3326247) (lf 3326247))) (node (node (lf 981871590588432522) (lf 918817891968040984) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311491) (lf 1026920777310011446) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108012517094375590) (lf 1130514567211335702) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490139) (lf 8191020978444014092300) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 100064886702120) (lf 7305649325995941199894) (lf 10000343173)) (node (lf 57727112241161) (lf 123151745237032) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449862223) (lf 1008926169741606976) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 1103478677137915946) (lf 991349) (lf 991349))) (node (node (lf 1187979) (lf 123151745237003) (lf 111063023747146) (lf 1187979)) (node (lf 11745452199) (lf 1026915279751823404) (lf 11745452199) (lf 11745452199)) (node (lf 1843401) (lf 8486529217773582450784) (lf 1843401) (lf 1843401)) (node (lf 3350935) (lf 1103512764146368586) (lf 3350935) (lf 3350935))) (node (node (lf 84022336846697872777953286) (lf 126453166194790) (lf 1071961177267748926) (lf 84022336846697872777953286)) (node (lf 1414164371814629402) (lf 126450682822708) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17248821409) (lf 1130500272888872972) (lf 17248821409) (lf 17248821409)) (node (lf 3391797) (lf 828753600028393480) (lf 3391797) (lf 3391797))) (node (node (lf 14966595743) (lf 7527172385566955733016) (lf 14966595743) (lf 14966595743)) (node (lf 56629748359235) (lf 8486484158687564480566) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030211084363) (lf 1130507970409906202) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539301) (lf 855771899526365196) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1237127) (lf 136348502523944) (lf 7453367393773962166294) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 1035937872303685672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679505) (lf 8412670170690432434248) (lf 1679505) (lf 1679505)) (node (lf 16712130743) (lf 1130511270421233712) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 125353654517824) (lf 828759099465662500) (lf 1140957193)) (node (lf 1466419) (lf 9150485875051465343020) (lf 1466419) (lf 1466419)) (node (lf 1117015867118911640) (lf 1103458883646619656) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3162383) (lf 720657313366704136) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 1026904284635398168) (lf 8781650087062056714310) (lf 13745439023113)) (node (lf 12819218590) (lf 981901273039798324) (lf 12819218590) (lf 12819218590)) (node (lf 59930162274341) (lf 1103464382010146836) (lf 59930162274341) (lf 59930162274341)) (node (lf 3350935) (lf 855785093397463048) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 8486457120597125791768) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 1026930672914726970) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 16443179168) (lf 7315693613) (lf 7315693613)) (node (lf 3375481) (lf 828744804740546580) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 8191120062033862934548) (lf 1106053)) (node (lf 55528894341157) (lf 1008900880973791272) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 1117012562409111610) (lf 120410416455883) (lf 120410416455883)) (node (lf 974965) (lf 1103478676735262756) (lf 974965) (lf 974965))) (node (node (lf 221195) (lf 123154362794036) (lf 855785094605422618) (lf 221195)) (node (lf 103915460059301) (lf 1117015860944044072) (lf 103915460059301) (lf 103915460059301)) (node (lf 1531287650685304900) (lf 981896876067078220) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105565) (lf 1130511271360757822) (lf 2105565) (lf 2105565))) (node (node (lf 10403094675) (lf 981901276328181844) (lf 101166210678822) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 1035922479409578028) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305037) (lf 855758703843328008) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 6493947543058389352456) (lf 3375389) (lf 3375389))) (node (node (lf 12416458905) (lf 83569997676568) (lf 12416458905) (lf 12416458905)) (node (lf 15235375299) (lf 100059853570102) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 137999447932950) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342667) (lf 5534689831825006821388) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1089541) (lf 1026904287253135384) (lf 7010456384819777716246) (lf 1089541)) (node (lf 127005875298467) (lf 100059450884136) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832738507) (lf 1117002666804314176) (lf 14832738507) (lf 14832738507)) (node (lf 2056439) (lf 134702523793446) (lf 2056439) (lf 2056439))) (node (node (lf 774698310208405636) (lf 100064887128118) (lf 91270203375654) (lf 774698310208405636)) (node (lf 4228259887) (lf 819749694476828716) (lf 4228259887) (lf 4228259887)) (node (lf 1826967) (lf 9150593983432754987092) (lf 1826967) (lf 1826967)) (node (lf 210014103650366) (lf 1130534361507938372) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 5704687637) (lf 119856096428122) (lf 8781541985277836836906) (lf 5704687637)) (node (lf 9076653868811560468630) (lf 119852807700532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 23623114846) (lf 1130484879725854732) (lf 23623114846) (lf 23623114846)) (node (lf 3195179) (lf 1071944681372106760) (lf 3195179) (lf 3195179))) (node (node (lf 156132396138508) (lf 1026904284635545624) (lf 156132396138508) (lf 156132396138508)) (node (lf 125907571875973) (lf 7527172402059630149686) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498697) (lf 137998776467478) (lf 57731273498697) (lf 57731273498697)) (node (lf 3318163) (lf 6051207673089068548108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 9328656424) (lf 828753600967917590) (lf 11074117765)) (node (lf 57727649128457) (lf 136347495383080) (lf 57727649128457) (lf 57727649128457)) (node (lf 1958095) (lf 1026943867054456896) (lf 1958095) (lf 1958095)) (node (lf 2040053) (lf 1103489672254357546) (lf 2040053) (lf 2040053))) (node (node (lf 1695889) (lf 126453166161978) (lf 882809991307231294) (lf 1695889)) (node (lf 16040452263) (lf 954857684640202796) (lf 16040452263) (lf 16040452263)) (node (lf 1646745) (lf 1117015860944126048) (lf 1646745) (lf 1646745)) (node (lf 3547567) (lf 134706147213416) (lf 3547567) (lf 3547567))) (node (node (lf 10256632915856673923078) (lf 136348502524010) (lf 1071965575314260038) (lf 10256632915856673923078)) (node (lf 1564735) (lf 954873077803057204) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1130507969470382092) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 747672311913824264) (lf 3522869) (lf 3522869))) (node (node (lf 12819095703) (lf 8412616101106624823320) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106405347334) (lf 109955995140154) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076801099) (lf 1130525562596212762) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342697) (lf 6493992581253686394892) (lf 3342697) (lf 3342697)))) (node (node (node (lf 22541666230281) (lf 94567328596012) (lf 8191264178321450680342) (lf 22541666230281)) (node (lf 94569476931722) (lf 1026932871938015272) (lf 94569476931722) (lf 94569476931722)) (node (lf 1008919579920498832) (lf 8265123239698251857992) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2039929) (lf 1130525564072607792) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 9329000512) (lf 792723701350400036) (lf 10805715085)) (node (lf 3557187603) (lf 8412634126500250615852) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 1103464381204840456) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 7231790284410349322248) (lf 3293455) (lf 3293455))) (node (node (lf 84122774184073) (lf 774702702281457688) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028272) (lf 116555346772020) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076771388835266596) (lf 137999447916564) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506497) (lf 101164197412872) (lf 3506497) (lf 3506497))) (node (node (lf 6644129827) (lf 8486484142194890063896) (lf 6644129827) (lf 6644129827)) (node (lf 13490512009) (lf 954875276826345530) (lf 13490512009) (lf 13490512009)) (node (lf 1941709) (lf 134703329050692) (lf 1941709) (lf 1941709)) (node (lf 3473785) (lf 738678309751390228) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597573) (lf 83572212269080) (lf 891813891221798932) (lf 1597573)) (node (lf 94569074278532) (lf 1116987273641295912) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982156300426) (lf 1117015860944044090) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974947) (lf 1130507971080994852) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 126453166161972) (lf 8191210137324945391642) (lf 1269899)) (node (lf 103915728511117) (lf 126450951569448) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916741) (lf 1026932872340865100) (lf 14295916741) (lf 14295916741)) (node (lf 2007229) (lf 1130525565012131902) (lf 2007229) (lf 2007229))) (node (node (lf 12013723795) (lf 1035944471588290644) (lf 882796793409601574) (lf 12013723795)) (node (lf 101717107957911) (lf 100059853537332) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338139) (lf 1130511267736879112) (lf 6510338139) (lf 6510338139)) (node (lf 3490077) (lf 7453178234893030866952) (lf 3490077) (lf 3490077))) (node (node (lf 6107127827) (lf 7379517368183718068248) (lf 6107127827) (lf 6107127827)) (node (lf 55530505183301) (lf 1008906378532044854) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 1130496975025029142) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375445) (lf 6124985642184786214924) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 1116976279532273688) (lf 792721505414152214) (lf 4630585349)) (node (lf 1035927981061849222) (lf 1026920777309929512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758931085) (lf 1026932871938015296) (lf 13758931085) (lf 13758931085)) (node (lf 2056419) (lf 1103490771497566246) (lf 2056419) (lf 2056419))) (node (node (lf 918828891447050372) (lf 109960491499578) (lf 93469226631210) (lf 918828891447050372)) (node (lf 7449468971) (lf 8412535047308448284716) (lf 7449468971) (lf 7449468971)) (node (lf 14967005383) (lf 9150621005030519259220) (lf 14967005383) (lf 14967005383)) (node (lf 3187075) (lf 134703462809670) (lf 3187075) (lf 3187075))) (node (node (lf 954846693886673028) (lf 1035951066443415563) (lf 855780693203468336) (lf 954846693886673028)) (node (lf 136351858475160) (lf 7114014772) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843423) (lf 134700912967692) (lf 1843423) (lf 1843423)) (node (lf 3391789) (lf 828752500516749320) (lf 3391789) (lf 3391789))) (node (node (lf 4228112411) (lf 900803493190172696) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 900819988146356278) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273269289) (lf 137999447965722) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490145) (lf 7305586270103599759372) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 116557292929064) (lf 7305676347593705472022) (lf 13221798021)) (node (lf 1400875) (lf 125351036977192) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 1117019159478976576) (lf 14966972615) (lf 14966972615)) (node (lf 991351) (lf 1103492970789290026) (lf 991351) (lf 991351))) (node (node (lf 1302663) (lf 136347495383051) (lf 107762877792324) (lf 1302663)) (node (lf 35737416605737) (lf 1116987273641459756) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101239449) (lf 137998105485324) (lf 15101239449) (lf 15101239449)) (node (lf 3227913) (lf 5682227753418909384712) (lf 3227913) (lf 3227913))) (node (node (lf 10268893331) (lf 819738698689347608) (lf 882809987549134910) (lf 10268893331)) (node (lf 4362592303) (lf 1035937872303685684) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 1103492968776024076) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 7010528434717234380808) (lf 3522871) (lf 3522871))) (node (node (lf 123705863954585) (lf 7822338305145354944536) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503777987) (lf 123151745286202) (lf 15503777987) (lf 15503777987)) (node (lf 13355938164705535475754) (lf 137999716450340) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3342701) (lf 855785093665898508) (lf 3342701) (lf 3342701)))) (node (node (node (lf 79790579942186610048679940) (lf 1116987274916986924) (lf 738678310154043418) (lf 79790579942186610048679940)) (node (lf 26941055131661) (lf 981901273039798312) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933395) (lf 9150566955237920948296) (lf 5704933395) (lf 5704933395)) (node (lf 206716307144808) (lf 104465953628222) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 11879456905) (lf 954873081494143048) (lf 7453376408669798318116) (lf 11879456905)) (node (lf 100067571941522) (lf 8412670155297269645356) (lf 100067571941522) (lf 100067571941522)) (node (lf 1558297154224209946) (lf 134700912934920) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227927) (lf 666607518621007880) (lf 3227927) (lf 3227927))) (node (node (lf 101715631349911) (lf 8412490000317058220056) (lf 101715631349911) (lf 101715631349911)) (node (lf 4765294659) (lf 1035947767908483124) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 134702523645972) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 7453340364479616499720) (lf 3195205) (lf 3195205))) (node (node (lf 15235063971) (lf 1008889886529028120) (lf 15235063971) (lf 15235063971)) (node (lf 1646729) (lf 112157300195386) (lf 1646729) (lf 1646729)) (node (lf 15906480301) (lf 134703731703882) (lf 15906480301) (lf 15906480301)) (node (lf 3219847) (lf 101165808386068) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155659) (lf 3473789) (lf 999887088139354132) (lf 155659)) (node (lf 15235113123) (lf 819749693805658152) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 1035944469373550650) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 16845635688) (lf 16040911055) (lf 16040911055))) (node (node (lf 684626317392527492) (lf 9328656436) (lf 855771900465889306) (lf 684626317392527492)) (node (lf 59926672416805) (lf 1117009263874179112) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794259) (lf 1026930673317609544) (lf 1794259) (lf 1794259)) (node (lf 958573) (lf 134703731900490) (lf 958573) (lf 958573))) (node (node (lf 1204243) (lf 1035937874786959432) (lf 7305703377987562766374) (lf 1204243)) (node (lf 1499191) (lf 981879283881033772) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1130494775062216712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424537) (lf 7010438362724686807048) (lf 3424537) (lf 3424537))) (node (node (lf 101715631349909) (lf 900803493190074392) (lf 101715631349909) (lf 101715631349909)) (node (lf 13356277955) (lf 123152416636980) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 1130512368053829652) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293511) (lf 7453367386077380771848) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 83572212367384) (lf 7305793440084505690132) (lf 1204363)) (node (lf 125355869642884) (lf 116553870114856) (lf 125355869642884) (lf 125355869642884)) (node (lf 42336231399437) (lf 136347495776314) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 1103503965503078436) (lf 679987) (lf 679987))) (node (node (lf 3020038157) (lf 100059450884107) (lf 90170691747876) (lf 3020038157)) (node (lf 8707655931444491223180) (lf 900814488306352172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510330671253) (lf 8412697198885266473044) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986864223) (lf 1130512371275055172) (lf 7986864223) (lf 7986864223))) (node (node (lf 1220629) (lf 1117009265149542484) (lf 909818391173873702) (lf 1220629)) (node (lf 100617327796375) (lf 1026920777309929524) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321423) (lf 1103503963624030216) (lf 15101321423) (lf 15101321423)) (node (lf 3227943) (lf 101165808287752) (lf 3227943) (lf 3227943))) (node (node (lf 86871821664394) (lf 819738702179123224) (lf 86871821664394) (lf 86871821664394)) (node (lf 112713432342723) (lf 900819985864589366) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720846534) (lf 1130507970141470742) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359067) (lf 7231790286609372577804) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 94567328481320) (lf 6272631657866327261206) (lf 4630683653)) (node (lf 57727112241189) (lf 109955995090984) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 1035944469373550656) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 137999850209318) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 119855827861562) (lf 104465953980478) (lf 647199)) (node (lf 11879702695) (lf 954857684640153644) (lf 11879702695) (lf 11879702695)) (node (lf 1745097) (lf 9150612001129799385178) (lf 1745097) (lf 1745097)) (node (lf 3260675) (lf 1130525565817438282) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 1117018060974129252) (lf 909831590682116158) (lf 1237015)) (node (lf 34638576050203) (lf 119852807749684) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304993) (lf 1103475376589717516) (lf 15101304993) (lf 15101304993)) (node (lf 3244337) (lf 738665112659066888) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 1026904284635594776) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172895966150788) (lf 8412670160794827784246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196222757368004680) (lf 1130500273828397082) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424613) (lf 765699906978791436) (lf 3424613) (lf 3424613)))) (node (node (node (lf 319495) (lf 126452897726504) (lf 855785094336987158) (lf 319495)) (node (lf 90067113590792198824411146) (lf 954873077803057192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843407) (lf 918844282260521032) (lf 1843407) (lf 1843407)) (node (lf 7986798647) (lf 134702523875376) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 116557561364544) (lf 828753601907441700) (lf 1695919)) (node (lf 11879702701) (lf 8412616112101741101100) (lf 11879702701) (lf 11879702701)) (node (lf 15101141145) (lf 138002266234954) (lf 15101141145) (lf 15101141145)) (node (lf 3195149) (lf 7453115184498247565320) (lf 3195149) (lf 3195149))) (node (node (lf 12282224791) (lf 954846689523728408) (lf 909835983359918150) (lf 12282224791)) (node (lf 105015575691422) (lf 1026932871938015284) (lf 105015575691422) (lf 105015575691422)) (node (lf 59930430971973) (lf 137998105378828) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522875) (lf 7010555456314998652936) (lf 3522875) (lf 3522875))) (node (node (lf 1008894837821472912) (lf 8043735262827291246616) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 40136939708425) (lf 954873077803057210) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742797) (lf 134701986873392) (lf 7315742797) (lf 7315742797)) (node (lf 3359091) (lf 6051207677487115059220) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548883) (lf 3383707) (lf 828753600833699860) (lf 548883)) (node (lf 29140078370853) (lf 918828887084204072) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291179273090748661770) (lf 1026940568519524410) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941681) (lf 1130494776941264932) (lf 1941681) (lf 1941681))) (node (node (lf 900803498022609030) (lf 116557292929076) (lf 6493992588950267789338) (lf 900803498022609030)) (node (lf 11068532859376786243596) (lf 1117012562409111592) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569875) (lf 1117002666804592712) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 16845832296) (lf 2056413) (lf 2056413))) (node (node (lf 3422773267) (lf 981896878281670732) (lf 891813892429758502) (lf 3422773267)) (node (lf 65425170161703) (lf 9150593961442522431532) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832853205) (lf 1130500272620437512) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 720660611901636616) (lf 3244315) (lf 3244315))) (node (node (lf 12416393365) (lf 1008889885857579032) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 1117018059967332404) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 1130534358286712852) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244363) (lf 8781541966586139164680) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 954846693215076376) (lf 909808495569223700) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 126450682724392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495254455082893324) (lf 1026930672914726976) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2007267) (lf 1130534359360454692) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 900819990092513334) (lf 855775199403425830) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1026915279751774252) (lf 1433647) (lf 1433647)) (node (lf 1728663) (lf 8412724220483030745172) (lf 1728663) (lf 1728663)) (node (lf 210014640652382) (lf 134703328591940) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5704458261) (lf 1035947770123173978) (lf 891813892698193962) (lf 5704458261)) (node (lf 9076653869361651925142) (lf 109955995090996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708908190) (lf 1103512759717183496) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408169) (lf 909815094786473992) (lf 3408169) (lf 3408169))) (node (node (lf 1812111373) (lf 954846689523875864) (lf 1812111373) (lf 1812111373)) (node (lf 125908377182403) (lf 1035927976698970166) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720617126) (lf 1103503964563554326) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539291) (lf 666609717644263436) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 9060171816) (lf 7453223278585886048278) (lf 11074084997)) (node (lf 26940786647049) (lf 125351036928040) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695947) (lf 1026940568519524416) (lf 1695947) (lf 1695947)) (node (lf 958565) (lf 1130500274902138922) (lf 958565) (lf 958565))) (node (node (lf 1187975) (lf 125351036928011) (lf 122058140024926) (lf 1187975)) (node (lf 12819226795) (lf 94565114003500) (lf 12819226795) (lf 12819226795)) (node (lf 2040033) (lf 1026943867457142880) (lf 2040033) (lf 2040033)) (node (lf 3416479) (lf 1130534361910591562) (lf 3416479) (lf 3416479))) (node (node (lf 10256524826167014998022) (lf 1117019160485757030) (lf 891820490707484740) (lf 10256524826167014998022)) (node (lf 1414164371814563866) (lf 7114063924) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17248821409) (lf 134702523580428) (lf 17248821409) (lf 17248821409)) (node (lf 3424565) (lf 7010510420318724866056) (lf 3424565) (lf 3424565))) (node (node (lf 10671579287) (lf 7822320290746845429784) (lf 10671579287) (lf 10671579287)) (node (lf 12027628456416746422278) (lf 8412724203990356328502) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030211084331) (lf 1130511268944838682) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359079) (lf 891800696545394700) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1368199) (lf 136348770959400) (lf 7453376400973216923670) (lf 1368199)) (node (lf 783720904639398026) (lf 109958276907048) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1843401) (lf 8486457146985404858440) (lf 1843401) (lf 1843401)) (node (lf 2023655) (lf 1103490772168654896) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 126452897726528) (lf 7010555471708161441828) (lf 3288473613)) (node (lf 3691421747) (lf 7822338316140471222316) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 1130480481410842632) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 6124985639985762959368) (lf 3211535) (lf 3211535))) (node (node (lf 153933305790484) (lf 1035911484024356888) (lf 1071965570348154950) (lf 153933305790484)) (node (lf 105015575691422) (lf 1008922871206674484) (lf 105015575691422) (lf 105015575691422)) (node (lf 107598678076773038304280644) (lf 1103466581033435156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375425) (lf 882806691161735176) (lf 3375425) (lf 3375425))) (node (node (lf 2885984291) (lf 954846691000483864) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 1035937872303685690) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 16845832352) (lf 7315497005) (lf 7315497005)) (node (lf 3408249) (lf 675621314945531924) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 83571943735320) (lf 765693307493105684) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 1026915279751708712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410282221763) (lf 1026943867054456890) (lf 120410282221763) (lf 120410282221763)) (node (lf 958563) (lf 1130500274499485732) (lf 958563) (lf 958563))) (node (node (lf 352267) (lf 123154631229492) (lf 891813891624452122) (lf 352267)) (node (lf 95119232770189) (lf 1035953265466703912) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531287650685304852) (lf 9150566957436944203852) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2105533) (lf 1103490773108179006) (lf 2105533) (lf 2105533))) (node (node (lf 12013707411) (lf 1008922873824018516) (lf 1071957877524906022) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 9150620983040286703660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804045) (lf 1103486371437723656) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 828747002958528520) (lf 3391773) (lf 3391773))) (node (node (lf 12416393353) (lf 1116976278525083672) (lf 12416393353) (lf 12416393353)) (node (lf 8338874188302428700867) (lf 900819985864540214) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 1103472078725873686) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 5682263784414951669772) (lf 3391821) (lf 3391821)))) (node (node (node (lf 872488965) (lf 1035911486239457304) (lf 8191048005539336503318) (lf 872488965)) (node (lf 127005875364007) (lf 100059853537320) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980237) (lf 954875276826345536) (lf 13758980237) (lf 13758980237)) (node (lf 2023651) (lf 138001058676774) (lf 2023651) (lf 2023651))) (node (node (lf 918813498284261508) (lf 1116992772475125814) (lf 1071947981517602854) (lf 918813498284261508)) (node (lf 7449485359) (lf 7379517379178834346028) (lf 7449485359) (lf 7449485359)) (node (lf 2023623) (lf 1026937270387376212) (lf 2023623) (lf 2023623)) (node (lf 2105593) (lf 1103492972668338246) (lf 2105593) (lf 2105593))) (node (node (lf 117108257235091) (lf 1117012563684425818) (lf 855785096081817648) (lf 117108257235091)) (node (lf 136901614297241) (lf 123151745237044) (lf 136901614297241) (lf 136901614297241)) (node (lf 23623114846) (lf 1130485979237498892) (lf 23623114846) (lf 23623114846)) (node (lf 3244331) (lf 6125057697579801018376) (lf 3244331) (lf 3244331))) (node (node (lf 19059081228) (lf 1035911484024504344) (lf 19059081228) (lf 19059081228)) (node (lf 125908377247941) (lf 7822320307239519846454) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498665) (lf 1103512760656707606) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375457) (lf 6272568601973985820684) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 109960223064104) (lf 8781397859094644441110) (lf 13221601413)) (node (lf 10920940892388331929636) (lf 109955995140136) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893198023) (lf 1117015860944044096) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 1130511270018580522) (lf 2007269) (lf 2007269))) (node (node (lf 1302667) (lf 9060565050) (lf 104464342908990) (lf 1302667)) (node (lf 16040583343) (lf 981879282807078956) (lf 16040583343) (lf 16040583343)) (node (lf 2039961) (lf 9150621013826612281444) (lf 2039961) (lf 2039961)) (node (lf 3383707) (lf 138004682096744) (lf 3383707) (lf 3383707))) (node (node (lf 10256632915856606773254) (lf 136348770959466) (lf 111063023288394) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 981894675969933364) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 1103489670241091596) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 8781397851398063046664) (lf 3359031) (lf 3359031))) (node (node (lf 14966579351) (lf 8486403077401597247512) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 112155286831162) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 137999044902938) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 828753600296828940) (lf 3391851) (lf 3391851)))) (node (node (node (lf 40133852274697) (lf 900814492534374444) (lf 909809595080851478) (lf 40133852274697)) (node (lf 95668988559498) (lf 1035940071326973992) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728595) (lf 8412697192288196706376) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 134701986414640) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456909) (lf 136348502523968) (lf 891813892295540772) (lf 11879456909)) (node (lf 3959873587) (lf 8486421102795223040044) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 1130485978969063432) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 7305577260705321746440) (lf 3326223) (lf 3326223))) (node (node (lf 101715094462613) (lf 774702702684110872) (lf 101715094462613) (lf 101715094462613)) (node (lf 21475369022) (lf 1117009263874179124) (lf 21475369022) (lf 21475369022)) (node (lf 125909316706469) (lf 1130494775867523092) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 1071957875511640072) (lf 3522881) (lf 3522881))) (node (node (lf 11208532131) (lf 981868288764755992) (lf 11208532131) (lf 11208532131)) (node (lf 1646789) (lf 981896874993221690) (lf 1646789) (lf 1646789)) (node (lf 1941677) (lf 138001863934020) (lf 1941677) (lf 1941677)) (node (lf 3506553) (lf 747685509006147604) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138823) (lf 819738704125280280) (lf 999900282278887444) (lf 1138823)) (node (lf 125355869642914) (lf 100059182432296) (lf 125355869642914) (lf 125355869642914)) (node (lf 981896882577490058) (lf 125351439925306) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974931) (lf 1103489671851704356) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 9329000500) (lf 8191264180520473935898) (lf 1400971)) (node (lf 103915460010125) (lf 1117019159478976552) (lf 103915460010125) (lf 103915460010125)) (node (lf 117112149942421) (lf 9150611993433217990732) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941725) (lf 134702925938750) (lf 1941725) (lf 1941725))) (node (node (lf 14161207443) (lf 1035944469373550603) (lf 7453376409769309945894) (lf 14161207443)) (node (lf 105015777091751) (lf 900819985864507444) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087631) (lf 1103490769484300296) (lf 6376087631) (lf 6376087631)) (node (lf 3522845) (lf 8191047997842755108872) (lf 3522845) (lf 3522845))) (node (node (lf 6107389979) (lf 7527091320773662916632) (lf 6107389979) (lf 6107389979)) (node (lf 55531042054213) (lf 1026920777309962294) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 1130500273559961622) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 6272559594774731063308) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 1116976279800709144) (lf 101165808402454) (lf 1409392645)) (node (lf 1035927981531652230) (lf 1035927976698888232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854107422429315212) (lf 1117004865827602496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403))) (node (node (lf 253969) (lf 112155286781963) (lf 101166882226224) (lf 253969)) (node (lf 4228243495) (lf 819749697295401004) (lf 4228243495) (lf 4228243495)) (node (lf 14161600663) (lf 1117009263874359380) (lf 14161600663) (lf 14161600663)) (node (lf 3195139) (lf 138001997692998) (lf 3195139) (lf 3195139))) (node (node (lf 116558434312338) (lf 1117015861950873696) (lf 7453376415266868084784) (lf 116558434312338)) (node (lf 136351858475160) (lf 136347495383092) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321377) (lf 137999447851020) (lf 15101321377) (lf 15101321377)) (node (lf 3457325) (lf 7010501413119470108680) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 918817891968090136) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 9150485880549023481910) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500738633) (lf 1103472078994309146) (lf 66527500738633) (lf 66527500738633)) (node (lf 3514795) (lf 7453160222693544607756) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 116557561364520) (lf 7453250300183650320406) (lf 7231862348606289805445)) (node (lf 58826892337187) (lf 126450682822696) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040714439) (lf 136347495776320) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 1130514568553513002) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 136348770959418) (lf 909835987118014534) (lf 1433735)) (node (lf 35737416572945) (lf 7527172396562072010796) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711852233) (lf 137999045009434) (lf 16711852233) (lf 16711852233)) (node (lf 3260681) (lf 720652915320127496) (lf 3260681) (lf 3260681))) (node (node (lf 100615985504407) (lf 83566776352792) (lf 891817186803892286) (lf 100615985504407)) (node (lf 4362592287) (lf 109958276907060) (lf 4362592287) (lf 4362592287)) (node (lf 15504007363) (lf 1130514566540247052) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 7305676339897124077576) (lf 3359035) (lf 3359035))) (node (node (lf 88521290481808) (lf 8412634115505134338072) (lf 88521290481808) (lf 88521290481808)) (node (lf 15503843527) (lf 125351036977210) (lf 15503843527) (lf 15503843527)) (node (lf 13355929156955920744490) (lf 134701315784742) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3285391) (lf 891813890684928012) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760533807327459983364) (lf 100064886702132) (lf 747685509408800794) (lf 79791760533807327459983364)) (node (lf 59926672416811) (lf 1008922871206674472) (lf 59926672416811) (lf 59926672416811)) (node (lf 1745107) (lf 8412724213885960978504) (lf 1745107) (lf 1745107)) (node (lf 16712130745) (lf 134702926594110) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187977) (lf 981894679258415176) (lf 8781541981979301953572) (lf 1187977)) (node (lf 1387172460461703204) (lf 954857686116761644) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558295504352788506) (lf 137999447818248) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 5682272789415183171592) (lf 3277079) (lf 3277079))) (node (node (lf 10805780631) (lf 9150359763266782461976) (lf 10805780631) (lf 10805780631)) (node (lf 5033730115) (lf 119853881704500) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820014244) (lf 138001058529300) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162439) (lf 8191210127429340741640) (lf 3162439) (lf 3162439))) (node (node (lf 11476983971) (lf 9150593950447406153752) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1117004865827602490) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 138002266587210) (lf 1957999) (lf 1957999)) (node (lf 3375485) (lf 855771900063236116) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p36682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48c603e80cb24621b6293ac22705a6026c938927524f6072c0e881d901ca1a4434682a504f6026c3429279108a37fa93fc2d300de49f618f8238a4f70b4c0378239063e394293ac01b24e91c463ef8710a4f31a142eb8b071b7a49de27a8e02a4eb1a4434682d3013649c415280b501a20db2528c2610c022942939ca1b0c022862938c1ff04ed499e1f683c2a4cb16041eb5251863e0da2420c2cf06d9089e11392651cf5089e42082270d221a3416d82a5059e49428ffc2b300ce032c37886c506d21c9c183822c908347fc4205209a46e0c1c1b44841a41248ec6ec9267044e0a5c7328e91247e36e40dd884087f30fe43915209a4ce089c14d8e7b00aa482472582491a623a448cf8e0aa41301bc16981f7241208e2937c1bb029949b61698330a4d71fec391526980d6021a933c22724c2499692a8e0aa4c71ff438652618d221a3415482ad013e0b3c92e525f855a49760fc8276a4b71fec3bf525981961c3492bc7fd0ddd49560e5925385920db2914c6410c6a01b403783312451089e11392519c16493e0e5836ca49b0434925c0cb0de21b1437e814ea49307449064227844e46c473280d301b20b2473d827b04fa38bc6b5924780aa02d2089c11302d149160c58086a4871bfc3ef8728a42f053403e86f907f31fec36c4227a3fe0db411383f905a60b247258e7b0486087c71751ff8396382a8fcc80f0fcd46c604f91f8908b10dc20e48419082041c0869216908702848d8484180ca0da41b68307055e0b4c0ab8e4b0e0207c411686b58d961caa113c6850c7e18d450991ff044e07640e88ed31bb213d4767836ba386130a113d1ff1436282442391f91cca098c13283f906d617942aa8841108621143428a13044e190431a835506d20db418380d305a60b2472583311cf608b439386c50de21ad406580ef01e235ac7058d312483064402580868d6b48b420486b50bb61f5e40888030fad47fe50488470d0a284c0ea923523fd48f639580cb0d961bd291ac685246947e61678272844f48f46ec81bb23f236e210fc21f0036089a91fc32106d148f60dc923b8d0a48e604e81a8a46f07c41165235823606b2919c0cb0e8648c63fd86eca45f014c05a522d8d0a1124222922b9d86470c767522981ba037c1b843f987f20da2913d2231c5d489606880d306e1488e0fb8238a42301ac04643f98d1a18f431683f91a6201ac572921107f615e21fcc3f90d1a1a2c31e86350c5a15ec2bc8ed70d060174190831f066e36e4725821d049a00b44ac816d1b1e48862528140a43f01bc16981f7047548460458b1781a2034c1b64ae58d1a18f4316804f00a215f2571c65d0d621b5e8bc867687f31a34342863d0c5a0d542bd8579162e0fe41fb841915c62bac767865d080e1ac456f880d08d61b5c57287b723450fe602e83f91dae18f431a83e91d86487c8ca4b178c7a18b434685791dae18d49088aed143a16f458b921fa41216a2908c87d0d0a2c2458c83b1075248421fcc3f91a61487600e921b8062087290cc05107f1485e9068dd8a42b1ac4909c80d0dae1ffe3ff8688a4232be420f84071d9d483e07d8086a41b1a14905c09d035947fe0cf8dd8a2fb19748be436b99d60d541b58b130cba1ac440686d70fda47fa904c31f1d2147e61b483211d210dae267868516062c2c28e91f91da50da61b580e306d11d7616b860b0eb303941b646d58daa1d72367c34d0ebe1d8436b86cf0e961fb43ac82ff0cf2091c18951e7a3ce1d7a100c20104061922903c163066148160cf81b0a407197435951dda3ba1d7a900c7ef23d7200c3a646d18fe21b443b983748a6f1a2429b91eb100147fe32e867aa3fb07f401951fb8dae1dba8fccb0b15b20d5428d83770eea1b4e36987bd0a6947de33286b2a3eb1b5c3b78376a3e70ddc18a91f18ede1d5e4078756a3df14cc8f6c79f23d7200c3dc474f8e9e0ddc3688772a3d320348f3c80f0e95479618091b38d1246cc3a751e38c9a19ea8f0c7190f431fcc3d051df82e21c2636987088f4f203c3d351dd901e1fb28edc10105d54766368875b0629475e38c91d58fe61d3a8e9c20705a209c2137c2cf04dd47461668270a39f14cc8e6c7f10fe61eea8e5c66506b60c4a8e4c019005e0f0225ec4c1097a04928e3c06b01fa021a8e2c1170275470e0508457071e10828e0c113027546fe09d802d044546f617187230ff61d0a8ddc0710cde0f828dcc785236f1f7c37f51b58d121f1c8d9c7f3100907f60fd81fd0c9146c622c8420a35f061c09d51ad832a13b28d5c06b020646a60c983fd0111469e07d81c902f6077a8d2c46101d1468e28e8536a34303ec0e4817b03c1467e07d806b0322021a8c4c0fb00d6064c8c4519d89de46448cb519b831213b20f4c0cf01ba07920f1c1e901a2078a8ccc0e303c9153e03580fd0115151e2a785470d49465e69284f51a511066050838908314656228919380e20fb41c383e087f301ac07f83f9011546460e68541231f114c297518d80d611441f983e0a31701ac07f918987f2022220cc433089e10628c3c68906ea20044018770a30b203c3ff518385a209ca8c0c64d0cf215c43f787c590061f1239fc6890e7e1f9440345158a2a1a928bfc40709fd45f633c917b8d6245e63f69177901e203233ec64d0b8a19f28bac64d0cc219ea242c483090a00ca33bc64d0ced) (ReplayFast.packedGroup 6 0xd343af87630ece203c3f987790e961d6c40a82ff0626084c1228ccf12aa33643599343067e3a04689922515ca021a667d1f70c5a18f4346857b0d0a331428e84cf199d2dfe3678b9316fe47dc9a2881096ff1a145bf851d099e2e1a367c66524061934367932b0cf21fbc9a2c8030ec249ca995c62d0c7a1a342e0857b17191b3e32682f70d9d2ca61b48b2905ee0d343b187f30eb6480c99591cb04963a829a1c685199614742688cd493fb1a144fb851d099e27f29a0d2930e6d4cfe2ff861296530da49018ce516520bc41a6875f101e1d2c3b782ff06ea094475051f5a3ea1d7a901ca5314c20d641bb92030ee14cf63f987f0a6771bd406553398c9a197433d84790fde125c99bc8030f3d480e401876124054cd632982f10601480e9018a52a65b09dc7295329a65a4ca2999d32d17c14cc60339237045a4abc6e2532f9b86373432086351b220cd41868ba3265b0d841ac8bb0a65749cc8fdc37523f61d7a994c35b17451d1613687370e6a1fac3fe87270e8a4c9e91b835b05c94c9617882fea6473a6c2238ea2a64307441b8531f87d600f4040531d838e48ea91ac1cf24694c6e04e8685254f04540d5527385ee0d841a65203869a0bc4518480d901e203490151ff85b618f431a92a7044e35448ff9272a63337142eb8dd2a3ff0b6c9538d5123fe38dc1258e8ea62f03ec0bd8086a54f0b5c953836ca32f465c67c5315834214846ea531389864c3e3429190a54f0b5c8ff86350c7e03940ea81d90c164c3c953531188aa03a2734c0651cc239a40e18156a5c7112422292e2a61f168c261530d83aa0c841b8530ba49e36f2976c115249147fe16d91ff247e0b5c927836d01ca07540ec92ed0c154c260fb821ca60b0954703530384aa375a917c0d101ae48ba976c6350c7e130c2d18de0a3ff47fc0cb92eca603194c98052eda3fe384c16b924f25da4af603580ff010d47fe9828e1305ae493c8d892d5257a0064924928323fd4be603681d526054af68d892bd24924a0c70982d7249e4b5498291ff9bca4be416b82b300ce07c48ff84410c1616048de92aaa57b384c16b924f25aa4c14159822900ce46c4342802d004e00bc98480e50c1610842c081d1250608749778de50d0a284c50d923308124af2984ce13260f0b5c1b653059c260b5c927868503720dc4190923925a14c0e1908168a6030bc48f352f984924be2968d2d11b294bfe2d891c325794bf606592570e694b3e3fd87329c270b6c9674d439c26350c6a452fb81e6021a97cc24b1a5948263428e5f2386396a362c067056e032c37886c50e4e482297bc1f10b2608ca97ac067246e08c42c98e5aa5e71fac39352f1821a4a2a939c5a924e54bbe12182491a05384e142827d1c254bb600c804b009a492496ccd3f1aea06bc6de52cd8302021a36ec7eb0db94a8e3428d2523863482920c06704924b3291fd23f1aa24a8c92086851b364b640e18de12322390a951c091012a025c6e18e3103a24a8a920c0eb01e23784683806b24814b666a88d9b25b2089c97282b706d24bae183928aa5d301940a752e78bae3902972c685088e112c971ce41238638fa945c0652515490607880ef1a0e49046a252d9820e043496c51e785fe479c1a652e1901e1d7a96fc5870b263afa96ec10325b7152c0f352d9a492370a96bc6850142470c20e84371ab54b560788cfea5a7194c17f92010cf14b460dd8dbca52b1cd494a82e2a59f1a3434586129a8709ec6a152cd807201f2965ce410b263ae2373c7fd0dcd48ce91982e2a5931a146e18dd30b26470c6e851858c521a248c287e6a3f3484c35947c38ae218a48fc87c2a58f03e492352c181324b0403384c11cc206fc06586f10d8a0da4393830704614b0603680eb01e203bc6f28d0b25823522360c2790132019c37786f10d821b143c68727046208bc1838011244a0dc420680d9084602b405d8d48a58b1c94961c7fd0e694b060bd804b07e60222948d2910e4d4afe03392aaa57b390469292ab01e246f295dc6ed0ff61b92942c0ef050a0b8a93cc09b24f1211622788448d9b111c2258eb88d971e2406586cd0ded1af6391872b0d7a1b2c36c878725094ae636292b78de2032a95ac0cb0dda1bc435e86c50db21e0c942d28501014ace3f58782a563019c0348e3ea55f07ac13b52ada47e3a2a955c1f1045d4aa62c992a4908b026c3428844a54f190431a833106d14a961c083d6a547483416792a1805a09da94fc685088e112c94ece73238639c291ac09d246949d68e18eba9aa349d493091b124a23544728529b8d0a11348c88e609cd3041c08692491b8935469288d511bdd368e6e891c31ba53546734822724ea494493082d303960dc418383291b46354294cc07d000205326d1cda300de4a640dd810d00ca03bc13e82bd012e4a6c08180e908824a2a94dc0a110f6175c7445299a476372a94bc6e7252b1ff43a24e69a4a239a2946c0a124fb113c074527585a601bc93a81f724fa4a340e58deea51f4a3c06552938fd61bf2948c7eb0de14a3e37991b702994a36169836ca517032c37886c50dfa055a3a4c6cb0e914a269438dd503863642943c1bb037e36c2942c00507a14a0e04a80971b894a0602a821ca4eb0b4c93a836ca4f737140dd8d9c8df31fec37c5275839649d46ee5279809602d293ac1cb24ea37a2926c0652499)) (q (ReplayFast.packedGroup 6 0x73472180e3028e493c71c8ae51b861a1431a863f068e2f6c1b5c4f506d639029c9c2492723093473c538f80b24e360c7813aa717018c122803b00f94e1e36e8746a6f3034406b8035006e00f46aa93791d294cb607180d703d607c4996538189623a629bcc43d016d35c673292031c5d2cf63058e7a95cb2cf40e381d3246a03940719249270e35c4572844d089248b49b5d3790c1535c634286350c7e025c04c836b1cbd2b9692481c71bca071c91a8d7127022b949b581d10372039407180dd01ae018c34281ab005a00bc0838421029a1bfc3ef86f30f0a032c15d82bd04763a6c75185810b464a9474c5381838e01cc96a80ed270237a29c4c2bb056239aa9c0c19b0352071c69f8845270237fa9c3c1c703a6380a572c1c703a62b94701538581ca038c22184471d763b4c9c1c5a30c154df62eb8ec695cb2b9459ecb3d038e3782971c063007a0fac03f52718d0a4b8a572c0e501c6035c3428ae5088a1134224922d0c16168c9388eb895cb2b9492481c726fa37929bfc2c31cc94df69be87830fd61bc40cd81a9038e06e40318073012e0aec06592d51bd24dfc9c0c5d726ed4df69be937ea4cb039407180dd01ae1a1474d91c308423a64018837b24ca09029bfc307038e039407180dd01ae1a1411c8031084237fa9bed249033606a40e3937d0bae3792911c0e301ba488a913c30701c60374913537d838e03940718e0b0c16018c2c092a526f3168c6fd536987ce0f429b2c581047549c6210802f03552cf691a9369038e01cc9bc8b3d25aa37a259ed379038e2cf41248de8967b4d940e392350372035c3428ae5057e485c59e9270a533038c06b9237045a4abc6f2521780c64a643da872b045a00340019216a6f3071c0e993791c054a6603186e10e024a629bdc44d24594de69bc8ae4a5234a441185379838e1ab49bbc60d1c154dd6342835917354dce6ff91c31bf54d969b2936aa6e30934750536f81961bb43fd874305c94db613c82eaa6d748d49b4c1c71b2934de9a98d36a6cf1a1422284491b5a470c6d55365838e07441868df295cb074457253639cd60c346cf5361a6522f8292bc0130196495c35f535f8dea099c39dc7b50e75497670b8e4f013e49729aed35d1bb1480e0fc9202a6bb0d1c732535b884239ca8d7c059235d4d660fc82a88f131db43c4535381360a4c13952bba576032a982c055052e07e410e53038dde032a93fce4f068e39aa924c09f2691483e9aa8378a407027c1488274967b05b46ca49fd83ee49fa3f8c1af1aa91e7e36e86e88e9b04340a64731868e099a33dc06f0d9d18b60e8925284af025c13341a98c8218d40d4808d246a095c19a81d1241d095e90181a9260602349a99249263a27f49828b29044618b4346863d0af21974326822904ae171433d87ef0fe2200c3f9874d0f3e1dcc9ac837507320d6459e8bf105fe0ecc31384951811095e4aa82570e621fd29accbe1264a2d3a4aac64d12a94d5e303863d0c6a4cba9a9c08d263a4c0c6ee5249a46a190431a802d03ee492419a535185ba0de2594c09d0d0a2ca2997c4510b4d4c0e997864d2406094c12789550fe21fcc3b99303167a2d3c9a6c35906e94cbe046931d13f94a9e348868d055a0aac8fdc2c504ed27f604681a900e627f48fd92a7066e2e4a8fdc1a913fa023403992a7066e480c62f8c2706b247ea981d20304a6194c4aa87f10fe61dcc109824f041618b431e868d26060dd41ac857b183d4c0e316863d0d1a15ec62c51fb85e24c041a6824f23f54a9e91a86410c6a0664976832ea4e34a9c6ba520fa47602323b0c8030ec127f60469203241e4d344e489fd06ea093c9a8899493fb26e43b887730eee200c3f987790ec21fc440a834d0c36188435989fd0cf62812907d2351ae336540b6931b1ae902366de932f011a35c49388cf900d601349075271a4e2371c9819202a65f480c0468d7124e2371c997930319f14cbe0c58dcaa4e302346b8927100d6013407e818d010d49c667c920324e24d4c0d483231b9549c6901935926ae01d40b58dcd00c64cbc1638dbd02020bac13c81df1b22070431a863f01ae07349388dd51b8a4a0c15d84c303520c1c34291c31ba6111406586ef0de21ff43f587350dfa09a40068156a6b349546de5357811a35c40d486410c6a37349a6818f02f20cba9a5c0f705360baa046c08d1b9606546de5247813603dc14d9246811b372c9a58dc1024e023467c806b009e4bec8cf92d8a6ab4cf43b9408d811a06a459e8b4f132a0d640b68dcd06423642046cdcb06864d540468cf8a6ab4d2c0d4920326a205b46c8832326a7370c1268dd6a6a326e44e4934f86b24c029a5c1a924064d2c6e58343011a33e41228dc324a20c8c6e68d9102da4d364dc835913910236093868f0c5a18fc03593450952137c028808ca69706a49018b3d169e372c1ac8dcd063e370c1238dd6a69307fc1668276a68f4d144ca812f16e94d16096813513dd4d0e1f38dcea6571cec00987b50d9148fe16382388cf319e48f3c6890fde200c40047318fca1cc2667c6350c7e2dfe0bf84c2965300640d541a983524ca499946cf858e488a0d4c6cf06d2373434288db03522b960e38df28d9f2ca43678bb092ab197433c46cf96520bdc367820b06d233948f38b4e8f5348fc719475f90061ea2367c66505ee480c3678b7f0ca6) (q (ReplayFast.packedGroup 6 0x6e403192272446032c3b486f11b7a37943f5834717c21e0c2eb9368a447111c9944769839a0c2c6a89249062209fc9138ae5250606e403180cb0dda1bcc3fd87df0e861da435693991cc20d1c1b2830724464d9c714522795ca0c2c92492830372018c7058e6526ba0734769922d01961bb437987fb0fbe1d0c3b48365244e4d9e127827b05c109fe18592491aa20c4457292830372039406b80630d0a4d9c13f8dd91c164d740e481cd1b723b4c086922d01961bbc37887fd0fd61c343c181a309ea3b3c8e184211d860dec1c492f1879e0f9c75a427f80c62b941858d5124920c449b39283037209fc97885d72652032c37887eb0f064da29a1c37b07124d0c1e75369a652039406b80630d0a1ab43009369039a37fc8e184211bf60dec1c483d107ce37da9b4c0e501ae018c3428ec72386108475d837b07124da2994c68526ea11349d052f19bca4a6e0e686ad1cc109fe94181b9011a4ca4183827f1bca4a6c0e48cdda5e2367213fc1b901a2035c34283470d521ab413f8cdd0e6a1ff437780cb26ea4e8622581cd24e94e6e8e18ec699bb09ac16e8a5284ff1a14609844709ee032c37787fd0e6a1e34136826b002207d40f9827904fa09fc2079185084602ec66e5367a4924a0c0dc926586e637cc6e68ce51d46394c74e81c9272a369c065810d0dde1ff438687350f1a49942eb84f508260e0c00881a3070a1a9c134834925d709fc8c2526583724e5406586f10fd61e0c97592648d9b1b3476184431d9d4a6637680ca9b47211474d4311a7120ad4729430b861607246f0830b03924a64701830b03922b941888dbc8d931a1422284491b450c469cd936701ca038c188860b0b020c2c0e481b900c61a1404a86c9273a48f4222844926e54e76078860d1bd11b2607180d703d607c4364539b861607249cd53958d0a11142248e9b26f3470c74c5367861607240ea9367057e37ca9b3c30b03923782188c30b03aa0c4469bcd3705820b0c71c4d379c960afc7514311861607247058d370616075494c8ae50d0a4d9c7218e9d1baa0c44730834726f2111c2259275a4ea3b1a9bcc3111cc207c45728dd5012a06e407280d700c61a1406586ef0de21ff43f587350f0609b42eb8ec72386108475d837b0712164c9b4d3691d590c465728dd5012a06e407280e301ba035c031868504ee00c40f581f9084238a476382450076111c91e80cb0b02164c3768ebb0ff60c429b7c4f51ce50c4636c8310a6cf0c2c0e481d50d5a37ca985c6ad1ca5366e2c993688deb1a1437a8df29b33175c6094d37861607240ea929915ca038c34280f101da36f46f98e031c1637a469f9353108a379437acdff06d70d1c2eb84f518250c2e94c830b15ca06e407180d700c636446cd8db1012a0dac9b386f51b3a09dc0fc8d99048a4c2c6dc82c126de48f407880ed1a6e367a9b7c5871b694c2e1858ae51b224a646d880d701ca038c37a8d9d04ee366c0fc8d99048a4d9c1b580950372018c3058581272a48f415f936ea47b48f411746f586164a646d893671b360dac5728d91012a06e407280e300c60ae49bc8db90c161604985822f0e561ed437a80cb272b03c43068d9ea6f30c2c94c8db101c61ab49b7cda7249e3652985c24d1b694a6618581d7039a36521b5c0e301ae07ac0f882771b390c2e3208635028e0dac185929906aa0cd4985533183724e8a985c30d26164dbc99853758d0a111c2259372a6df2eac0cf8b94a6630afc57280e301ae4e6499887230ff61d0c3568dd90c1a371c07882e4a6172b941268dd7049a381c18682bf039a4e84985819f17554c2e342939517354a661b5929926e22b9494c8dcd06d6038c1b9939d06164e949858ea301ca038c30586850c7a18d49b785aca6172b946e68095265a051c0dc80e300c61a14160844d26164d8c9ba822f0e561ed437a878701964de40768e9b1aaa13d49a98c5126ef175c72953758d0a164c74c936fa3863a6c27a8a5aa6170b0403180f126dd4a66071836b15ca493c6de939b25311b2613b8de486172b94071937506e60c2c9858dcc86e707340ec8df286174dd41b580e306160934750924f1c0d0c2e071814726ea4e741b59299274a0c2c15982c126ee4d8a188c3e107c60202185d3a506220c2c996810d00c61b24117872b0f6a1e1c9bc8e9b088a0dca9bcc0e501ae1a148e184211d320dec22483d68d93039407185810c163a8c2c38ea086e7339404a81b900c61bd436480cb01e24de41b980130ee20e0c1c287e990061fa431453a5a65a04340dc8063274a4e8c11653a585660b0473593778c1a3a8a94cc36b01c6493c1b4830725320acc16093771bd14a66031810d03724a649d1c72b0f6a1c040ab539d9d3a493c701537586d6051c57286410c6a0d54186833526ea4e649ce93a1146b0d6451a53a1849a3b429cec30d057e4e729cfc27904cd4e760e6810d0372018c0ab86ff0fbe1ca494c939b849a381a9cccdd5039a36f29bac30d26ea0d540a38ae50a36076c1ac851d0a962e729cac10d012a06e428f851d25162e740ee84cd133201dc5cb436b828e2b9407186850c8218d431f8dc31bc2493c0e683351c72390c9ca836b272f0d6c9ba53959bc2073472180e3028e493c71c86410c6a0cd45728dc301ca035c34293951c6209dc01884211c8213d45d5c68517560d845ed53959bc2) (ReplayFast.packedGroup 6 0x1a141f8854b18f611d421e8e9507d63a8294dc0e301ca0c2c0fa80f11c0e4cac9248e650dea072c94d8e52a6574e0c3068e70967b381c37a81cd01ca07d407880ed167a4ecc0e593ad25ae09ac70386f5039a0c2c0fa80f101da2cf49d992492756072c9d6834709ea175c75d81f5039a03b46b180e501a20fc42a58bf108ea10f475683eb1da1381e70386f4a65321146b15281908a35aa6d1ce9d1aaa13d46d14df79cc2352427a88451cbd2cf63068d4d1cea21149b747698c1a393a37ac30b265207d40768d3f108a37fc18592491bca1da470585d70d0a37cc37a834706fe304c6fb8405087a2ff237ac1f501da34fc4228dff061649246f287691c16175c0788de901822b949418df30dea0d1c70181d71b2a043459e8ddd03ee0a6c9404b3d80c600ec0f7932b04d91da69ce81f586162b9407280e30d0a1da40fa8dd123864e0c9d041f58ed207d4572830b24924a0c0dc80e501c6018c59e936b0392072c0e69373270a032c37787fd0e1a1cd43c6939f27061a149cf91c3277a4df49db810d03460d1c1a48ce51d3a3a6c2eb9369082200441c183850d4e4994134537d9b724df475153bd9ca64eee73093b98d5a39929cfcdab1cb63a649bec10d068e068a9b5d36b26fa076459e87690d0a4e7c9dc8dfb23864c8c1a38c130c06382a9dcd39f26d6038c072830b0ed24df40ec937303ae2cf45729249250606e4031868501961bbc3fe870d0e6a1e347058dfb23864edc08681a3068e37ca9dbcda71b5a48b49b4537da6d60c2c3b48b3d24924ca46f28e0b1be61a141a38dfb1826470c911c6ad26f91bde37b80ca967b1da40fa8ae50616492494181b901ca038c03186852446072c0e693ad26e64eac9c280cb0dde1ff438687350f1a2cf49d891c3276607cc135c6ad1d8d07ce1a385d709ea13dc916826b04da103c67486a903e54ed66d884f51b594ece76984f524554ec676186ad1d754dce9b982bb057a3a649c18ea2a6e749247298e5b27064d9a911d37326d6488c70553afa412111c7325373a6e60764185924926d64ebc917d367245d4ebe9b9936b033e1da4572830b24924a0c0dc80d101ae018c34280cb0dde1ff438687350f1a4e7c6fd91c31c160dcc6ff922d0bae103c1358423015a09e405d8d3ea6e7380c3b4868509ea4dca9c2c6850c1a4dec75d9385273548ae342922aa6d71da418580e501c64daa9d6c6851d323a748e184f51d354eae90484f51cc14ea62eb8e9aa45f394c15e8ea28ed30f2c31a863f0ed248bc1859329a4a237ba917cdf306162cf4572924925064ca40dc806326ce032c9d48e07245d4ea69948b3d06162b9407280e301ba035c34293a108424d6c1c48dcea74f108c20e522fa45e2b94185924925064ca40dc8063167a4d9c06586ef0ffa1cd4386939f068e068c00693a6a73f0c2c9248de4a45f0c2c9248ae525062cf49b393290372018c06586ef0ffa1cd40cf86f10fd64ea49d6819d0dfa4eac0eb922f1b2a35d40b6814ea45f2b941859249250634fc6f28ddd245e07bc9cf53ad9bca37740f7828104cd4eae0cf830b24922cf49b38355265207d457292830372039406880e301ba035c3428e0b1bca380c9b686f51bee0e2421053a986160f2c07180dd0c7a18d40fb93a8a74f099c13c93a6a753169c11d53a783ea4e9606880e305d54db603180cb0de21fac3c186ef0ffa1cd41f3837d07a2160411d81eb26da099a9d0c30b24922b949ccc1a926ff4c646ec53698bae104a9b3c2bb26fd4d9628d83cb26bb18d431f84c2a6b71bc43f5878306f600c403183e726ca0f42994cb3d0896112476981cd1c152cf630681f484ff494474541f584fe07d473581cb1bd107d6185827f01ca038c0fa929f1cf64e0c73884491cea07346f441f58616492413f8e4f05762b946e3834719c64a0c0dc80e501c6018c34280cb0dde1ff438687350f1a2cf473891c31ce648b49c18e7b0bae304c136826b081e1aa427b81f383ea07cc932c5ef230948b615d8347001e00440d1840b04d92cf6572830b24924a0c13f8e4f057606e403180cb0de21fac3c180e501ae1a1473c83e9167a0f441bd838126b52cf607280e30b02161459e4e07879618d431f876983920734261427f95ca0c2c92492830372039407180d700c61a1413f860b0b02168c3b482b51c0e07240e6922d01961bc43f5878324ca4ad49528ecb07ae0dec21052b584aa0fa4913526595ca0c2c9249283056a06e403180cb0dde1ff438680e51ba23aec72d8dab1d7e0d1c0868255034648cc27a827d25ae3ae2916c68d0616492457280e501ae1a44342922d1ba23aec72d8ebf088a0d1c75c841d25ae211420c846904fa0aa475383eb158548b6346830b24922b9407280d70d221a142248443273239847688ec7068e0fa420e884508d2358c154922c9c0f1da415a80e501c609fc346830b0c16168c2c08ae524924a0c0dc80d70d221a146de8de51c0e37ec1a3825507d2489c2218dff083a211423482a91a7e48b613e8ac2a44f018c95a476984fe0c2c07280e30c16168c2c08ae524924a0c0dc806306e6489c6f28e071bf6380c1588768a44f0dcc13f830b01ca038c30585a30b022b9492492830372018c0e583111d423a6474e876987d2112436583d484ff2b941859249250606e40318d510622499413f830b249235441888ae52506)))) (q (q (ReplayFast.packedGroup 6 0x16246cd8ce701da368c1698df71aa1339e0fa84f31d5216246cd86fd057a02849bd81bf012a018c34280cb0dda1fec3728ea31aa239ac6738da28e8b09f43a24ea39d521624734c14f1c6f0b1c6fb4d9b837e025471b82c7273e38dc16386ad1b3538de0a78ebe9b374dec15d806301961bb43fd86e51cf60284342928119cf09f42278745a74e4baa2c4cea909e6162471b874501da368c164939e8e8b13cc75481f50b1238dc37e80a10d0a039c210838906f60abc8e1937b037e025403180cb0de21fac3c18d9b05921d1467385930f51366e27986fd00c64eb471c8d9b1d2938de050868501ce10841c4837b055e470c9bd81bf012a018c71b80cb01da1ab49404e378d5a38da723ce3f0b0a391a71bc6f10fd61e0c9bd806325e23b0a2c4cea9029e16246fb939e8b1307d42798ea30dfa0af43428ea9238602849bd81bf012a053c03180cb0de21fac73487450832113c210802506f603a42c481030b2637823d4c7a91c6d1d1637e8e991c7e1d147384e699cd23aa26fbc0a10d0a37da751c4f31d5207d40df8095068e1ab47514ebf889e4dca751cea301da4a02751ce4b03e20aec34291c301424dec03180cb0dda1bbc3fd87fd0db21cd41338e691cf64d9c13e83891ad610e420f4e698d0a02840a78df7889e041494d842083eb1a1475491c3029e18d431f8df703ea492472982d306e20ca426141f589e637dc37e8ea901424dec0df80950d0a07d473480e7055e0b3c1628421275a38e473583890b2603c412493a11d2939a60fa8ea90d0a028413b80311caf113c21046fd844e3a8a0facdf71d5213cc9bd81bf012a018c7328e311ca60b040fa938525721bf20fac4f31cca38c41608df71ca63aa4050868501ce0b24210838903e91bf637e814f06e20c1c7348d9d261a39426fbcea9014213cc9bd81bf012a018c34886850d1a3afc07382af083a10842118031003a0dec1c4935b24920b1c9d58e571c9e00f41f380f11bee032c05186ed05521fec372877b015e0e946a1856504414d6e7548ebf01ce0abc9ad82c5273a4e7e4228732a73b13cc3428ea923860284210838926f606fc04a806301961bb43fd86d90d5a4d9e0318e4b1d8639ec75a8249007a0f9c040535b89e64ee275fcea9014213cc9bd81bf012a018c34293851d7e01bc92493ab26ce032c20c844f1cae4d6c21053858142053c07580ed1bee09dc011927c9d7f13cc1aa8d371d524dec0df809500c6032c37687fb0dca1ab475f52eb806e02ba75fc0a1012a1a14732827304ee09e401881f9083e38bc2118437007602bc6b54ea989ea13cc9bd81bf012a3b3c75f92eb1cbe4e1474d82d305924dbc754538589ea13cc75852eb89e63afc27a8ecf059e4baa9b7c0f1270a37fa975c6ad1d353afe27984f5029e4e74758c6ad1d9d3aa67208e730e8b092436244f3812a053c0318685033e13cc3a280a12386116c57284211d7639841c48ead007a0f9c4228d6301da3a9c15782cb05aa39d4721827d03e2092413380810dba1cda753c0a108b61a149b7474589e6067c04a80631d8e3a9c15782cb05aa0b5c1688e751c863a7473080f103e209240de8ea91d763ac420487449d63018c065923d0dda16043fd91950db23ab498f8ed09d53110c91e858b1da13a9e22a84f31d8e067c04a814f0c1a39d459e8ed104aa3984753928700da380c081885101d13a9e158825501e2182c2c080630ed23aec9c18e4303e24aac91e872708121fac39b826c8ed303c422192b48b07053c1b6419d833a004a279c095037e1da415782cb05aa0b5c27993ad1cd638e49d48ea089e71da407380d909e613d40df819f012a1a142c191c3083a10cc2358469273e3aa475383eb1d7d3aa61f483e71d61339e031844925721622399c0f101da35322c4c0630f061c9c1e883e71c7639b40f88249045d07d627a81bf012a018c6fb8e4f241238c472b80ed006e112412481f48b070b4416a82cb055e018c6738e5f1ce6390407881f10492182476593a91d724654754803d07d6020436c87fb0e461ccc955822d04ce16242c1830925d54ea607884490b164ad20fac3e703ea032a9d0c3e7244d1da627a814f0ed211549ce93738d0a4dca9cfc51d17d54e761b68e9aa70b4954739476989ea067c0a7868508aa182c3068581167a1da4427937381424dbe210802526dd213e0a784550c1a2cf473993731d9609549c2884f01d14e1673986910d1a4e123b4c4f5037e02549048df70ed2398c22480ed056a4ad259ec09f04ee008c59e53858136357c154827d10e94dce0818dfea6df1a140508e0708392cf6348868d013e09cc13b80e903f22cf29b5c00f079d4a6e01280e89c0f11b40744b3d81f20ab2572c09f05a209dc018868508b6108237ac4550c7a18d404f934905a20c2e2d6860a83eb1bc436e8080829f2b940fa80f101da053c6e38d39108a18349d0414f83ea03b4078830b01ca038c34286f50396073470392d7167a4cac94d814f1d3a3b1c76983471b31053e94d8b3d03ea03b40728e0725ae1bd40e5868526d6304c0a786ad2751053e9b581b915ca0c2c9249283167a1bd40e481cb2536038c07281f501e2381c995937d0e1e1fac37e8db9021a3b0c0318685029e0fc403b8be8a6d71bd40e580e301ca0c2c0fa80f11c0e4cac94d83471d4603b496b8e9b0bae355474c8b3d01a2) (ReplayFast.packedGroup 6 0x492404a8063021e115491780cb0bb2114c74e45d98dde1ff43c684550692492422988d6821f0d241639249033a02540a7806308aa48bc06586ef0ffa1e3408781119ca61bf46fb922b1d35043e04a806301961bbc3fe87350e1a03541a482c700de06743428ce5068e304c9b681a30d5a1aac75a800d0222043c675841904ce3ac42f485d923093afe9c08e9c9d774ddc74d4e37a49206740a786851b324ae471b8ebf068e304c2eb930c9b331a1475d8e611da6470c1a38d991d8d4de637787fd0f1a0d249248e6911af067404a8ed31cc2235c9158ec6a5231ab4705522b87024da213fc27f1cc135c623084c299cb1ab46b846a7837a06fc74e4349829e494c1a4458fa522032a1c2c2b9246d0d260ce814f0d0a163c08283490882183499192af26f10d262c7834907074eac74e43498b1e04146728e39033a02540a780630d0a06fc915860d1a6e1bf406586ef0ffa1cd43c692af1d3201c48e18e9b26ee03a41628e5303e2175c9b48c1304d210441c1838506921a9a9bbc685013e4ddc49a52af8dfa38e4342863d0c6a0f2c2c985b1125e24c46648c1101d20b1472982e704c22c12915c58f1c720254031844f08a2115474d8e991a6e1bf41c0859301961bc43f5878307a20fa4750458f8b1e13cc915522d89624c52915c6850c1a4dec769844b088e4e6c9d8458f9cd218349df81bd012a018c957860d1a6e032c0ce86850b1e0f2c8e1922b245a0d1c9118c12a45b01c40a793d4a45706f404a806301961bbc3fe878d0e6a1c340ce86851ae248ac082834703e248b420688cb04ce108c0568279017635aa2c7cd37033a053c342863d0c6a16c49d8858f0b2624bc608834727ab1ab49e18e608b1f1bbc3fe87350e1a06f40ce80950d0a3b4c6758d71068e07c460981a304ce30443558111021e17a42c79184a55f115469b92af08a24ec2957c63d0c6a0f2c2d893bf037a025403180cb0de21fac39380e701b6067434293d50b2630441a383610d5a39849578232a7ab06f404a806301961bbc3fe870d033a1a147698ceb1ae2113c758834727a7304c9e8c1a30ba617643558111021e46129e7c781279b1ff43c653cb813e0b1407453c9814210729b5d36b03454f1e08081dea7870b149e153c580c6032c37687fb0db20204001923ca787027c13993c185d203a2932c10103c11a9e3539264a77f390c3568e4aa77338c42c68d44a75b35542c68e528b070b5c2c153ab8d0a4eaa185c63d0c6a0abc18553aba32237ca968c19b25a237cc1948370a74f04149c253a18d0a4e7e0508420a73b0adc1608e32a7270c342eb8ba2a70b01bc16380e8a7071a148c88de8a6e71a148c88de50b1a34fa9adce650b1a35aa94dc63d0c6a4a6a9a9c2d51d4d4d268c88e0aa6530b549c153158d0a46446fd44f38d0a053c22084f2a61b12c475c52f180c616049c9923c83eb06f404a81f4a57312c476152ad81aa039c175529b85960c2a943c68523223792940c4591d593afe2588e5a9d5b053c754c68509e538ee2588e3e9aef027c37787fd0d7e1bb43fd86d9012a018c13b801b005a07ac0fc8e0f0076093c009807d0102042c0b583e71aee488471d45898702018c06586f10fd61e0c2c44ea380c6164c122923c9b470b0c04a81bd00c6032c37887eb0f06397c7188ea31cb613046d14ea380c64aa20cec19d1cd3053c342845309e535c637887eb0e4e1bb43fd86d91cca027c9a48e4b06aa34dc0a780631ae20b1412281ed271609dc116816b004600b4183830d02d236e2714c2b5057e38ca6d1c1f51b39366e1688b3c99d31a140a78ce788c213ce29e852e83eb04340f9c30d2515067634284f303ea06748e18ebb03e6339c46b8e9d04fe4ab4943427f9da609fc15e844b012a018c0f884050b2633a491e48d799ce02540de88d699cf03b499448d79da60af434291c31d76112c050806301961bb43fd86e511ae39d4422844f0e8a358a46bc6852386339c7698ebb08960af403180cb0de21fac3c18e691da63aec22580631c86164c1ea41f389e607d47698685033a470c75d844b0142025473093491c860b042c98d9b03e63a740de88d69b3707d4730819d01e24e141628e7491af02849a48e4319ce1a148e18ebb11ae489c674c2491ce9339e34291c31d760f9c20c8eac91af053c1628df6833b13cc0fa8ed3029e18f431a8ec7033a03ac07880ed1c0639d46b1925501363a742c68e610bae0d1c46b8ce7058e03a42288ebb0b4e3b442c28c2299cf3b4c7218ce70b0e3b42673c63d0c6a16a461146c59c863b4c31e86351d7616c42c8c593184516361629352833b13cc0fa8ed31d8e111c0ce8e9d03e639842eb858d04ff09fc721458d89e607d476981f31cc202540cd84051cea0924362931514a510160a7925283e7053c420419d89e607d47698447012a018c0de82c301961bbc3fe870d0e6a1e340ce924903e639820cec4f303ea3b4c2238095037a018c16180cb0dde1ff439a8e43033a39842eb834703e209b20cec1f51c8613cc7698447012a06f403182c3019613dc0ce8e75049210122c4c59307ad101604f82c301961bc43f5872719d248cc13c827503d607e491e822d1c5216442c68309050e46120cec09f0dde1ff435f86ed0ff61b940fa809500c60b149a9827304ee358c13c81eb006e4bac202819c83eb13cc0a78ea903ea)) (q (ReplayFast.packedGroup 6 0x1bbc3fe870d0e6a1e3418586f50dda042c37e8e9923863a6c9bb85d726d21044008842304d209e413e8d5501f202ea085cce50622176404a8685068e304c46581a3001a042c086826704f209f413d92d7167a4edc35685d71b32130475c46ed8dea0c2c2ec809500c6338c08782e124920c4406586ef0ffa1e3437687fb0dca06743428bab0dfa48ac74d80a1108a113c3a28d5497571bd418585d9012a018c671810f05c2492418880cb0de21fac3c186ef0ffa1cd4386819d0d0a0d1c60988cb0346003c006810b04ce09e413e827b167a18041eb4b3d9b1e35ac71780591cd91bd617092491ca20b849248e530bb2338c0878311033a1bd446bd39717551bd69248095060e0c8c66e430b8bb202540318ce3021e0b84924831101961bbc3fe87350e1a0b5418586f508aa182c99485811d324ad475046f585aa01bc0ce8095029e1a141a388cb03460034133827d08aa3a9c30580e9109e160407c8d6726521da46ad430b85aa492422a860b2652160472d92b51cc50b862ec8ce3033a02540318685061634dc06586ed0dde1bc43fd87fd0fd61b643a1870d0e6a1e3439386f505c2235c74c8e390dfa470c1248e9b25564da42c0837f232a3a5246bc19d04ba339469b85d9012a1a141a38c1303460034133827d25ae235c9738e4a91af176404a819d068e068c00081070d0a231c0a78063049248dc955807d060e39940b5816926f90b8637a85d9012a018c1858d3701961bcc3ef87b10dde1ff43c686ed0ff61b64671810f033a053c34282e11d321aac71c8e5323862cf41248e9b01a6235c8ca8e95007a0dfc040840d07c6108c23a84b10a62148c74e48d7813e160470742e18dea0c2c1708e4b1c7635da170c6f50bb20254031830b1a6e032c37687fb0e86338c0ce824911ae0b846d18e658d0a1804609835905c9368e75a8ec291af1bd4185819d1cca48241ff8da311ad0b8604f80cb0dda1fec3a1858f247a0c1c0f5939704ea09e417046f58bb20254031830b1a6e032c37887eb0e4e1bbc3fe87350e1a1bb43fd86d919c60f2c37a8e79068e38e437e82490b264aaa73cc6350c7a16c4087819d012a1a1460988cb03463044006810b0c02099c6c7936704f209f402d8d6b1cdb03e405a46f5861634dc2ec8ce3012a018c37a8e391ca61bf4124809f0b26383e91e8ceb83d609d413c92328deb0c2c2ec809500c634dc0658ce30dea392c7188ceb1d5a35de3568e4299d7039c2278d770702390237ac19d061618d431e83cb0b62176404a80631a6e032c37887eb0e4e1bb43fd874319c6092437a809f24660b9413c939704ea0c1c0f5822c8deb0f2c3428e6525ea164c1b08c1086171764671810f012a018c1858ceb2712032c37687fb0db21bd474c8e39049207c497891951d2a4c7c75046f5812a018c06586ef0ffa1cd43868ce3033a1a141a388cb03460034133827904fa09ec37a8d4580c6032c37887eb0e4e1bb43fd874304924c9a675c455021e053c6758d9b1ca533ae2ec845519c6043c0ce8095029e018c3208635056a032c37687fb0e863aa4718824905ca4e5c6f28335065a040c0be92da8bb306f49d586a686170c2c087938919c6067404a80630d0a032c37787fd0e1a1cd42ec8e39068e232c0d1800d04ce09e413e827b0deb35149638e0e8bb31bc43f587270dda1fec3a18063049248dc95583070b160b949cb8ea086170f2c67184550dea0c2c72981bd0bb20fa47314ce3821e06740a7868519c633ac73d8d511c662c147388ebb1cd311446bd8e4f0bae4e445464d7b859e2cf2582cd511c6639ec34886850c7a18d434683cb0b2616c46648c11151609146bd825d0bae09847398b05108a0aa26bdce4f059e4972675c58319c7043c6718e691c6d338e0878e6b037a1154671924905aa4cac7278ceb07d239e2671c10f08aa39ac0de8ce3033a02540a780630d0a38a406586ef0ffa1c346bd8e711d76366c2588e4f24fe4f4c73a4d7b821e39ac0de819d012a0f2c37a8e4f24fe33ac0d183e7020e042c0868e6d1af6367c0bc805b244148b61a3830d17353aee342929c8f5309243d44eb5897207d46dc4ea9829e366a71bce6b1cf61ab473a4ceb812a018c087938901961bc43f587830dde1ff4386825d033a49fc9b545d9812a018c06586f10fd61c9c37787fd0e1a1bb43fd87430db206747188e53049202040008003034608b41ab82e4869334dc9ce8226821f06740a7868505b60d240379249058e043c22085d9265633ac37e810501d2180c49a4ceba6f606749168d988bb30b1c1e58df70c1a1b32087c349058e053c08781bd25a2495498786a6821f0d24163924900de0b6c0ce814f0d0a043c2ec925519d64cac1138de5020a37dc07489350bae37fa675c4511bf517660878349058e492403782db033a053c672932b1ae238dc2ec8cea9ae31bf40828df71d7603a22ecc6850bb133ae9858e6499cb114c22a827f0d56235e3568d988d57114474c427f88aa1144761411188a2396a087c349058e49240a7810f06e20ca4088860d26ca3aa413f4111821e0d240a782c706e20ca4924811126ca114c13f4111879618d431f8d70821f0d241639249033a02540a780630c1a48bc06586ef0ffa1e340889379012a018c1a49249058e043c306922f019601bc0ce814f0d0a33942ecc34711960414074410f8692) (q (ReplayFast.packedGroup 6 0x373c1f393c50d7a0024117438388b21762187c685238601e40a7806308b62b949d0802f071248346e78dc71ba2370c6e2803d07ce03c412480810db21fec391838325550c26184841d061234dc088830f0e6601e46ec827f1b8e374c6e88dc30132111c29f81c1021e13046c8453f849203c404f807900c6032c37887eb0e4e12e46c8830d19d608b2187c309061e1076924873304fd0d263018db8861f04441848d370e660f2c36680790d0a37646e98dc3061e026403c8dc701e21622184c079029e1154184834906121154088814f2476107223eca0b06b228221d1cdab0746361a20ece2900f2374c6e88dc3096201e40a78d9b1b8a02646e380f1021e37543648d448613053c91d830887470c340b69216862301e40a786850382043c6ca853f0a5d0c2622a811100f21a146e38dd3056a026418482d50c1616046eb8769061f043c8c88dbc8613044403c8dc7029e1a14184852f0a7e36f2184c0791b86026415a810f1baa4ea46eb419da7120c44727411180f206a40a786850c1a04446e686fd013a06b4017819d0bae395c74d419d822206741628e52822318340a7811124920b1c91d86c08223044403c814f0d0a0c2418780a1238610846e8802f03590c3e184860d0222053c91d8079029e374413f807127850c263068d37022201e40a780630d0a1aac1ff80a1083a10842118031005e0dec1c4920d1b9e37646e192c9007a0f9c22583d70efe1e043c387fb0ffa1ed43bd86bf0e560e941d191fb00f206a42f2855519be018c9418dc503e24aac97b8013049a0914187830908fa1f0a355c14f0c1a34dc91d86aa8e67053c91d46ab87961b3403c80631bb2370c6e9827f0b260e0490183d71b821e1c0f682450f6a1cac117427f80f24e62088c0790352053c07386ab24921ccc088827e8e67039c070860d24921b0434280db029e06b4016823b0c7a18d41e585a68deb025c94546c180f206a40a78dd91bee4c62355c07908a6039c06d81a9029e1a14355827f0d8206b40168277022304442eb8df708a23ae2360c4511ba11aae073814f1bee01e4087860d1a6e053c91d844101ce036c03c81a91bb2370c6e993190132480c2c682771b8234e40f580ed1d45180e2eb8d9c8bb301e46ec86ad1ba9100e15f8e308707162c6eb4349a65248ec6e842e1a4b61b620cec079029e1a146e68e53013a4a840d6410f838207146d892351ba9042e72f92031c4901e60a78685033a042c0788079021e1ccc6f4884526de0b841138d51160a38cc7348e7085c30b5c927410f880a01e608580f105c20e0c1a4814f033a0b843428403058e37dc08786fd1d36175c5468095033a042c061834905c2043c37e814f08060b1c0378d710d5637dc74d922b0f1e1fac3c1838100c601e41e7410f829e06740858403058e37dc1a480eb0d0a0d1c60988cb270a114c911814f033a042c17080eb08061a1446593851c16292c2288453021e042a201c349033a042c07682e10d0a100c6aa86fd1c72211474d85d726e22a32208ce390dfa1a1431e86350b623a642c98cc888070d2412e819d05c21a141a38c1308060f2c8e184110d5a175c6cc91911bfd1046342819d06920d1c1708e4b0822292a279c7790eee0de2208c2e1049a3b5a201c685033a0d241a382e10c7a18d42d88c1114960b84342819d18261804725810b1c16190431a8075045626c47488b9b02fa0cd21a4c10b01e20b841a48383a70638da1a4c10b01da0b849b993ad069249249de4349821603b49dc937305c24d6c0a7819d06920e0c9d8807127a90e0e342863d0c6a0f2c2c985b1125e4f521a4c19d05c218f431a84510b624ec42c983490d5a0fa476843498d0a119463c42e1821603c4075819d029e1a1422a860d05c21ccc735809b068e231c07482d51c66292c08580f127210c2e9318780821f06743428075199e26c2085c19d029e043c085844101920c2c1c182271aa20d2422592e51af64ebc12484108707160c185c10b033a1a14185838326f6100c1a38c130c061762201c10b07064dec34293230dfa3a748e1844b26290e0e185810b0882053c1c1806f26520b5475384031d32110c74d44038882053c753819d0d0a0d1c4278c131196100c074846d17ed0e0e085838309e64e5475f44f38706067434286410c6a13cc8c888d7066a13046fd44f389e61a140ce830b068e1b047218249149513ce08586c124e209241858347033a1a1452543838d820c2c08584490706042c2248443021e06741a384f304ba1a44342868d1d8e21141548d630ddb09f456446c182161104087814f0d820b549958ea7088639ca360c10f1cd6042c0ce86410c6a1b047388ebb088a39d4260833511ad1b06085810f0886112473992811ce90c2e085868506164dec360844b088e1bb48c893748ddb1a1493a46c18d0a17669a48ed286934a7c73d430b8216043c0a7830b069248242228ce91cc10d2622492871cc10c2e2208d9a85c3366c727410b821e0674671810b05c2089c6a8834906161ea4208c06300e61a1431e863514962a3430082610bae4bfc545430b821e042c1708d510692089c671819d012a066c0a780630d0a18f431a830b1af638c41248a8d0c022a2c2d883cb24124b0493d80cb0d8248ca185c14f0216039c1b642e18b06042e671810f033a025403186850bb20b8492483110196) (ReplayFast.packedGroup 6 0x1e468581910d0a46447308103012a352407780cb0de61f7c3d881e10a62148a20ec3730d0a339a1a4c067037a0254348868d055237941a381f11bd20d2469f827d01de2b3c133840925f9102e37980ca86e702940d68373080b49dc025806b0c8218d40a788d7066a060497d43738d221a341548de5068e37a493b83498d0a2b2413fc27d1a7d076e348868d05521a146a68d6309ea2b246a1814f02f7013c8cf414f8c8218d419688d6821713442668088814b01e405280d701c6042c67c860d011a09dc00d91ab1b79042e08580a50c8218d40bd833506e601e468c81db1d02064419c410b8c8218d4306814f1c8209fc19a8dad061a0d240858eca86933b3c31e8635068e2e8c30085a9174109fe0a780a5039237fa0a7c60d029e029407180d70c7a18d413f81cd069209dc018840503590d26052827f039a0d24306830f8c8218d419a8de5068e0e8c705427f8c8218d41a483350c1a053c1e580a501c6035c31e830f04ee00c413f84058b524632187d3bb068e102c18743498c1a053c1e580a501c6035c0e481d7035a0fcc202801b04ee0d22202c0d101ba022a1a4d27725223662187c68517462e6c2eb93b28217042c123826b946a28da0d0c30d021a0afc03381f10691053e04a80a501ca4ac494d86cd029e3a6c71c86fd1d324cb41c0859302f6369c08681a10bae394c9d692031c3a010420e41a18c6a38e4072929b0dfa3a642c9863d0b6210120bdc1c91be5053e31a80a501ca4a6c31e85b10c82053c7208ecf25960684072929b1d9e075c135414f814a039494d86350c7a16c4320814f066a05ec0e68421061e37841868d94861f0c3c72392df061f1a1418744218c6a18f42d886851c9636e4761830d1dae162c187cba1033e2f320d0c3351b5a0c345d08359175d05ee9ae814f814a039494d80e301ae190431a81c903ae09fc18793bd04ee053c196927711ad0296052809f058a09dc011807902f633e407e80e90c1a37646e686ad08a637520bdc0a5013e0b1413b80230822029412e81a1275a480c70e80411c72019c30693230dfa3a6c04a809f058a09dc0f58e990702164c0bd8da7021a107600986bf0ffa1e04952417b8c6a01e468c80a5013e0b1413b802d00461634320817a8343029404f82c504ee008c0d08411820a1144074414f81fa053a0d0c0a5013e0b1413b8023080618d431f81a109850d161a286a923090686052809f058a09dc0118403034105ee07e814f065a05a40ba817b25b1100e082830988a603a20d0c60d014a027c162827704fe03f40d0427f80f234c40d4c6ad1a51068601680230c8218d40a7832d030605a20a7c02300364b32087d2bb015d029631e8635014a043c04681bd03761a9c74d8e391ca61bf46d384c10bae16c474c84110b260684611410f835237340e0810f029e36420d4c1bd03761a9c6d3814f89820c22052d28300f209fc306808d0352029468c8e81029e37ca1c1c04d00964b620a7c0fd0322077a052c6410c6a0cd40a78347014a39046d68ecf00ce07c4086830d174618041a4d3a3046502963208635066a053c1a3838301fa02942018347061a0d249b0440b91ae13d49da830d1c8502961a38685114a22a45cd8ba308120d242eb840b021a392c0f881f502ae1bfc3ef86c70e72004c1338035014a09e405a8d6a8807392c1d1c5d726c10e0e03c8d0719ee4e4c69843118c8218d419a80790d0a341c67b8d19232e48b213fc1a90c1a023413f91a7035218340468311070637cc0468e0b1bfe0d1c26086850bae49dc60943838c6a18f42d8827f01fa0e0c74d8e391d321bf495785930bae100a1c1c3831d9e1ab425a8ec6870712d4187c347061e175c35686c4861f18d431e85b11d863b4c27a830e811b4dfc04643118c1a06a41c184b904fe0c4429391a0870737fc31a860d0c7a06a41c184c10b620e8c71c8e990dfa164c2eb84058822100e0cf8c2287470d1c31a863d0b62382c2eb8c231bc2164c6fd43839c064a446f9431186223a6c1b8ceb11d8d0c461888e9d1da60d1c2eb86c4862318d431e85b109ea339418784110bae1bf2187c685068e1ab46088e4b0b163b5a13fc0790d0a18f431a8d071a32349469883470bae304c8cb84c10b62164469042278e6a1c3427a80791a0e346466d81f1068e4f4413641ad80f233fa0d4c6850c1a37948c893bc833b05d4043414f829e0aec15c8e38829f100c72941119d1213d474540798e6604440d68733022201e40a7819d108237120cec19d00f2371c6e182490d0a09fc8e183ff022206a431e8635061e089c2d892c914a228644229260861f160c088427f8e6604440a788410222053c983827e8613118494d41ad829e0b4c1b8831f00f2372a0cec405022301e408887331b9904460888079029e0c240d69249033a4d4c18786852386028403c814f0c6a18fc188841d1ba10c4634291c30142053c31a863f07460e0c03c806306210e8e03c8063246a0c466e392831bb203c422580cb0de21fac3c1844f26864e820d6c30900f206b4187c10f08b212d418841ad822238a43428309238602841ff8079029e0c3c75d8dd11c7e03c491a81ad049204541d1430f82220c2434291c30142053c31a863f061e107691a8383835a00bc210845909850c3e714830f07fe01e40318dd91b8e370c964844b01e209241c193a10712))))) (q (q (q (ReplayFast.packedGroup 6 0x53e088808d0c6a190406583310352495407e814e835303f404686350c820cc49149279011a075416480fd013603a402586410c7a18fc14d92fb011608240ad8033016e0f641d38396829f48a40a7419d8eda1e520a7c14f25b1064602791c6829f01340ce4111814a032e046925505920db406b80dd01a2032c04682c906da034406e80d7029e0444025808b08d202da088c08d05920db406882eb24aa04420a7c08d24aa06b2065c58d23f6006c0d680cb010d0446348868d0556013c8e380cb83164b62046c0cb014a0234594806b022203440d440cb811a4c740654111a4760232065c08d035a065c594806b010e034491d40a580f2344a046c0a5249204446e9808d019637440348443029e36f46e38dcd1b9601e467c80fb2492371415d928300de06440bd80871b82006401a804b00a209ec0a88d391b9e364407784270382043a0a7c111014a01e467c806f01fa36f4188804b010e06446e5411182223a0408880a504ce01e468c80fb00de0644043804d00961fc46c1411184ce0294037814f04fe469c3208635065e235c987811084ff03ec0c8808f03c613941a1415180de07241918168829f09fc1a3815104ce029492480790d221a143468d0f029e0b7c5258bdb05ba2b2468982a503ee0b6216fc07923390b6606582d500de18d431f823906464c4a13fc267014a49240378e5100f2342c07d819105b2021a0a8c267014a492403786910c8218d434681010c1a09fc0a782df06920aac0259317010e06441978e9102a23a221a4c101058e0baa0a7c0790d0a34c48c8814e85bf05ec16f431182020b1c92486910d1a0c440bd82ab05d50c4608082c700de190431a83110036005c91f823b065e4d5c1a2c1c901d10c46080806f23510c3e01883c685bf01bc3208635009e1b3c98b832e84ff0294133924900f2342c13f82d9809a012c6bc81af1a9109fe03c92491a160404037808703223942133c0a5035a01bc1c180ff03530ff404540cb88be4ca2052c267019602946e68dc31b96371c03c8cf90d221a340bd81a91b823714152824304f611f2133c0cb1b7907d604f91828197029434280cb1d3607d48c88e391d3a13d41338e8084e701448c542679cd601e468c817b1c3a090c0d48e6b1c3a1a44342868d1ca60a9413d8a1283eb032c6f941db85a2182a085c06b009e022a065c685019646440854151868e0e8a085c15106e2032c0a880a500f2099c08586ad1a523a2c0d4c0fb00d6027c0c8817b03ea021a0d0c0f503bd042e05281510196042c133814f0342398429381da834302940a880cb0d5a099a0a7c0790351042e73a810b09ea06840a742679c5206f403c86410c6a34c473d8e4b1da603ec033937b09ea053c46b819102f60c1c19a8e2f039207b412181e7045a14c439587b50f66148a0d0c09f00f2343c07d819102f606840fac01b00964a9c13a41a180f249a4687410b8a7e393a065cdff0196038c06b80a502a2190431a810b03ae0cd41878273044e0a5c6f08ce11bd2382c6ca8ddd061a090c51a88d709ee07d4999410b84ce0dca065cdff014a054403c8685034237a413380cb19fe012c0798453021507d62ea85cd068a2e52065ce29037a02546f08e0b26ea34fc03380ef019607d43788d950fd613043c192a91bf5099e0528267080a06b2133c22701be034c0d68e0309ea053c96c804d2489089e04f86910d1a497c13941a1814a054416c8373035a01ac0d0809b01e60c220d0cde1014a38a41a4415184ce1a3434880a50342027c168827304ee07e4156822701ea07ac00d8e2901ca0724305858102a246ac0e480791a0e4bbc67b8067045e0434186933084cf1a3434880a50342027c168827304ee07e4156822701ea008c9884227814a068404f82d104ee008c00d863d0c6a089c06880e50c1609fc0d641518b0207ac011801b1c5206f403c863d0c6a343c7198d9f26c6019c08682330b5a1cac1f987b501121c040b58150844f1a34348809f05a209cc13b81f9055a008c0d680f3262106860de822701c60394305858104ce390472f8dff039206846d64267844e0394071860b014a099c0e481cd05be10242938310881307242c08e291c9e38c46ce8067021a0c347319331049608c216fc0a505be076c29f42df8d221a3415486410c6a0cd403c86851a16393c7188e611b3a13d4186814f157605ec6a14267844e0394071860b01a2037431e863504ce06b4025827f8b5a0fcc0454267814a089c07280e30c160dcc0eb85811c5202546f283471bd2378403381f104ce4aac119824b061a36d2133c1f10e4e1fac39b827f04cd089e0528e29037a025403c82271a4a390472f806703e20d1c6ff82df0096467c74442df9cbe39cc34886850d1a0aa46af827d01de2b2413387350ffa1bbc065851f23223b1a085c52f00d6042a113c0a50d0a10748c884210a7e076c29383470d0a46440528e29037a025403c8d07232e34a40338445044e1ff437787250196235c5ed830705be48da0edc347014a38a40de80950d221a1434682a90b06076c13e80ef159221cc56784f50812390c06581f126bd160e03c8685232e1bb4677453f868e1a148c880790d221a346878e7509ea053c0bd82a51c2e2b241408d4d0a4f012c8d544218d0a464471481bd00f2342c7278e311cc2019c22284f5029e1084025919e8843) (ReplayFast.packedGroup 6 0x1bcc35d4d298fde33925d0c5e51741226e67287ef0ec2226a692c48109510d3e1ac834e975f2ebc0da4d21876e12a239bc7370f7134760b18d198ce6130a689c673065d343e35486ed0bbd0e2e321857b0af201741c583c09a170edc2a74d078ce6058c1974d038a36141267fc6ef0d7533e62ad857899ef15740194cf38a3a13f2677c6f30fee478a675c47919d31eac673c7a1092d339632e91e299c333841804ce38aba156c0194ce18c42478a66fc4810a05337624385049137025404b889a99b70b9c9e047dba6aa0dda0d9c7db0e1a06ca667c1350369332637686a891a71ffc17892e106a1226e469889b18f30bc41a84c2383f209c25d0c099012e2e825fbd1e723c52f3604a809303652ebe09a889a97571d8c99e91e2974315542ef44ff88f213fa5cdc2cf26412cf6033878725661ad495b8009045d2ca604c84470e652c1604d80f501d12aee00c821c951714442844a5180ae02da51ac0590445284e51a81bb142528d651a90350386427251ac1c1037a071481b4a1982061f8a509c1bf037a41aa497c3d111af0b840404309839a040c18448c780ca1d348dc81568dcb1be437248a58cae088a439c03d01e209541f58080909f00f41f383d105c201fa422c04b016d203e29584870a05202e0e7811b034d20260e0830d0299201e243850d0a4a140a402c1151007071c0d3478384f61e0a400c3fd011d1ff62cc859f0c911fee2b1864887230e4c1c8864884130c34104924304591fce1c683c08fe311441f047eb85920baa0c5c04d031506460c081908fcf0b2c175434580da0d12308c6110c1e1a923f2c0e708e91f8e2a081e48fc30b240ec84028fab07643ea47df86fa0f3a3eec05d07810c460ea806d06211f6615985870c091f5616b91a48fa30bc41a547cf8062088a3e4d1eb0ee20dd23e3c1fd0445004e97491b700251f0e22884748343072c0d042a185420a7c35247bf870e0f023dec03107851ed639986f70db21e240408005079d1ece1598587237a08ba0c5c18b24d10cce0dd810d06651ec6011821c8f5b07f411243f987f20e123d4c38707c11e8e32a833c8f3706ec08692e88f330b5c153c45f01d10a8e15386a105450fce1f9810a8f2f46d42ba4795805a089205cc0f9087a02e23c6c38707891e2e08181e08f070ac40f7929504d11dfe344872706ed0e361c6838b0c9106860c381a08efb040c23a477b8e5246dc0ab40b581f202d23bcc67306691dde339832c86674a4c0ab432b865618ec199476d821a055a0a7c1c5029d043e049810e8ed7019c91e458f80ce163a3b4c0990ed11d9e15993a88d7b01a435e4731812e1cc23adc09926d11d5604c922a8e9b1114952474580b246fa208c07108211d0604992ea8103018c040407d80c601f2041c063010501fe031807e810b018c04245738c9e15ca2bac64f0ae908b6033822c815f024c0574269812e09a20d1c09503450f4e03483d287a301a41e8440f8132103a1e7c069079d0f5e03483d687ab01a41ea423380ce08ca117c067045d08c6033823082af01940ab415380ca054a0aac06502a90536032814c881b026420643038ca60c0a180c65306010c1632983048937194424d44998ca2126224bc651092d0bfe32982fe84db025c13644138132104a24ac651092915be327856e8ae3193c2b8415182fa054239ec7f30eb51c1e3f987068e731fcc3e346ab90061aaa39bc8030f2d1cd6401873c8e2f200c38b46838fd61a0a390c7eb0e411cce3fd92988bb31fec2ec472b8ff61e2a393c7790eed1c8e3bc87668e3f1de43aa471d8ef21d02386c7790e3d1c2e3bc870a8dff1efc3de46fd8f7e1eb2379c7bf0f451bc63df879a8ddf1efc38e46ed8fca1f62367c7e50fa11b363f287988d931f943e44629901e18a2363c80f0f9d17c63b685f08d8b1db43f146c38eda1f52360c7b50fc1180e3fe86028d7f1ff43be468990161a2235dc8090d111aae40086888d53201c34446a7900a1a22314c7e70c5117c63ee85f080271b1c00946838d86004a301c6bf0025176635d801286cb0d1c0de82bb06c90e1603383848bab0434032926e8b2303cc02592688b1b194c9924589813e474a2c1c09f23a109be04f826e8aff01648e240bd813602f205cc09b017115ee32b857a847301bc11c441b8142106a20fc0a1083d09060378240847b01bc11e423b80de08ea11fc06f047d09de04f827684e3027c1384275813e09d2282c6850a09141e34285068a131a1428445038d0a140a1f0c07107c105a60368168811301ac044408f80d6023a05bc09b016d02d604d80b48177026c05d45798cae15e22bec6570afd153e32b857c89531964254408b80d6022a29fc6550d05069e04e81a6835702740d5450b8d0a142a043c3ff010d149e03c92a28a47013c2a7451f80a2462227bc0791a5111f603c8d24884301e4690441d80f23472204c0791a1d101603c8d0a87b301e468343a780f2340a1d1c07919ed0e0e03c8cf286e701e4677437180f233e21a4c0791a590c4616b931085bf17e435242d980da07240be816882e73be40d78ee6822707240368173022509fe078924084cf3f440d79004841306f4033830d0e9906a62a581e2829f147c94541118a5e121c28440cb8f6a1daa043c08d0c5a02341b4808d0c8218d406592290662044407e814f013e47ec00d8163010d)) (q (ReplayFast.packedGroup 6 0x255284ecedf035e3c3a0a5c0dd019e05ac0a550878e9e4cd2497c011000624ba840c6b71c95410e2f98578a07f0e9435f86da8297078440b41498296052492b49018db2496c1e748fb8262126a427c37d109d223e3a882fe904b4e1c171481780da17240358f268b933ff40b6903e8a73205c0b584d3106e1324038806f00da223c29c816d2086411441290388a73205c26984c902d620dc83f888f0cea01c403790031fee382c80483e911f6240429c87b90f8223842c585c9266e1c9c361849b06f21b8c439488f82d641fc41b806b111e3bb23bdc77b046541fe0108015028120de06e80cf03cd20961f4824d10ad207e40f912b22421614896481f903e45ac2c3916c903f162c2c99172902f135c40b8821103e20cc412835b175e47da410c0df01ba01bc036836d0655205e4198015004619fc40b882504462084763883720d7198c5d786b2a06f45dc99f86ae902f19fc40b882505b601c4037860d0b5e20dc33188210d6640d61ba8f6b8e4e2052778c2431ed5205e40b80dd019e079c778482186b220827eed1eb06013f462c58eee9e77092c79d4fcd825a4cd27e3cf2304963c92778c06f00d63bc47568f329de301bc0358ed71e46091c7904ed7849a09548554e8b911e3a2a705c06f00d6382a769d0191de209348064ed1915a4cd2767c249048a43b2765c01107ad3b1e038806f1d8715642d64de18d3a378275fc2b30ed51af635e822e9d7747c41bb4eb9858208ba75ac04b01e60222758c45f07c13ab6862824921691b0610082388c0b103c30286c10f253aa627a81a28edb06ec3b64ea789120e543244ea3857208ca407c1c102ad10562888415101d3a86079808a9d3b1f6c4aa4e9b88b60e5420d4e998d521bb42ed4e919d223a56096813513d53a464c8812f16e13a2e41681351035223e097812d111d3a2632f86769cf711fc73cc6730c9139d602692109ce715542b74e7182c619cc26a8e6a9cdb187c3108e029cd7121c2818d430985124e31184930ae939a62ac85789a6f15ec2bc805d1a6d1b362f780ad08631aa436684309ccb0ea41da80329cc717b410882dd051d39861ad83769cbf194c7144e5b9e9a44341f3910e9caf440488885d7222d394e11591149ca315641ed85ac9c9f19345fb4e4b8cd614fa723c0d91c8700a411c4e418fde47ac99a4e3f860238ee38f87f923c538e604d809f05520a8c2fd887e8ea31b243a84e3785de04b41804e3385de0c02718d19f0316375a717c64d06c245f269fcd3f0d1138a68d9858c9c4b1fbc8f5858c9c3b15542b84dd7813e375c70e81af1ff1387604d809f1f8d385e2fd82229c1f11e424b4871814202742878870905f383c40e8135105d383e097812d1121382e7fb8eed049a4022701c4971be70c04456c71f0f4921c624085089027005c014821c82ef00dc03e4113915a21c4089802701ae05a406c83671be605dc26b82f7014202747058723069a067c49b8487100e380c28589411026146c3694e0b813a20547018937033e4252701c0a1013a121c285851b23ed37ce01380d702d2135c45b417782fa05dc6f94dff813a41fa6f0c8a50555375e04f809d210121c643888ad82260d841ac88ac9993156432448b1855621fe00b80290445177666485dc90e3375c08988b1115a19343bf86a30d3e026c04f8dff10e20aa415582db04160dd43b891eb0b1a21fa458c0d701b20d9c089802702d203340508de11162201c0f28df302ee431a6f9c09b013a23ae47590869bc3198417b81471c05375e089802701ae05a40c28de102fe375a6f0cdf311611b5633086d491d73ffc0d78fcc9163044c45881471bc223aa454c71f1151375e0cf8dd68dab0c548f186d50ff1380e0cf834d23b21d8a6ffc5e9116937ee17891e49bef147427d4df3814202746f4c4870a11379601b807f0f3e1d026f0c66105ee0d5c8f9411382f2044a6eec1351105339e67386a6917734b424a48a98ff219da0bcc02701ae06140b44113804e035c0b48179117622a406b80d906ce026c04e811306b642547ee81af203505e66eb809b1f9606bc0bc8ffc9baf02748424dd5859a07fc11d4dcf87d6094c2b58a6a9b9b0b1c6de4a73950229cc1ce8a668517194c8f586ab05160c126e5c205040e19226e3c75f1b831ee429a4dbd83ee08ea209c44307020f5c9e784128bb3019c0f685d89b73111c1c0859307ad36d62c983d49b63106c9cf8dad8a2233726d5c2bf038a4ada6d3c0ef1dbd368e0e881a69b3f198c3584d9d8202072c0744d9b820207340744d99809e0222406c80d0fd936562aa85749b1f363c1a04d918c9a479c8ba4d8f8396133c0f348d791ae0f526c3c307032a0ce26c1c059028135ee37f86ba9af3027c16780e89aef04240868f969ae31dc41bb4d6b80ca492a6b3c05d0065095e0f7828104ad358e07d81930111357e2af86710c91356e225858507a1350e22b8d429aab14cc3dc87bb266e4cf424d849707ca187c33b4d51898a13341e04d49a3aa1dca5d7c53512a31bfc409493d8a261a9248fc66d028b1adc29f4115822a069a09fc145003204fa44dcd49123e226c4a88baf099e24f25d7c09501262ebc6a6c70d0f8214ea6a4c89b099225426a2c7170f71350e1c783e09a7f1c340da43c98be61a921dfc3bf003a0f2269cc6b70d4934de1c483c09a630bbc38f82fe9a5b) (q (ReplayFast.packedGroup 6 0x9be05781951dee16bc13780ed01e23f22137c19502d609bc13f40e181c2033c012801508ea13741e0427f87d24312137c3e904fe092415986e10e920b8c7e98279021209fc36c86f910120fa4011827d21ae09bc85e40c583da091404980ed27161b6437c926b0bb24ba41e680c5045d205e42e8135109102be05785af02d6049c44a8816815f3bdc03580af205a3dba057c5af00d601b48168f0502123bdc80e8ee1007e20cc21184331ee60e0405786fb205e06ec4318f16815f024c037806b1e9a037c03080230dce180c77a81ed1eb63cf41388279052202bc0778f64a05f40b403585af00da40a4782502d9dee0fa40f490d0a0530424974502783864ba277bcef703d3152c0f4501d819e005421e80b68f630a643d8501987d63a9277bcef70b5e407481880712032438280ec07101ba00840d39088a0330fac21e90daa02f01c400a8023114a38823d8c0150f6115262a486a49def01ac0388f71122e3cb277ac09703e2180a48bc195112b037406781de90c7037401081a6906f190c25445af80e201ac2d7889510c6245c77b806b202e3bd441b8f2aa02f01ac010801507ca4e3477e4fef89da3bce28b847f0951245e44a85af00e201ac7b78f7090c722540358863122e3bca431c89500e201ac4318ef7a3723bda7acc07100de19bc2d6491d85662472431c5af112a218a48ec2b91eb1218e431806b07ca245c77a486380d6218c77e4837831e20da44ac91d07d622542d78071233a01c48dc902c9df319bc2614eeb850a02ba48ec0710b5e22548a791b9204d22562d78071233a16bc1f383e9112a063c81448958b5e0f9c1f49173205116be2d7883387c6009400a80e1019e354423a45af923a008400a883308d616bc44a8eeb07d23bac211844900de01b403090131fde10cc21e81c3205e3ebc04c8ef91b7240cc3069019238e05ac41b90089df303b404c806f2026037c03080230f024acc37392b70e820ae413c8271202d3bae035842308920374037806100423bbc2198ef907023bf42c5874d0f024f3420684ef09ea482c77549398c6e130a44ac91d12722254038854b200524e648e8895203a20dc49c501d80e20654801491d80e2464448e901c929f1c7c182491d87c646442d7891d00d6009400a83c108663dcc2118f75070201ac0378f4d0892037403080210b161d343c093cd081a13bc27a920b1e2d24762d7844907c6009400a9191078210f4219806f00da01841f491a522ae41a488a8fe10132070c076894f2276471c0b5891c929f01bc88a806d20d2009400a83c10866455c030860d22b241fc1608db902d6253a8c8c06b00e212948d38ef2a03b464480e51d18cee480418051c781e2092415987331ad61b64000807ca35707c43b5519785724afa8c2c80d12a940c60678015016d40ae1b38f7aa043090c75f5011804a005432c8657078938ee9d0847d810e11f2431c18f1c7516be2d7891710c538ee262907e927f38ec99a491d894a41fa44ac4a51129245e2629190912b063c83f4833894a063c09e45af90c616bc1f18539127e404448e893b0b72197c33b87ef23d64cdc81083e71066225427688372341225626589170932189c1808894a04316bc48e893b0a7224fc2dc886300d646e47ba491da02216bc43190210a7201ac48e91b91edf3dd41f28f6e923b24fc1f1806b230a24747ba502187c601c40128015232e4674252918b078920ce0c78832a023218c8c890110b5e132c419501190c601c403591c69aab188418049438fde47ac719493980e2400a431c5af10c601c4815902d0a7a14e449f891d8b7224e2431c91d07d24084818853d235520ce419807b10c5247648e84cf0a712476035806f1dde3bec2d7891d09a224fc77e858b127316fc49d918b1271247629e89428b5f01ac29885af0a72355477d894300d601bc7778efb00e23bdc298853907c6009400a84cb09663bf41f2858b1dea0f14763891c929f1e1495991b7256e001c974494387c603840678475084601ac27685171a4211fc25484331df201ac0378eef00e23bdc77e90110b16250c4a74d558a6216bc038806b1aaa471e8dc8f709aab45cc2d7806b031e35547ba51c58aaa17942b84d5587c601ac2d7806f1e9a14e4012801507ca162c7b784a5078a462c48ec94f1aaa24728dfc5590af5250e2dc85bf12853bc67788f54a37b063c1a151b9831e45ca8cbd19707c614e48c2818f23720f9c8de51b980e246fa8cbc3e307d60fa48e345af8b5e465c1f191b9238a0fac8e3c53900e246140c7883721b54716038818f237f20dc87051b98b5e465c1f383e92372063c8dec83721b946e62d7919707c614e48c245afa32e16bc1f491aba35240228bed1eb060940461c0844301c203742c0852f09de45f41eb45af87c614e4038806f004a0054808902d07d6093481385af10ce462c1e284cb106e400a2d7c5b910d916ae2d786370b5546a60ca8836a32f01c48cb91a7a03a46961f49020a3431294864519787c614e4038919709da12948ced19d07d60f9c8a9519da29e0fa48a8519789964646010801502854636897827d2271422684481af1f9d0f2632b83c89a4311fc28b8d20a31719bc76351898cba1aba8c2c18f094a13b28c1c19503cd45f69e7840ca2e7008400a813aa2d70e04206512d83764932895c7ef224347ac17f4e419c82) (ReplayFast.packedGroup 6 0x17cc73453438aba08642bd533f8996272a999c12d26514cc61078a90a65b04b44e353138bca4c4a995c2ef245d4ca62658a00a64f143c240932580ba0164254427f8be609fa698c6531a614b361ad91868da31b4433b45db8bce176a3ebc5e52599176e2ed87d726314c8e2f686aa941708541098a0aa36b46d473953218262125a98fc05d07894c762f486baa633180433186aea62f11e445d5315826248d2989c5e915b14c3e31d86450b4d4c3622793c89be737cc24d530b826a4bfe3288ed68d8f1b1c3f652fd84160e6480e4aaf8bca17a455752cd8d561fbc96644f389e61a2267bc57d0af60eec67b52fb8bd24bde32e8e4ea5eb49e43a952f18b7a4022664c673199122ee32888baa25744ac8ba52ef8f4a1c2c0b852eb8ca22022973c4d316bd4b9617782fe929f253c34452df8d521bb42ed52db842a0c1213fc031003a09fa2edc5570c02176a554c5e90bce2aa2378c10505d510be378842e9a6334c4344427f872a0e2413f52d980aa02da95cc2ef25714b5e1ad877ea5a3179c3bf52cd8b663a2276bc6890d761c7c3798ed6a597007405b52c9854a0aa402a8ae4969b18045a6522d86b648b2963c5e710114b062f385e5193d49ee32e927aa57f152424d52bb826a39b494352b984160bfa95ac65d241d4ac60cd8cdca55f113c920841aa557113c20d52a981460ab2756cead09314a9e09a86531a594a9609a9234a547194c5fb4d2d9a5a126a91ace6d2469339e09a8ce6a5430e3c22b841aa53f1794355529d8a3a14da94cc5550bca46d42b8512b85de44aa74cc5550bca3a6294ac559252319bc324528f8b8a16e454b4ba385de2e8a943d20d23c5473629a91cd0ced4a0e265813aa50304b47fe527f8c9a193c5c7527ba34e478a93cc6ff0a7549de1ab87daa4eb018448548e180c22382938c35b0fb549be0308908a4bf07441b6525d81fe022a92ac1270601483e90791e2a49b0d0c70c524b8cca0d6c35850318aae197c3f490309bf7194c6fd51dd86b225548ee87d0a48b4e7c920c395071215e291fc20703f215ea91ed1e90d6148ee1d88e68a46f073c08d920aa46b478c919c7ef23d64cdc76b522fa2562552916c74f1c65355635586a70fde47546aa86769d4f116c753939ea4571564911522989ae04fa911c6690b4d48868ea8304a41b45f43f752098916192285ed2090c4e42f2904c135093147ee24581651a3147ce3218165024947c60b291e7891604928ecc05d0445474e66a851d1995471e1bc93550ced043e161810e9a73195469c51b9803a088a8d3d1cd0a75203640691e28bc3155c30085e0a34b0d64610519d81be00ca4a1c94322e91f6e3ed9174a3230eec811c21b0a9d407e80d90230d5a407a8c1c76322f3475418051739b1636043568d8ca29f19343288b76a1af071c07450bd826a0c0283fc65d17553cbe31b8f2e9113018444450338cba4602818c7ef0ced40be09a8304a05b04d480e5021a3c206c280ec49b115a0c127e9c64f1ee717944044d459a8a06c2797c5591cd53bae3008c189a1f193c2f28d0e9daf125c756c6270601343e2aa8d0e9a7f194409a8d3e9d53479c4aa4e7b838e0792302c4470c09378634c8de09ca73b5c7564dd98b76394a6d5c0671b55231e0e188c684130afc10447b384961eca6e9c0411dd537460df8ea89b8b196473d4db5889636d26cec2c91b391cc615d87308eb7111c3ad475588861d523a6c0690e9920ce0e988329b2b17946ca4da781e2369a6e1c35b23ed2b9607c80b69433073450c474181da1d0231ac0950d0a02646e991c31ba2025c6e292491b862b946ec863d0c6a3cba750c685035600bc91c80e5273e0744046404b80963a827b7c5930d7931e604a809718f13cbe2c985b111353c9609383049e2f07dc11c4f0f858e08fa782c02d0032088a780c1f704793bde32285ac925f03e405d46bd925e1af277ac4611dbf07642974ea383e23a8a75cc059028535ee8ab91590bae44c267dc6710ab2169a636cb5b026a31b249dc3a1073e2992422d24302a903ce0798844922f1204282489583a60452431c649071a21762b080328daf197436b86ae8b0707fc2c148499b9609da419c4590a0214ba3d8c5f705d51c8600e813a8bb319bc2d3456f858e08ea067c5eb0add02be2c98eb880c301b40358061015e3bdc06e80cf0bb21c848c18f008e430fa40368917208917660308ef70bb20fa42a5806d208917662a5806d00d6018478042178dd21c8410b45cd8a2e12a22d7c4790929152699b826f8f7214ea030c061015e0d0c03084c91d1616ba070c6af22f2478a062c1ed2041018677b85af015e031413785490bb20f8c0ca816b00e201bc03580e108460184306846b0b561ec467d8f2f1e663cd422183810b160b0449d86050b9a20266bd853a8f6301bc0358f2280c301bc0358f23014601ac7928f2f1b4e0acc2218061037607047878f290042368a030c0610146024c084806b00424a3c1868f291b4642722ecc19500d6407476f454987c609bc21980e08a8718c431584c2879b150c2a4427f843a153a137cef7015e03140ca826f00d63cca137c06b07ca3caa062c0af032a3bdc1f383e9018a407486e40c59dee0fa4057819500de42d477b83e907ce16bc01c80af032a042413790dd07d201e40ca816b07c64044070843b1fa6031485387b10c21)))) (q (q (ReplayFast.packedGroup 6 0x5282a53c7612941529609a8e32a9470bbca4354a185e20d32a4fc19b24e55276037806d2937191431b83308c530bc4314549985ee0d5c18954978dba01faa4ac5f3076639a2a49c5a3280d46462fe91909ce717947394d0b8bf2342a6e9c0ef1ba546c628691b0a68717ec9a1527f8ca649fa8c0d1c301190526032814880071ca436f807d000608ba896c09522590a2e235841a85134604144828b26e5460635586a70ee247548c08378a647193c9914d2d8ca234b2a48c1352669523e02d83c0a91b040c988548ba40a475c99a548985e2521e0968e3ea90b11e409791e1892e478490254838596366a9ded3bd283152060289210a8ff026c050843ea8fb02740508508a8f705941985479a8165042a3bc34709ea232aa3ac2f106b21d3aa39c3df0c0e176231cc6390c760492a38c3b70af10cce199870ea8df156c1d78578a8db15f42bd855b078151ae1ac8b2ea8d330c43008c32a33b03648ce54678c8a18dc19745a18b421922a32c4790931518e1ac9186a8c30d644cc545f889e11d2a2ec6710b59516e1ab874ea8b34924a2b85a8a47f48fc13b54578c1209daa2ac7e504ed514e2ae8aeea76319cc9d8545196de16bc5bc544f85560ab41738276a47b0d6491e858ca89b098414651b18a4a33722e4c5c91e4d0dce20491b106e5512e178943ea81b083ca065449875e120c25454478bde17a45fe54458c421aca3e8c20f1499097612e87d0a41319bc904544386b25032a15c0a12855510634b8612a86f1a14a1b543f86b20d32a1ec0cd01b20baaa1dc41b0ab634da302c3810bae164c3025439865a4e441a15437a81639e62438e788a0f0444283427f84fe106aa1ac5f32692486c8df53b381a24ecaa19d3f32863500c309542fa8064fca8ffc05d0af11f9ea0187e6a36346c48ff827d08094ed632281fb276950b60e7811b02d11f9606987e4957700b455d542b871200caa14ca7f045632c2a13c2cf04ed50969d0808c8e9f1d3c17f514f8ca6453aa11c32d030a0cd2a10c163240e344ca0fc2d30475507616b860aa83711741f0541986b20ddaa06d3891a921632767c0611d9e215a9f9d40d0c253d96338940b0c912d3e9f98b4e948b0d645cb426b948a09aa767cf651e7a3b3c8735417841e1632a0acc4b06b2302aa09cb3f04c22e4aa08c6732411502e17c940a8173015c05c431d863a1922a07c4bb095e1922a01c0d301aa182a818c64d20613d96a018f64a81b115423a540b85f600caa04c45308e944f689e8f810492446a522c35b06c22912a03c2d504751d763ae808ca2f719748bd40e18cba03828d9c58d0bce46caa02c34301492d3e5f1836117652d365a68b4e9dd73bac60d5403849e090c7a654019eea44ec1249114a7ff19cc24582fb0c914ff62dc8a248ef33bd429781d70ef1481e3399206a7f7058c1954d1d9a3a13b2469c65311a54fe61ac834a9ecb440c7678f64a7ef0bf41c653f597b20d845d453f386b60d645d253f182ce34629f7cc530a3a315a08cc117023219229f4d3e9220609347b2439789120e5a9f6c8f727d7214c2dd88eea49738944aa51e9a3d2492a8e5c22b239514a6294816709854fa612582551e994f9e1cf91b4a75f11e49d753e58cde16a29f1c21522414f861a18330a7bf0b241b753dd8ce216a29edc3390a7d4ebe9d787fea7b33dac3585371a6e215c242ec66f0c92157c42e53d5875612a26cac62709f515d62f68574911f193c9ea480d8cba203239cc88f1b2915d632782150d4e1ce48ea830505fe049c312857509511cd639a8770a7af17b42f28b18a7ab08545fb4aff8bda179457f479580b21e529e9c6b70cd24f4619b853ea79f187c27d53c982623b5a9e2c131129d15d61cc8574a3d347a497253c38bea34e270ec2131c394f06108895a9c3b4b943a88e1ca77f223c70e53bd9a920c029ddc305277347ac38253ab803600b40a042a780e20a9a39bd3ab272510b639b842ca533193c94c53b785aa1b029dac57900ba08728bdd17b23c54ece0728474a763122432453af8f4e13ea9d6c39b23df47bc2d753ab8f561e842d753a99cca15e290dc05d24360f029d1c4870c914e7622c841aa72b15649ca539b8262383a9ccc5d9272f0b5411c539587b617629c1c5f3237d2bbe2f9857a95632ac42f785e715fd2ac664885e915dd2aa6554938315614e4e23c84faa723058c3bc517f88f245fa664c01b00620f0264cc65719912fde344871f05fe18845fb4b0d88f237da579cb0d0bce17a45794b0d993217bc586538da71a16e42dd8a66a71b31bc2e28a82a7170bbc3308312a7130b741ba53878c9a3aa29c1c5ef16d1479632991e4a7030edc9bfc38908354df68f48300a4ab197471f447788ee189c92a537b8be634e281ad0350d614de610782fea47717e491d5255a4aa12a29bbc13503614dd610792e4a547198495153738ee20de28c0c285060944864aa91810fde189489053718c42223a906d20d12a94dbe1aa86d0a6db49ec5c34cff8ca633fa9b5c5f30af94da68639367a1a61ab48674a15842a084c50a5365825a48b29b1c6b70c1216ac9b0c2c70c254d7e33885610c914d7610a821314394d6e03d8170a2f319348bc52018b7e295a581c5e9160519e632686789d130c149008e88a6af473c8f153558712016c1e15179a5461a9c3109178a6a7478c105920ca693) (q (ReplayFast.packedGroup 6 0x175c7c1411181b200a412080a11efa3c2c7a9911f061a22ca053c0a70157036406b836c815312941e240a7884201a4050809b012200ac00b809f013a3c4468a8f1b02f204440558a1301523bfc76d8f031e1a3c2c27a84490702029c2068423084e3c241fb83c2814f0aec1a387930f22067439d87110dee3744053800d0e6102a668a8f1b02f204442c0809b004e027c04e80a91dd23c7c7b18347057605cc3c092c304ae3d140d78f31235e3bea0b9c0a11f220e0422183d681531604050802b002e027c04e844901523c747b08347057605cc1eb83d506fa0f8c7c384c9078905ce04e80a11e3a043404f8f6101363b9c3c08785258646dc12b90271e8605cc0b587448153160404d809d0e9a1e04931826301523b741a3810d1ba1098e3a68785236e027c04e8f13021a1db41b0830a815316043a692b3089207040348091013a0aec05492b701de3c5472381498c1a16aa088c5810142026c048809f013a3b8c7be8f191eba02ac78380a91efd02ae29e80a101b600aca1280d7019a0274088852f0a22134c23a40a9837604341c0844309ea231c3a684130f021e1493193cd236e374420692e904c6099405480ab02913c6e33481449a2b19a40a280d7019a005c01483370446345477288d110a2220c2e18213117a13940f38f209dcb005c0148223013e02741ac88ed110e21541098ee49a2b005c0148223013e026c7718f5d1a2a3cfc1408f1b1e7e035c1288f67278e3ca278dc86510aa52f42b482db230d3c464518949002e027c014809d11be21bc11182131e7e3b9678883471e710c2e04f809d1e263d8c3a6830b1ba11086a828ee512ae02847c48949084211ac23789131f1624341ce8f849dcb19a40a2809b01ae005c04f80291e360cdc1118f411dca0a8c9e38f2c9dcb026c772809f1ebe0a04a1e884704a23da278dc58101b200a411c8f51002e540c04f8f5f048e3c6c96291969e37027c7af81f1013a3c6c04d8ee501b2035c140873120555416a83950d2a0a16dc2da84d310b1541606c801700525414432550d929216dc4374f8b8056005c48983c7080e21c449b44219292108406d80d7014200ac00b809d1f160444297851110e2244c1e3892707423e127c5c09d1e3602847c589372a17121c28555099f1e161c7a8550790d2036400b80292a0b08ec7a882472a07088c7a05501813e3d7c0508f891f1e175c4ab922b129933de2fc8cf6a9ff1704109920ca9fb17e42bc54fb8bee34e241bc517076e20dc68554f98bce1aaa70ec5e51c395336017848d15165334281461d8b821872811c5fb077a408a07bc2ab01ee02da9ecc35927b25062094c2f502520c027acc359294e50623cfc79f0e812dfe0e5862f0c563d64a7d80e907be53e45bf54fb8c5e18ac16982d70b512dfe315863116fd53e63ea85a6a9ef4e142d441538212054a998c33b1d192c2e5158b8304222ab23e7c05d0f9e0f1250aca1526622c2aa7ac62505fd148e32b804f044607e410f869d0d32012c29182a8a9e7084455554f193e204d44cb54ef887a2942a72c6570caa5392a73c1c1205146d632a865929ce31ca6fcc5e5236918166fc8e091bc6377c3028dfca9db195c32c878ca9d7195419e8e82a9d304d451254e7826a2d82a72c135171d3ac626184c71d614486109924a9e1f44847878612a9074454834830d2295225644a8502a8f3372c13847bd80361ef230ec2130c3944262fd857aa1eb51e401950e988c2520a778d0e91de23d1a874d0e90492091487a50e9a1d2093c88442f385e60c02340c6810685538e12882431ea953860fb8a34a7c719742f693e2a9bf50941c4808c86970d8417b834aa9bb1944329898aa9b353647e554db8bf215f2a4cc43700a602f2a46c09f05a252328a2d1450b16442a118c2bf04613dbe2258f6ea07f00f41bf8427207e4f3e0768080a2e30b4413b46678cce08aca4c5103a20643e489d82432229440e8b88251048e440a8b8d0ed0496439a8b3c51d22ee1e9c9e786ae9ed73dac73051298ca21aaa893d11f224e459c2c99170a23f536c88f85852251536e2c5858722d136ee6dd81af1a7937766ee88c4a9b306bc8424a1d953628cc10a8a1ca9af083c1088b8e842f085c593820f1579085e1098211154501060208285042e374a721ce4301d1000e1248002847f08fc11d832504013e2e7c584f51f115356277920aa9a70e0422183d0a9a300dc03f537f889e4dfaa65c0192995533e17b834ca99b074c0d354cb805e0f0a9fbc031005e4fda400c0ff100153262fd8578a86b07fc1668238a38301348e05371967a0f443b5c00b00221daa18bc06500ce0c5a890c2d5047d2bde0938e408c3b448430e937095eb03c44128080941f2bd4507422580ba089257ad43515f216ec2e085c515ee2bd456f930987b619bc2ac934926124e0aa1aca0f0992134ca1a5309876a4c242d6543595be16f42e18af7286a2bd2a63c12f093553162af83dd0b594bbe32185050a120e549ce5061a5de126a7e0d06105023f02a61c05d285553062c9858722a552fe66c85eb194549f60e3809d020649f2a5ec09f01360a8c42354bb838640a21e7c44307020f3aa5cc1c902fa0782a5bc1c302ad529ea538770922f143c48b54b581e20202a59c2f124a9475e8eb81b0a9631bbc0d854af8ec252b63b89418a95719ac47b54a986ae) (ReplayFast.packedGroup 6 0x99c14188130bea1b2c23488350b7e20a2141c12d003e005c013813b085e099c6eb80cd01361ec48bc8f99050610a441185f10dd61d049348eec9047005c01485650ad2088c7fa47b1825a1ec400f4813906220ac203883a84cf028404d809d04ce422a3c9c7931bae036c06c85d70ba6402c35391d5060a082c9c1860a8f93007c217882f0f9248d449247c9802e009c0a0882f0f631e4c6eb85d322f11e4e050809b013a099c7f94791a6924bf49c146cb8a2e0edca3f45079196230420388da89e71934279442f81ae03340ef430b8bce22ea09ec8ed0b822152088cf6b1b85007e00f813d02220c2c49b426390e2009c00b8140822304f4131811101ae03340f0801f085e20fc0138017013a228c09d812d1fe110be41f80d7019a07842178027002e13d4451813b025a12c4803442f8142026c0138017013a422c09d826684c7132c09e801f02220c2c131440d8d0a036c06b80a1013a141a185c4b101420274a85426392ae250406d80d7126e14bc493851d0ca2028404e826311be067c84f85d3275d098e04d8027002e027c04e90931fb606bc0a19014827b135c2648111002e009c09e882f04c6033406b81e5003e0364050809d095a12c4285836d014202747ff90071fe251dc80242eb849a0954806426381ae03340f28dd68223133c088425f813a46c2088c11110fa11ac4898957013a46c449b84070bce228c32980ad085e4c72088c46b1226255c47c85e711be0d6408842578c9e3a620c5c2390b51051601b85cb279e1b0c37141119146194c04d809f230e38a416d820b054502ae0b6901a814f0bc49de401f814e036406b80cd0136009c00b809f0052044400f866d015609340a2818b1c721ec435b82ab0a7e088c19b93c70276095c12f882f1fed097e055824d003e19b406680d9028a062c71c86b70a7e0cdc06b93c7002e009c09d87b10052027c04d82ab0446095c6ff8ec30f92027443884df081a067c1f488fe84af036401487910475062e055801f019a0364175825304aa018c050809b0122005c04f8029013a08740c590ed21e6423c8788fd521d608ec191831f08860e041f480ed0b02412487783d103760aec36541458156094c12a801f0cda03640668017013e00a404e86970a7e0cdc0a2825705d608740c5908f21d60c7c1a390ee84af19b434b853f066e095406b80cd0136009c00b809d0276077c12b82991ff63f240d7908284af035c06681df002e009c09d8253013602747e1907d035e3fd20a2c25304aa035c0668027002e051444188230276077c0968ffb05323fd20a2c25304aa018c06c80cd0142026c0488017013e00a404e82eb043a062c84790f11faa43ac8798323063e110c1c080ed006e412487788db0376043443a82bb04be495a055c0ab003e19b40a28851004e005c19b884b0276206406b80cd013e027409681df1fe23fe41a38ffe803f036406b9081003e2154426833904ae0dbc1ad809b013a06544754257831e0ce200fc24d2102007c06b80db019a0364721809b0672063c0ca825683170364066801700520bac10e8173849a095412990e48223237c43780a704a6095447c83790ee247ac2c688a2814f03640148111014e05cc11d826312a621bc46f85bd121a0c2c0c591030416255c451865308d246cc489430b8222029c0b9826312a621bc01480d904760c2ca71879284c7035c013801704c6247c19b92dd102520e62c58f8e82e7029c08880d7004e005c0b9866d04c61adc29f8337278e204e09d8813113a20e40968eec9027005c013813b0052036411d88128f93235442885bd09a622f20b9c8df02e622cc1a1417390de0b6c05388f901b2228c0b98953005208ec04e8949221e425c12383470f9216324a4c0db01b216142c5860b222d22ce05380d912a600a411d818b031e22ca45ac20b1c5122ce0538953032a204e04d809d213a3f44206418b819a026c00b809d233e062c206858b04af37fc7fb81af1f8905ce05389530052036411d80cd002e027c0b98e312202162c89740a7814e04442ac945d04ae1e463068cfa84af095c33880d7019a026c013809f0be64d249c1820b10260aa434b86910f2614fc9c783370636077c64c849d0f211e4e46f88a328ea23e23c8c82f1dd9095e90c93488223029c08880db01b2035c00f80cd1c863b0c2d5866904ad05ce7af858b1e910446053879101b60364088860b02e654023c8c0cd002e022c93484eb0676036406b83670052090445b88f911be254c1ab9144884346347ef440da112400a185cf690b163d2a0b9c0d901b6182c01482412a12162c0b942578bfe095a132c63b1ded095e45b866511be4f6447c40a7814e095c131c0cd002e022c275926884af255c43789490136027c46f88f906b221fc12b82a310fa0b74108826121d5095e47c82db12ae17943279186814f029c06c80d704ae23541b688f106b2036400b8029047621a41118f4f048e3cfa12bc0a70842162c12b85b701b2035c014836d047621447728f4e84af036406b802911a20db4476835904763d3a0cecf3b1e6d05e606c80db0c1505ce06c80db0c160364014824101423d4c04f81791eae16144a6411181b200a412080d706de044445a894d11b6162c1b08f4e8223044c06c80290482036c04f860b022205cc0bc858b11660d8446a41799e92175c7ab41739eba))) (q (ReplayFast.packedGroup 6 0x169c0ee807d07c6195c34e86550cb20ba42fb9011077e4864231843d08d6043c1a181610316027c9e5815f07c618ac31986550cb218c419a87e11a39062e32b869d0cb20aac372931e82c337546e682aa821f3a1474683e91a2101f632a833b10b23a1474183e92432344201fc1dd07c618bc315865505ce183401f833b1d0653b48ca801b031500fe42f801f03ba0f8c17384110dce0b9c42f801f082218340b081dd07c618bc315869d05d217dc13c803f1a362184a76919502c6017408785a8807f0b9c42f801f0822217c0dc830702c207741f182e905ce09e40b3864b007e01f40aa48658686344a42fc1dd07c61a7417385f71d5e53b442a801b00ba09dc15541dd8caa07741f5885f06860654702485f83ba148e1f58e8c83bb0f8c317862b0c661a7417485f703ba34ac42c860d0a46012c04781610b4e0aac6ea825f03060cc20eec65507ca077419d8e8502c234420eec3e507c618bc31586330d3a17dc0ee8d1f100218343e485230096060c2d383311baa0aaa0eec307003e0b9c0b0860d0822217c430815f03b9218632a83431a21217e69786570caa0a4c14d8d091a0215ac42d8d230bae2a642e28cd890b710dc95048598caa4cc2373c1b910aa012c17482e704f2346c75784b90c9600fc03e815520520c1c6c294eb031237d2372c031003a378201fc0d70cae18bc31586550cb236a43069195077e53b442a85a908d6006c02d84ed047200fc6b6464b8caa19640b583431bda152c276407d82c20f8c03e864b10aa18342588eb31d561ab46fa81cb1d2501f68db86df0cae195432c80ed006e01f42e185c504a62e3c65c94e52039192e32b862f0c561a7432a865905d217dc13c8d57232a0efca76860d0b5211ac02e84ed021f043c15541dd82d606e40b0864b02aa07746b283eb19d9192e67a83eb1b6507761cc816107c6195c32a86590c960ba413c86fb0dce1b940ee842b07360e7465c8a730b8a3aa20eec74119fa07743e146e58df61b9c07280d700e21a6c17385f704f2108c21f8741071e33f418481c71b61043ea1a83071baa06e40b5809f007e13443e184230dca53b402d8cf11a66043c6b646e59aae346c6d4810f8e821b940aa403f837218ac31984d109621f0c211803f16fe0654197403f824e066418f8d3d007e382467e8e011be2018c076844d021d058617383e305d217dc34e804b0a460aac045801d002e023c317862b0c1a10443f881610b5250d4045808f00320134025862b0c66097c0c9832f1b4636ec6be485580ae53b2428c85121f244541228f7490a3214412682471e79214687382531e992136637813516b9212e9f49400908f51844cd483f9ca63f1c799483b907642841268f209077094c1238f22906b11e467484f890630d641ad8b9c9057198c9ec48238a5e103407448138caa08fa3e4c19710011ec626b8338833b3b4c0ce8efd0492404a175c121034d099e12a909c833b0bac1258eee82e73bc4133817303391e4e11d83348dd70d6c52242839446282c52e42679de2094412982471e95098e33693d084bf03f40cb808e844b03f4028808a80530f140188224803f00a4375825f003e21a442a93830416212c3d88850803f007c01486eb04be171413388db0c9a22f446a8283269223041cc83b30bce1aec379826284cf007c2e286eb0052097c3c987c90bce099c4118813111a11a44454823920e11a4488481385e24e0c105858d0e964b840cf943e8f9323d44a69383113e082c3d8c19f269d1e4e014801f0dd619343c9894d270622d444f479381b2035c1b6825f003e171432687ff25c21e9c35588110dd600a432e819f0f261ec447888e3292a239a3d8c0a1013a0d641a786b10bae426a3c9d17f09fe099c1ac834f0bae1ac2375c01f0b7621ac12f85b910b211a442d84070bce193496f437588fe4a4209ec359117900a600f83750b82212c00f83750b8200a4423888f0bca17b443d4029827a007c13c83750b82193400b8029044652f416d886b10a21794a31437591da234444c8865002e00a4111825f0136027c1ac940d10f20a8c16d819f294e0dd2141c8bd24762352133c8e511e248ec4714263918a3774a32425f804e005c12f8143003e21c4375887104be049c4498793121e007c32689350bce098c105894e84c717cc438801f270615f449883b30505097e06b80cd04c6099c12f81e48f27007c2178469125a16fc47f426784ce098c06b80cd098a0792133c893003e4a9448a426384ce007c13186eb925a1704430426384ce224c13184cb003e193449a879312290a0e2dc88fe84cf007c14187b1113e375c13385d30bae221c32692130dd51e4e09a87928f631ec400f8871254a007c42f85bb12411ec600f88710c9a4e0c10587b11bae099c3c985d3026a38a446247b1803e21c495d89248dd71974358835911050a0e14182671bae21c400f85d30bae1bac48d85c110bd1bae050809d22522044243850b0a364622365c13523c910be2fc86ca885311e409784968507007c4a285c110d5098e2178283085221c4448881d1106098c6eb826301b2035c04d809d025e3fc41a3836d11d504f609e801e885310a4141842f004e005c09d85f19126223444f840704cd10a6141801f0cea11ac2fa842911321b2c23484ec88530a0c00f85c110950a0e217801f004e005c3e488710276) (q (ReplayFast.packedGroup 6 0x3e6216ccf9905b205f408d8f97037a3e949128d8e83233ebc1238f9b03223e8a0c0c1811f450dae2c9837d08960f5a187d3891a924de215ec47f1d610a4e8d28c5a841308245d6836117bd08261ad8359173d077625b84ad0c91062e269818989aa0d0a0c1c183050209ec7dc41839f6a09f48244161807e4e920afcc4b026a2d420add40b1a250566a6c8ffc807f00fc0ac886119fa065401f8d1102b3012c0a6cded00fb064c400404b8caa065c1a1403f8096195419d803f063e0564183834302d601f414981830076378c6ef8245070a49ac36c815e807f056432a804b06760c1c1a1816b030600ec0c2818f1be235cc6c981c1021205348db86df007e1b9a0acc655009606541a1404b830637b402581e308de0582025cded02fe19640ac807d1bda18146be816b03060ba4173854b007e3a340f28e7b0096072c6e4846902b6006c05b41618cae19642358e8d077e373c741415f807e020a087c389068901f60c1865900fa05ac09f846303b901f601f86550cb20ba403e8343021e04fc0ee407d8306056432c807d024e06240a1805b1bea381432b86550cb2094c2b58a9b150248d4516407d807e018c0ac82e700fa34cc306809301da53446c686d91ae628646c5844d02be35bc0df87330586493c6c0415f9432368c8b9407d807e1954174810f0676065403e804b1c0901f634e815f0c1a18bc31585f707e2169c0b0807d03a236ea0afc60d007e17dc34e818304160aac04f862f0c56196417482e70822169c0b0815f08ca4f2c40b8253048a39120afc62f0c56169c32c815f109a3b5475e85931c89043e6a78e8d035e012c6f68dc9038e043a0c1c30f03060a4437286570cb217dc104818b00ba11a41e342098cae060c43f830f07da0b9c01f8209057a18346b4844d0896358480b8308857b00fc10480c302b20fb40c1837f061e0a4437282791bca108c1b5860d14320af4766844d1d890af622384271d650826187818305221b9432b887f07da1a6c31882e905ce0af43068d650412357422792ab273e11a429081c7039a1412290c62f0c5610449c285a702bd08263068d69052218bc6b28d470cae21fc31582e70bae14842088d590b4e16146e6894b02be119410445219ad2072c0e68d530d5a358215ec15907da060c1bf827901da0af46f2437f8caa19640b583431b0607740b6864b1b410af6187818305221b9432b887f00c60b9c21185211a8e355c3068097007a35946b492ab057a35741bf874102d601fc36c925b0e66356c0dc84111ab11d0632a83431a9d1486211830f03060a4437283ed02b21954174827906d61d042138e550c1a3acc290816b06863a0a290c5d7057a00dc049806300fe1b64967872b0e6628641348eab002214843ad4741806e024c03186591cba18347648ecd057a1d040b5807f0db21ccc75c81b91b120794237804a8e8319541a18e8686d71a6c318834588364e7420f80e5034e14120c1c30f07da018c34e82e905ce17dc13c82ab1a82027c04980ed006e00fc1b5816b00fe379436c860d030628647168e1f1c4e109c2268e23089e0d146cb81c30e660b0c1608e1b1c1a072c0378d7886d71954926404b8cae19648da8c6d0b82012a187c29b0526384404d83ed0d3618c417482e70c1a00fc71694ef061e01c4228841110b60c246ce81c71c46140c7138e1b06d636fa187c60d1c5a18bc31585a7061e01bc1848e270d5a493c70d43ed85ce0fb40768ddb269634f2374c05b02851816029814287db18bc31582e704f2183401f81831bb637d4704934b052234f43728de3057a0fb423483f12556169c6fe8dcd084e18121f6c03d0caa19641f6842308d61d0427686e902d6525a1f6d2ab1bfa109c2eb8c6682bf195c32a815f191a29b42e08c84861f195c32c8e2b1c5a383470f8587049a2a5c5368a8308d20e8453b4183807e183432b862f0c5619641738183077e0fb42d3830f047647647158e2d1c423834160824d1edd0c3e32b865900360c3a104c6570d3a0ba42fb8cdb2796026c4584183807e17dc13c842308d210f40c582911c56350401b87410dd21b740c141598caa05648de81591bda062432c813e82b736843158633065e39fc11c8e35048a07b4104415982b619540ac834303ba195c7828e1908c719541a1803f1d1a094c231816d1b4237b4325c1c925b9118e32b896d12c615ac1fb8e8282b3195c78286330c62118c0ac8125038e376c23186330c62056409281d10caa056c03981c703320cec18381d302d6041c01d860d007e192c36c86e78106094c702464b83721be40a68db71b4a1ab46d7446385ce0084013862b0c621044201815d0985077632a83431af9061e4ad813512cd056e174801903ba056c00c84d50115057e0af85870b163b020afce490b0a38f20adc2e905ce00fc67e860d1a5e34ac23186571e0a340400c81dd005e008401386550cb20c24693815b078a346c2b58c8914d61ab42dd8d1716fe32120adc15b0042009c315863308ca3674197818702bd118e32a833b1a21077693488608307195403f808102d6094c926415f8c6618c408781c9038e0492087c1df09ce079203ec62b0c661954196834302be0cd2025d4e914cd00fe0ee803f00fa0f8c317862b0c661a742fb860d0b4e043c7578ea507d2346c12f88010096060c0b08330821f18bc01f862b0c1a) (ReplayFast.packedGroup 6 0x3ec00c80d305963e840be884d045d05f612481811db105ee0ae80af1f620b547ce806702363e5c16b8fa505a23e7c1a382cb1f4221640df80e7012a03ec083802f0e4a4bcc93188cb256d02be0ae817b1f420b141638f9f1f3a0b0c39280af0b02465c0c880c91db102be161872502ba05ec7d082c71f3a019c08d8f9705923e941628f9f068e07c40df809501f61754981837d1f52164c05781911f463b6403a8f9902fa26da1bec15d02f63e8408d82c91f4a047425e888c8587046c7cb815d02f63e841648fa5058a3e7c1a382c71f3a07c40df80e701f6041c01792c324c609b40d185d7118105ee08f811d005a34d4699817b1f3a0b0c7d485a502ca08f2161c17b1f3a21641618ed90d6a3e8c08d8f97023a047c07d802d06460df411e46b584aa3eba161c15d01a600640c0417b8d8a216425a8fad089a0b0a062c8590b2603140bd42c3837e019c08d8f97012a03ec95b92b326761ad425c8fa90b263b2c05741bf82363e5c0df82c282bb00340ae8fa502ca0dba161c4b51f59057608d8f97020e00b40ae88b30e220b0c230845b116a3eb2161c8b30e220574435811b1f2e0b0c7ce811f023a009c0168d351a6622f42c087fd1f523ebc43087b3037a03ec083802f068e1b94465c1a308862306277939f1f552186006824b049a3e844308ed8917b182c0ae48b59f5637441a387b29167057408d8f97037a025407d82c31f3a019c435840b004e0084006887588820fcc074486b8042009c00680eb262105760108027001a3ec40ae80eb01d2114c44647b384ee3e7a0aecfb102363e5c0de82c31f3a019c04a80fb0baa4adc959815d09723ea41b58db51f4e0f8ca4088751db1175608e811b089a112c7d684bd1f510b0e3d982c28b4b16742d2864886fb34cc69a859b1f62112c2c080951f5e0fa41be9226858700b411c40fb91660abc0168239116603ec7d882c30ba903ee22a80fa8b43231c7ca40fb91660abc0108027005a003407482771f3e0aec7d2823b01f621aa2cdc59b0b4122ce7ce82b91f3e0abc01682769163116c6d842d9838a0b641908fa4913f0924a5a489d85964c42447c17f25b921160a88fa28c5f0c34422823085231ad475141cb89623ea2064c24d1f5d00363738faf001a03c47d0888f0c1a3ec2006c0c905223e7412681b9001a3ea42c583e926e20afc44e400d85223e74126889f1f5a03240dc862f1f5602640e58fa51b564bcc006889989723e52006c2bf061a08b4006928a8c5f0fc41c782911f3a093407280e31a6a34cc6a191bb0b0218bc7d3803d07d6020436c926b232e3e7c8e18487109118be21992a081930a447ce824d01ca227c7d68449088a3ea47d5838f01920f8c1f58fa708660a2c9d940c98186227c7d684491f52032436c84451f560e3c0408035007a0fc47d384331aa24eca064d26b01920a447ce862f0b02465c1178f9f03d6226244ec1cb1f49226607182768c5f18bc2228fab11270fc46a1485981e21b9e7cc807d1db10b9615b82e48397072c7cc429191260a422eac6e71f490a46148888f1f610a467ca80e3052208e4183877b1db23e640e381cd03963e5c6bb8fad1f4a1754a5b429183ee07fc7cf82911f32071c0e58f971f4a0d1c3068f9f1f363e84151827b1411175637d870325861e242ea81eb03ee07fc7cd8f9f0e6209e413d91db1f41175611d94930b023ea47d7844907d20f52148c0d101c617547ca88990522216411c801b0303060493448598baa216244cc5d51f2a0344071816b11323b64934801b0f6608e244cc5d51f2a038c7d1889d06463c5a2eac0e30baa0c1c3bd8ed90522223c03d8fb11f3222740e381cd03ee36f46bb8fad292616047d494b7089222622eac0d101c608e400d81f70baa05ac934889d1db117563bd82919f5e3b640dc80e31a6a34cc44f825304aa3eb47cd8fa31f423c5c191831f06360c1c1928f951f4a3e640e391db1f2e35dc14885d51f3e1bec1a392631ba2068c3568fab09de3a9c7d8489f839a3e6244ecf9b04a63eba44cc7030f120f52449c1c91f3122463568fa4911f3e640e58fa5039a22363568fac8f33002c7cf83d70b0237521f6c30704710026038801f01d235e416982c91f3e3e747d0809703e2002407883ed1d7d1dee3e48fa284670f8c1f583e1070e3e9a004c01f0b16161c7d487991f61001e0e08065061a001c95b928b25e600341194007800e00243bd488b855e0b1c1648f9d1f4a07c418688878466490c3b64883896e3ec207dc88301f63b62441c5a31f523ebc075803b07d2094c04086e110f61d247d0887d856209ec171487b82023e6243cc3d510eb0fa47d7486b9f4627f47cd400f801e00449749243045d1e1e3c28787236e1ad4974800d045d218603580fd01d1217e04b82bb256d216e1c68d6690b33e8c1918f94909b162c7d7481783964f1a3ecc0191ac51ece1918fa28e83020c12682531f3a3c5c7cd46e7863e3e8a372c09723551b161258fae8c9710cc9bf462f9f3207347d64605803e3eba290c4331f4d0fb605f85870496465c39686c50a42175c1f68faa81f703ec7cc45218fb212de225844d1f52118e2588fac87db06e41f683f382063e621f6c45700e2161c1258d791f3e07c48cb87b324d609ec36c8f9b254210cc7d3887307e63b621bfcf9509823eb21bec2d91f4505ee7d18f9b02f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c3bd8ed9001a039c22080c102ae10447d4415787d21af2060c77b1db20304007400b803e003400541558ef63b6412682531f3a37347cd41078ef63b640018d351a66000401e803b1f4e3e6c33d81f710b60c1c19385a0820334d469984ad047e3e8a07dc00d037d032e0c28169095e12ec18e40c19f320034447400f81f63e5400f88591f42003403980eb08223ea41f480c3017e03040658fad0806114c0378f9d10c2162c007878707a1032e07d8f95003e21647d0800d00e603ac2088fa907d2030c05f810101960f54037858b1f3904061f487850f1246dc3718155204e0c1c000874081f73e6400680fa81d73b6442c8fa105960b1c1628fb11f3a3e7c2c3824d232e1cb43c480eb1f520fa46da40eb9db221647d082cb1f620b247d280eb09822232075cf99001a3e5407580fb82d64b72075c8591f420b1c7ce82c91f4a09341658fb10b0e02fc31740cb801a03ac00f88591f4222747d8841101d23ea422780af07023eaa064d25b079d02be1f48d5a80cf003403786e10e921b64031801f01d24e1416a82d31f423ec47d2885904aa2ca41af82e48017041444e4003805e000c7d480af1f2e002c220844908863eb47d58501273d002e0058fad019204047ce80031f52019c7ca80fb02f6032c0be8fb10b26001c7d282c9059e3e847cf86c5232e1cb43c48db906d63eac20c8fa68197039c0808f9d00163eb40018fa900ce3e5408380bf10b23e8406582cb058a055c7d88f9f0e02164c148417d82023e740338f9501f6041c16b82d11f4a3e7c0e0830d0de905ee0808f9d00163eb40578f9700ce3e5407d81070a023eac04c817b02fa3ec416b8fa5038207ca0bec17b015e3e5c0058fad0a023eac27781011f3a000c7d480671f2a03ec2c9800708263e942eb82cf1f3d05ee073800b1f5a019c7ca8107017e21647d080cb05960b140ab8fb11f3e1bec9e6817c82033e6403e8ed902f616040338f9500ca04041638fa110b203ec1668f9f012e0b4c7d281c1256e4acc00188791f5105f60578f9700063ea427785010eaa3eaa0bdc101058e3e8442c80671f2a0b4c7d281c1059a3e7c04b817c8203002c7d680c98042009c1848f98801700b40648f9d00160b4c1f680c91f3a002c16980671f2a070c07d810702024a2c04b92491f3d0406016817a801703247ce802d0202002c42c8fa1058e05ee0bd85810475002e7d2818100063ea408380671f2a0404a5b87030f124a4c0648f9d038602bc7cb812100ca03ec016928b10be002c7cf83d7059a160468982408303000c7d4810700ce3e5408094b70e061e2494980c91f3a070c03280fb03024a2c42f8798830302bc7cb81231a6a34cc42c8fa1058e08fc2c0817a820303247ce830700ce000c28d80af1f2e048c0168ef9047903267cc81911f6206047d080c905922242064c07d1db206047d0810100063ea40c88fb10b26019c7ca81c3015e3e5c07d8021001a49f47d580c90e9a077c0b58786832306047d080671f2a070c07d8107001a0b2c43581911ad608be0b593c71f31064601680970f6506060c086e6818b164c36280c4830321640338f950386000c7d480fb0492057642680c5967a1dac1eb40af815e03147d88021004e00341658181018a11547d840af80ce3e540ae8f9d03220c347d283071f4202bc20541919f4202bc0108027001a21d47d0885906c902be42c80c51f6205747ce80671f2a06ec0018fa901f6041c01780e705ae0b447d28f9f061a0d1c05788cb06c903160ae8f9d00ce3e540dd809500063ea407d8593089606441b38fa110b203141be8ed9061a08bc7d243678322000c7d4815d1f3a164c0338f95058a222c7cf419180063ea40ae8f9d0b26019c7ca800d0322118c0bd830d06ce3e92231c0671f2a05747ce837d061a3e940c8840b801a0dba1bec00306fa3ea20c8c0031f52112c0ae8f9d0b26019c7ca81bb012a03ec0838307251605ee0018fa900ce3e540838021004e003407580e908a6113c7d688c71f550576016819102ba21642b78fa082bb066c0c8815d005a05ec1b2415d80063ea4033802d08963ec416a815d04810df6225836580ce3e5404a81bb020e03ec94541918336000c0338021004e00341b282d510ea019c001819b06ca0b544358f950376025403280fb081646dc0c8876c86cb18e498785a70c860492117c2c9059e3e847cf885904921b92065c0671f2a0084013800d0fc204147d29385061a3e72001c0031f46361c7cc400388a20064065800324ba3b62001c22f1f4200bc065848b07c2019c7ca8107001a12c47d681c302ae46dc00182c382d64b747cc400390b216040338f9501f634d469980031f3a16942d181211f623e5c226912c81970b0c8db86df07ea3b641178fa107de032c7d342c380ce3e5416181c308c50b0e0338f95020e055a117c0671f2a041c017822f058e0b241628f9d1f4a3e7c1f883e10b02203c9218ea2845f0084013800d030106fe43d9384832300b41f6418190f603a20bec0fb020e00b4945817b860e08f20aec2fb23cd032e4398fae815f1c4c065873b0e1e4bcc0f8830d0e6208b416e836480cf03ec083802f02363e5c04a815d037e02bc7d882cb05ae0b4416a8fa11f4a3e7c7ce8859068e019c0bd8fa909823eb44588fab1ba2111492c417b82ba02bc7d882d51f3a05ec1688f9f03e2) (ReplayFast.packedGroup 6 0x48440141698eee05a2205c5e50bda2b6a201c5570c02165a147c0ad0e7e0a3a1f9c56104ed0fb68b882a2858b152c3be40a980b602a20c1c2c503063eda181c2f106050b4e252813e83030cbc19882d30301033e2a980ce87af0d8456843d384260f4a1eac2f70fd10f4e32986a90d121b2438f94f50ae10f462648a48877333941bfc36b0ff10df640a836b8e4e50621b3c6ab29590d9632993c486c73894672434d9896098c4e043478ca64f22192c7b106750c765719274861b191417d82f91cca410a172c5e527cd0b8e32b9191286d0b661d894da859f16cc32f92d2859b1d843af8d95069903ae22c80ea8583069c0d581d30a050afe15f82c114e90b160518183208e0a1482c42c396a60e845aa42c194e60afc1cd8a6a857f24ec53942bb857604bc09a8992857727b40968b72856f0aec15f90a8854f020436c926b070a0d841ad8bd4852322546f4426d80a62b92120c053016d08ce9dc9334846310b429d41578426055c182422f89a6132469b41f3831a39d20efc04f2421072e1ca841e837f17d435c851483231ae449e417d8ca6461a0bdc83b214e3ccc12290b4819f0e84067415d877217320abc7510ae505564aa816f0e121fda0a8c55f07ba169a0a4c31b046a27f4a6f941110b5041e8a59131068e4262080c4b9066103ee09691e481d70e249cf40c9805e1c82062c12f025a2db2002c06f0009030609a8ed1093502be2fd854e810b09841a5406786aa45ea01ed2b92705003632286370659002e0b5813f0b910026423835b06c226a2003c437017a0074955400583ee216a001c4d3068500061f9800500023ea4038800b00063e74159877b1db2092442c8063001a11440038faf003e03a41688f9f012e002495b86e50dba160443991951f4d002600380011f5201c4228800d1f5e007c07482d70079001e7d780071f5602647d880011f521144002800b00063e74159877b1db2092442c8063001a161c0048fa5007a2ca42c7835b0e860b9201ecfa5038207141bf400780023ea44498581000600047d4800b1f6200f47d280051f3a0acc42c8007113100f60008fa908a200143bd8ed90016000c7ce8249001a00247d7400580023ea4038800d096e3ec40028fad088a3eac1f8928d0c12350a002c1cb000300140638000800b1dec76c800b10b2000c7ce82b3049221340ab8fae80030004036803d088611247d580051f5900f600580031f3a0acc3bd8ed9049221640ae400588a61dec76c800d251a00141f183e70a7a148423a40058016000c7ce82b30ef63b6412488591ede3ec47d782d10b163e7c8cb872d24d61e2436c83d3000a227a000c00b00063e74159877b1db2092442c8f951f4600f42c080671f623ebc00f83e902ae11247d68f990a8200047d291a90fa90006124830d04621ca493591b70db2203c000889e80cf002c0018f9d05662164033403d8016000c7ce82b310b200f47d880678896031201ec00b00063e74159877b1db209240068faf08aa162c1f4889b0ed21d9c7d58fad1f32150401e8f9f232e49ac36c88731f4e0fdc2198474807b5234012890508d24e72007c0630f69000e007800b0ef63b6403386b5055e0b547d882cd1f3e0b4c7d2800307c6039c42c877b1db2003401e80af0db20b0c04240af812e21643bd8ed900c60034967872b0e6607140de8f9906c63eb47cb85410a5e09b441984ef00221d6c7d5403d85aa220a001c77b1db221641f1809700c6000c2eb8fab0c963e9c01e80810db23e8c7cc81511f2a0704399844b1f5211a49504067801e0b347cf82d51f62002c42c877b1db23ebc12a80671f361e0c43e85d70e8e3eac36e864b10e63e9a033c00b001e3ebc3bd8ed904aa0b347cf82af00de216400181f700ce530c7d383eb10e61b84057874905c6098452340af8ef63b6412a864b1f4e0fac537406783ee002c3bd8ed904aa003c1668f9f05aa3ec415780e701b201bc0018fab0bae019c4398fa700ba00cc1c38fa907d229ba007c06f001a4a347d580af001e3ea2057c06f001a1144057400f80de00340078fad08a602be30280e8801f01bc7d7800b0ef63b64006801f01d211547d88585056e1da40078fa280173e840058fae801f0b640e18f9480171dec76c801f001616040aa800f1f3a03ec6e681911f3600ec0578fa90b0a0fa47d8808108b61b640648faa815f0b1c080400f8016007c00685870b163ec47d482cb054d002e3bd8ed9001601bc7ce824d10ce002c038806f0291002e00f877b1db2000c0068d351a66002c057824d04a63e747cd8fa3270a19ec0fb8325064627f4220831b001e216c7d380c11f5208bc42740c19f4a3ec422e888c815f002c7d8801f0ef600340bd80af1f3a16ac06093cb01d23e7c07582c9012e465c7d292f3096212dc6d58fac815f05ec0058fb1003e1dec76c8003001a4e141ef8fa907d2113c2298fab1f5a0e0405787890dc6041c33d8f9b007605f4041800f02d605a2083c77b1db20e0405787890dc60fa400f800d0ce2041c117808282f7007c0bd8f9d01f60b1c6e68f9b032205f40808fa883231dec76c8003001e21147cc4181840208ea0bec77b1db20fa401d844111ad05ee0058fb1003e1dec76c800d058203049e580e91f3e03ac8cb926b0db205ec7d4844b02ad05ee3bd8ed904661dec76c8081007a464c7d340c18582)) (q (ReplayFast.packedGroup 6 0x49cc39f91f6892f125c5ca8bd9165a199409a878709ae48d45f1478797b22cb409a82ef1352521c7198be30ea6133c93c8bdc892f0da43c3849716662c6c1ad87db167e135c09f81e313061cae0978ffe892f125c26b872b026a1e62395c72b17311e669168b99246a2e9224bc369027e078c3be8fff06b620c45cc92790ea60c043138549092d1e1e1b484cf09a20cf43c38b1b17322e943be92348f0f1e1c9388b3e8f0f04fc3be835b20351df609a812d135d1cae9388c0a8d8b12cc20f437d86fa370a259c135181110569be91f68713146c958429389921b143c188210d221a743518389082e12cc339848728fa1e1c149815d0e9a00cca05815b0662049411b925e85271e1c3c186a3098e1b142658293090e0a443a2872b08291d9e2d283308e571cac093874d09621d9c66e90cf022a0744195877d0b461ab4869441587121b143c188210d461054243947d0e9a34642968cdb0f3210dc15147999082492419547878d8a1e0c41086910d3a1a8c1c484c7082e105425986970ce6121ca3e86a10e9a39ac0c0852d281602cc9938cdb0ed11e0e26583428ecf1d9c2f289d9083e28144dc85bf1c811d9e4c88a01296626d2362c33b06d20a4c36287670efb05ac3bdc4c50ef3078c86347678412179420f8b4f0cba04b43b346c589961b123b3ce3f127e2e8a395c1e3100a46c2362c4c50013078c1b48009218d12ce339848705f208043a683308713131c2648293021e121c35184c509960e242548127054e12cc0f18ce50fde47ac362933507722d0a362cb3117ca0c142df856d21b912ce61e83b917f50e2614986a30966131426581e3021e13243a684a507120f0c02883430b9226244ef89e5135a1c444b244b3890e0a44160842ba99612a215fc12d16d50a9e5b58bff014e30fa149c4cb021e0a4c1db86a30992131c1d784870d3a1a44262874d094a0a9c29684b3057e1924175939d1bd10afe28d83b7077a156490882bf13c627944f0860101c10afe0f183430b910a9e351874d098e3cbc3518cdd0d8a1d3414983b7075e0ef426384870d3a1a4435082a709861924090872a854f1a8c36284c503c60a4c252874d098e0edc1de84c9021e19cc19e938101aa02242e489bf133e49c44f242938d46131c264848709521314265874d05250a561a18180852703240f184870d461a7434886970d4215f42bc82a105320a542bf86370ab20d0c73a8e6b0302506c1b48f01109643247e590bf2172432c79390c7215a010c1f380ef054d043e24386a30d42108c149810f28de132c15f84a90af21d3414892a1273a24e215fc293021e0ef4350946f0d46132434e8691094a13143a681e3057e0d0c339848728fa2084a1b940b0ab2060215fc369067a431c00482730b91043e14985e7021e135c267813f083e4d1415f842b0ea64cd460492bf183510ae2f386f30dfe126c29d8cb2857f1a8c34e86910d2e1a841cc842b057e15f2087c7510526179c0878767254a1de23b5c6632479043e3b58423090e1a8c8e4810f05811dae3a882930bce1d9c3b583f70ef34d249b58c091976082c1788a850b7648ba3b5c29307ee4dac10592ba8ed30fb430947678ea20a4c2f384230d46309c65f82f1026a0304180839908561d4c82186ef25de066c66747518bce107a3a4c35910190fbe26183ef0af10afe15080008527179c20f85eb05260afc2688e91099e13342f38749246a32da3a4ccb918421d4464442bf852617ac2f382bf0e911d6e09a8c448eab47b420c42bf8526121c26b81e3027e17ac748842309a60efc33586970a7e0c9480086970a7e108c34e86910d4210ac15f800101e60a740ce861305aa204c18d859a8ea30e6c060474d896a202c66e4749883e33649528cb68e8f512c09a94b10ec91cfe0cd8d028527132426584c50bd60a4c32e927b0e7d1d0e59c874187722d2a39fcc17170652244fd4293a6520a4c0968b8e8527308462d8293210e2e3a39dcb39180a4a9461047318c7618cc320864710911cae3228071078650ac0fd857a8e53191431d86410c8e372ca2c42c185821422392c12103551c8609b8139006507960f281988807198c2014395872a22c21bac65906e9105e20b94cc8e2717a4a2647118b824482387c24f29c51c0e221916a82a319bc0a847018392223a37ac51727a90dce930837282eb05d48e046e781da5342372c037279d1b8633794c48d8b143c66f41f387fa07ca35ec0f929dd1ad60fc94548c7317dca27462f8bca4efa302c4610ef117563298bf68517181c14545cd8d0a39e2294c6730a51168617c935e8b1f16fc947457181ca07922b7c64d0ca62e022a0c05923f914861638d9a8873015c1c48439078514561688c2288b70e1c933441f88b62e4c20f936c88b713245ba845b16d24b9c1cd841f170e14ec3dc9337093604bc26b899489830dac3e0445b89ae116c5c6841f170e15242fa841f03c6265426984c916be2dd409f812f2012126c1f583991dda077c2be445b89ae28c422d8994897b08ec6e6855d0af512de29a85370f6e178c81b4463a39e339222dc4d316be132403d8b75073e04bc830441f883e133c5c941918cb2064220fc41f08b6118c2358b6888c70e6c2378b5e88b719748f187ef266e126c09784d11329112e2ff80e0885b0edc9a4441f898a2dd220cc135093500a602e80288827) (q (ReplayFast.packedGroup 6 0x1ee4344870d082e50645a44417882e50644c244178d4604bc1f7c535071206c21bec6510efa3b5a1a2c6530a6d0a9e8048eed04aa3fea149c4d727b5043e3228180804b04d46fd4003804a134c1a280250006149428d8293021e1354153865d23c61fbc3fb91eb0dfe0df45eb89bf1f9a2d0a1bec7490a6a2fe2134c5cf04d10d162348024853b0adc3fe862d0c2508be65785e5196500961178025000614b429585250a360a4c243829d09ae1a1c351947d068a179465f8c8f184e107c1cf80c0868b1a5c4a38b8f1972334466d81351cda12da14ec6a3053a105c012800309621d34296852b0a4a146c1be86730526121ca3e86970d4213b40f185391002336c309846d0bfe1f54411936305aa0b4419a940b016620fc151841504160d142f2841f153a1dac53043459d2229740538a2c853b08bc012800309621a8c296852b0a4a146c1be8293021e121ca3e869d0d220a741f785a10a3614e4351947d0d2e1a849b18cdb0c2603a407c83ed04463c1400e834505810fbe28d853919b61caa14ecc9f1936324c5b58c69073e1d5429a422f845e0a4c00185250a360fba117c0250d461d34001852d0a56146c1be86730526043c243947d0d2e1a8414e822f0c8a203407083550bfe0cd4037874799b6184a14ec6750e221d2439d85e517f908be00184b10a5a14ac1be8673090e1a8ca3e85ad00de08dc7034025800612c4292851b06fa19cc14984870d2208bc14e802507de32642ac831b0b590fbe1f780e1169a4a94280cc470c0231221f7c80d01c233941ac87f70dfe14d477540258d46043c149837d000600941f785250a36121ca3e927505c61564280841f167e2d443ad8b908a0314043a3933502be04d465e8cbf0eb7198c30093d88e8f30746138c250e8314d44a893188a031d2c3a991770dfe14d4669931919a90fbe1f782a799262dac09a82a687df1c443a08501166100961be84870d461a740188025005e00742ad82c128560fbc2e647418a361d2214ec0030d461d34296837d0ce6121c34e86910d42208414e864505d60be417d8de907de530c2bd4501a54a2fd21f7c6450d4215e214ecc99030108be35184870d420a74017855b082e08bc160429d8526135c09f80030a4a146c29c86a30e9a14b4295837d090e51f434e86910d2e1a8414e940b286e338c64c855d024a14041f782a1053215dc21f872b8d2e1a84a1943ef8d2e1a842be946d19b610f43b4429d8d46000c243801904360b049ce83bb29b5000e1be8673090e1a8ca3e86910d423374281880b1a3201c41c78003053a134c1f78e6a853b000c395829d06f91c4661b92a516850a7624386a30a0633744058d19071e01c4a3e86910d420a741f7cc99237e086ca05429d890e1a8c2818cdd1016346422b838f0ce61a841f08e7107de0d0ca33400380060df433986970d463374405872b0a7e0cbc176819b05260a742f2841f0e221d046138747197d1d0620f8ce50fde1fe48f587270602506436247118bca317c5f0871114c10a7639d829d16961d6c92a8c5a853b06740dc8747197106e683f944a80071cac24386a30a060df466e880b1a320e3c038819b0ce651f4950800309ae39c414e82b705da502c17580b301c61cc40dc82a30bca082c20f82ff0e3e1fe46728c27269e317a0dcc37d090e1a8c66e880b1a32140c9508071071e51f4339872b000639c415b940b01660bb40c7819709a2135426b82930e7606e41cc805f0416067417f87530e3e1bfc3fc853b19a22a4433e8c7e856f1a7434885a5066906e61be84870d4633744058003053a06540cb8e7102d6346428186910e561a7434b86a10e82121c2d092a110160c1c30987fd0b4645c4219843705d6369c0dc90d51e5620fc82090b1056e485a3a0d2a10866430214ec48706fa1a7434886a3000639c42d08cdd1016063c0cb8d190a064a8422b838f00e251f414e82990f6e336a0cec741171d000e1be84870d4633744058d190a064a84348829308ae0e3c038819b0ce651f434e86970d4204fc0018e6b0f621684748819d053a0a6466d825f0f6f0694019843300bd0676950838f00e2184c2cc85a3086610dc3e4943700be06741058a2d082a4d3c52e47b18bca107c2f287b114a62fc46048213073e40b23d8d3450e7f475c99a472b8d46337434b86a10c5a497c16b8612892f33940af4415949e1794529437d8526125c20a83590526125c39582f1082a121c35183770ee21dd48f587610dfe0c04a50819b2362141428d8535026a0df45e2472b882a0a4c24b83690f620d6439f872b09ae0ee4595472b964204fc39589808e7f2c8426784d1027e0cf439f89808f631054149849705ee1a8c088851b19ba066ca57943e882b0a4c24b8369082a2c745a283610f622d4426b84cf027e2614395c1e30e551ec620a8b1d0526125c33283610d4620348f1851b0fde33743b0949e8e7f04bc80d44158526125c24386a30e7e10543d88bb30cd61a5c9ed47b18526125c3e087b7099e2d3c3d847b78526105424b83690f6d1f061498415092e0da429287b783c60ce41b090c68f6b04d44e047b386d20cf43cccb4f218d1056149849705e2135c3cc8bb302be2d3c3d8851b08291ec6149815f17660bc43518cdd0336460ca6747998526125c35184870e7f1cfc3c3d2a517511cfe33091e30fde1fb43b0917706c2) (ReplayFast.packedGroup 6 0x16ec33b476986b23a723b3c51d0e9119f61dc84b380ee12cc26584f30cfa1d6e09689b28cfb000c25984cb098e13cc3ad812d1362147429a87bb267a19f44af475b825a26aa279c00300ee2cdc59a84638a3a118a259c00300ee12cc59b8b35166611e42798399092a1d5699b87b9234513ce2598077166e000c59a867509e61cec9a48a211676197c2dd851d239913ce00184b3166a2ccc07d84f30bca1b12279d317073e135459744b3826a29242e88003180201dc60184f3096619f43fb85d58dfe468a259cbe708d22fd42f384b289e74e1c27982510ba90f561ea92710ba32cb409a812d17b2132c4d443d5800649dc3aa8135168e067c23c82f70cc2193472791e30fde1d841ea83510ba2107a3aac00324ee1d54624866123c61fbc3b082f7099649cc0cf8b47290e270a3aac1270cc2478c3f787611c9e17942f39273033e310461c8d21189d1d1e2dd93fc87db1af41f64729833e3d62385c2370c124f92359c19f195a04d45c046158c2a15e2357d2051701196e32291f28c37186c2e085c5185d186e9008a5c8c2b338c10d857c8b434d0c9d44525972a1306a528b2c88af19d419d407789a201da0adc0d92816056a20bcb3f026a302a1f7d1c90dd1056e339926d02b505de0768176871303144f3813513190d7e223928a86bb04b43da42e3968e2614a428b4481f703ec0dcc77d130503ee096812f166501de07d84cf098a133400180770372260c1dc8996837306e41ae8b3f05c62cd21aed48505eb0ee45c041b996ee0ee45994077837204b4053838926ca0d741af80771816230c600865d23c6495490787ef0fda1fdc31382f50e2e1d7c8bb8709036e05bc077814f2516462422384f880ef0d7c1ae9365025a029c91a8e6d11ba2fcc60a8e0f0f3a1e948bb870b0e3e05c40b7812900ee053c94586af088e20d21c4c12d07de0e241bb8c150ee24cdc70741b9882e0d1409a877d0372067c4f34417882e27c4a5989ae882f48d44fc89bb1c1e0bc40cf879d25c250fa209c17100f62a3a1f7c12d0712302ca458cac87130ddc3b8877323d64cf4670437d9da2383a07dc4c5099e000c07d8b47168a2d444c282e3825e4ce207dc0fb18a6312c5f19485139503ee32e80fb138627044d4819788f204d48f040fb825a24fc91a8bd880070b8c1c486a30006131426884cd2362202c292848701f619cc68c8e6b0686065a1a2d4f1025e04b45bb4197827e202c22b82eb082603440e8832b0b46407c04785c929e103ee09f8369067a2d3c80d94f12036202c83390c702da200c3ec8f6c8007000c1c480fb0ce6065c97b8b4f06d20d141be877f17c60bc48f2812d267d0df63bf8b50868b39f40cec4cb0679065e07d86730cb60e24001914f032e1a8c35587ff0ee24b840ce91f90a3633740cd861a832f453c0cb877f033b4bdc5a74197a5ee2d4207dc6a3090e065c282838900060b8c1a2819d0d46121c282851b0712000c1be84870a0a146c1ac83ef099603ea1f7c6150ca61acc5d78b8881f747e43108537171203ec4ff43458a36315c1a28b50833b1a8c243850500060e2428d914f06fa06741ac91f90c3e14dc65a8ce7171106768a786a723aa067214ec35917ce132c4d541978006121c351947d032e146c295852d034e008414e864d0d5620448c485ff07dd0a760cb851b03360e24001829c869b0d54197429d8d2e0d3426581e306fa105c3d98b5105e20a7220bcf591712130429a437d983a0d1459f434da29e1aac35387ff0d7620448ea92e10dde0d3459f937718150d360ce8359288a50fa0cec15f266a2d420cbc19b0712000c34b819d032e131c26a82e3069a0a74178837d18150d3659f841716ed0b8e00192f6854744a45b7429d8ca61ffc97091e50d9604b414e944b1376132c605429d9396132c1a641978d46202c735819d090e130c34e86910d2e1a8414e880b033a0bac20981d10712121c26180710d46140c1c792a128fa1914171927f28161a7473587290866065c2ff85a90636433c35690c6832f02cc17683890b420a8c2768747032e063c18d805f053220fa3a3c32b0b46434a151c0b30712121c265815d264e39d41a182a30c1a43ec7bb825322b116861c480030b42132c99383430546183486945a1901229fc3658a2a88af1a743488766833b121c35185031016130c0ce92a0834b4c045f9419d890e202c26183f10d46202c735848708ae069428184c3071e01c40cd8389000651f435085a124fe1d1c0ce474d996a132c4ff47478ffe1a2497087270c374bdc30d8ba5169e528230dd2731cc22f8a0cec6a1090e1a8ca3e85031016130c038838f08ae069473585a108ae038c1c4819d06d2202c1c48003090e1a74348833b0d824bdc30d472b86ae533a30dcb2b16c228cc2e194828b4333dc2ac9343298615e222bc4870d46140c40584c308ae01c4a3e869d0d220bac1f885a0833b067459c45a19cd61ff41f7c6970d421d1a1c4c4cf0992000c1c483ef16664bac59b43ef80060e2498586530d2e1a8c26480030d761bfc344870d0e4e2f646018e611732098c3be83ee87131a8c1c444b798760e6c6164389899212dc2d0835928321dfc3b8876f0c2a186c3b091770d660e24a1f45a196924bac5a244b7899212da29cca590426311225bc2f10ca61b2c34486bb0e4e1bfca0c853b1885105e32891290ee2)))) (q (q (ReplayFast.packedGroup 6 0x1a5c0a781d30992000c0628123033e2df45b6826704c62c8c51482a186ae3aec33342678006074c26980c5033e2d5c03b898d03c6053c5be8491025e04fc9788a2882472d1c0cf8b2c818b074c0a7807700060b3426480c504ce2cb2062c4d70a3619ac2698123018a264c0f184d3130e26341818982818b19ac269851b0246078c264813f1fe20aec0f1813f1fe2031426980fb05420c0e84685bd08490b360e9807700060b32091c1ab247248dc091802f01ca0f8426142cd859a2cdc5bc84c909ae2dbca42898e859b107c16684c909ae0e246a28534859b0b346e042e38c9e37e2166c7610ebe4e4c27d84fd0c32189c35585d306a20b8a0e9c07700060104351869116a22e0459f819f03a6107c16687170ec21d7c357872b272613ec0938b770c320cf435585e5171d0b36020807703a637045c441d380ee01040018b810a3a2e220a7c04100ee000c0a781d317122e0428e8041029e074c59f80031702067c5a88303059a35c2181cb3f06b22d420e9c0770082000c0a786a10ca6074c5f18c53033e0f440af8c4b08f24fbc9c987ab0dfa47543d083030932082c8df86bb0ada316a1e8c041029e074c5f1800318a6067c03b8c570d420f445f1865311a61aec3ff86fd22ce33cc2eb8c5e87a3317c2f285e718b630fc2ac947083a701040a781d309660f449168ba487a3000c0a780410966305403b8c1d07a2074c34885af0baa1d4a2d7cc150a3a11fc329830105da32646108c2709f3179429b44b383a6029a20bd48b19850f460e980770082000c0a786a1014e307460a8c0b07a21ee48d18c1487a311e432991eb266e1aac1828499073215b47348c2083a70104001814f03a6105c3598f5883a704b40018041029e132c4fc87291375053e1e881d3029e12cca458135025a1324279c4d7138112ce0e9814f0e520f460e9814f00ee12cc1e88135025a132426b89ae87a30f4426484d7027e300c0f18e0f0f4a4024393871f149a0de4128830487a3134c26484d708022f9c4d791a30f761c1c9ad83d0896717445ee84c917b210063aa8e0e83a7053c03b81d3166e468c3dc933709ae260c21482e389922cca150cb55290a261a0e9c14f033e1a5c26981d316820f5458f8263130e52142648b5483a7000c0e984c904cf135c17141d3800601dc34b84d3029e067c27984250d461a7434886a10992135c25981e3080204fc0e98ff11d2246fc150829903be099c84144f3833e13cc5a484c9168a0e7c28e873689e7132421285c30967134c0cf846309ae1002231c69704c6074c0f1908c884b067c34b83d5143e098c4ad94850992289a200c19f07aa2604a428b2087ab0d5c8fa872a829f000c0a782f397b62d1c14fca5b09a630ac26b89c302ab04b4179414f80ee000c0aa84d703c6053c14f42f3a66a01ec8ef8752829f04b4269814f054e084c18287530e124d6c119c0a717d1053e119814f054f029c525423389a61a8463b91bf1cd213241058399203a31aa0a7c07b029e05c41198c0e853f01dc001815509ae078c26986a112d2274414f89f3237e132414c813f03be0e24153429f93620bc42e182130c5e27da0aac15509ae26320aaca2909a62d5c0b5807b03c6053c5bd84c90b8604fc1c49008829f05ac26986a1237e132409f81df018a3bb2094c8a9266901061ea804105e20a7c92a404187aa0a7c8bc842500ee04a45f580410b8a2932094c4c7096501061ea8077084a2f7414f8041182e17ac4aa920d0fde084c74e871708c606dc15a80ef9ba64a5c942404189660f5403b842517ba000c606829f0aca23342658955241a26cc3f787f71d3a055438b91eb0ebe1c2423181b1036e0ad40dd8e3306020bcc094817101de189c03d814f2516010420084f889e319346aa44b380ee0a7c1ea8425246a300a24bc3431ff910961ea829f0849118e1bc920f0ee218847ee4425a34e478c31092f506010f56279807700060a7c1ea8b4916f24814377877528310f56001829f084a353490241d38356048c01781d2853f125c03b83d5000612cc212829f09e22dba212c3b9168d0a7e03b84970be212cc35186a1033e118c5ac8a2b0b8a4e1c4aa87ef266e1d7c2d784ff073210941cf83ff16ca2e0c21f829f0af9187e3af8b0c8c3b1d1c5ae85c5145d17c61ea800309aa18742f883888c3b125c1ea84b307722d122f8c077092e0f5426a85f1096604bc3b389848be32dbc097898e89e32db43b38b4487ab1a44351800300ee19d409383d50966125c19e84c709e22d045ac876716ad074e3398725247248dc07281d327e2074415b83e089e311fc35184a90732107c3a1864d0b7e37e219ec4cb03c6131c444847f0952512469083bd067a17c4278433d8996078c2638b23067a067c84293b32471125e1ea812700061a8c348867d0c3a125c23f84a90996131ca2483bd0c3e2384278812d1335187e096882689e311fca058dc51932338c32d923901ca074c1f093f0892f12cc33e8077000604d46218c41092e13c40cf851d1b8e13f2278c61f033e0bc432684f118922eac1a885d30a6d125e33e81350966000c620819f00ee310c3b787ef0cea125a3b7c75f1bed187609a867d0c3a132c996867d0d46049c265864d08fe12a41cc84c70efa16fc6fc876e8efb04b44de476f825a272230ec67d188a18742f28c488c3b187452c476b8cbe) (ReplayFast.packedGroup 6 0x5ac8bd86fd05ee49cc1a586d5062607c415c86eb0cc2478c3f78e4f264609a49a0879a8e1f13b43748ce50fde1d8437e927324e2066c0cf91b118551bf69388bd48dd749c461746e9972e0ee45d346b386c245dc97091f70a36533c0cd89168d5f1bac5d386eb06c22f52351cdcb04e90b3e17782ce8d2f2b9c2f48c868cfb16ec64246678bca323a32dc0d3233118be7dd904b0502416a24fca25042a283200ac015093d105e00a8416859b00541664351802a0d422a0c0150a81148600a85208c4300543904123802a048a0adc01502b5168600a85a0861b00541864149802a052230fc01510b9186600a94c28c2b00547b245f1802a338a2ebc0151045175600a948c8ba7005493e45d1802a43a22d7c0152855165600a940a89fb005467b44fb802a218a279c0151cc913ae00a8cda890b00545824309802a0c2222bc0150fa903a600a80e88067005401943fd802a12120a7c5ed029d0c7609a812f130d07a61d089cc829f08540cb414b8bd6179463340df825a421a06ec5ed0bca2baa038d1c507fa1f32036c5c10b6629b2035c0030d49018611a93dc804714341e440218a1e349200ac0610046005406e806d278e01ac0108e0b068613247454021804600540108d8300df13241a1406b80de01ac0bd406d80c201bc03581e9107d0186030885700da134c436406d802a19d41a1802389aa0054038833700c249d442b888901be01841098903041e21dc2fd820b004601bc036806b0e1e44248df86450c6e241419a85bb0cbe4dba06fc01500e2222419b927500c2215c06f89050b761dac32f87ef0fea47ac36782ff0c4a0bb40a785950296165a0a7c6011211052e030890500de164c18e83552721037e03086711d8e240c93785c1253101c603080df00e2135c48541418bfa0ab205fc0bf00fd037e00a84eb067501c622b8015802a037c038814f1059037e06f8015103601c626a807081bf01c406f84d509223a2a06fc0df00e2005426a9235107900560b58071004200540a78141099a052a0a7c4c700e3037c93a802300c201c40a788ae80e301bc036832b293a0d54030807100de0ddc3b9933d28ba478c32f8904829f22248ba87f90e4e44ac1bc820b05b6053a06fc82101bd053e037806b1d9d037e26980df01ba0dbc011807100de0184457835b0d6e13f429f8669228a2412011c14f11de13cc00a80232316088a279c4f300de01ac4288852829f160427d867527da13cc2d7807100de053a2d7c06d09e601bc2e88355065622ac2d784fa8ba317fc2e88ae309f517462c093eb09f516be6ec885289fb01bc036948289f723dc35b84f3295614fa279c18b11c112de25b84f319ae170c64644f38b7a16dc64444b794e22a6c2da8a9e8967191431d86410c8e16b49db930e893f196408c849f0a8112362ae81f70af511e655994131a1e2e3a231c5eb25ed10fe9528c44884b28545854417813a435a1fec71d0e250f4602783fd24b90d469d890f4867b0cf4837844520e10cf6224844320e90c0e92482a8859b1a14324848f091a00ca150d0e321c2164c85a42679d721ba42a7423380aa088a0e9c18f05a502ae0558f6c832f194c09a894e82eb03c412a882510e5053e8ac94c12229048e2fd86152686399207dc63b0c8a16a2062c0c5193e17bc58940c58bda17ac57c4077a7ae2c4c2f48cd8800701dc020800301f603140918c1d029e105c096874c829f065c66141238082000c07d81d3018a053c09a812302ab029c60a4123829e031409a8123018a05540cf804101f629540a7813509220c1410582130e761d5423c86a109320e642be4155818a053c09a8041000603ec9bb871923aa1e8470794911829053e03b804101f603140a7869d0d2208cc0aa8a550996078c4dd8343025a3ff40ba83010ea61c249ad826682eb26ec52a847f05da0bbc5d28673030205d4793807b04cf131c5f9415581f6010400180c504ce2a3c0aa84cb13f105560aa84c718f9099e062872903a508ce0e98041000603ec0628cad0e52302a07dc1d3018a053c03b80030992099c11982a1059a135c26989ed135e259c07d89cf033e26842de8462859b065c15084d703c604fc09a895f136e134c97889aa854305ac096829f03c604fc15082a78a924e6a150cc071492134c9788be6853f04b4a4540fb85de0a7c07d89ae853f11e409a8e028467053c26481d3018a000c1198c011952134c6358a7d0d2e05544f3826305422f0a119c1d3000601dc0a780c509ae04d426481e3027e134c1199009053e0a9c0aa92f118210a7e4fa85bd12d108ce09a823284cf000c03b8697029e13240e980c504ce33046068a89194a04d4a48874b0eae199c5e5826303c604fc97884d318e9099e26482671832135c601813503c604fc52684d325e22faa133c697033e065c658873f025a27a41318bc529521d8c53f873d0ccd074e062804100ee000c35186a103a62f746268c57033e132462184d3292204d423c874b0ea61e9c37786f309fe333c24c83ff01460e6421f84b683a7074c001804118a62f6c14f80c483a7099c02081d318962f8c06284c7186a132c4e5815514c5099e0e984c917b203142698c2914b2055427941d383a6067c2e8840083a7187c1374123915a383a07dc19f07a903160a781d30992134c03b80c5165e2cec26b81e3027e03ec9788a20818b)) (q (ReplayFast.packedGroup 6 0x17a45074067800a0384033846b024a17cc35c847308ce05cc30982bb25b2076c02082a885774d0c1f6857c82e70014233847301c2019c23581250be61ae49a181490cae05cc0858299287611f41e64173800a119c00f80e109d6019c23581250be60e2c2be91950a510496242806681c3019c002849d0be611ac1978cc901c2007410e946c81d30cb404640e18cea019c002849d090a11ac09292ab100e0cbc2bb86450be61ae466481490732059c239801f08ce03a40b186210c9a1c4c0b987370b720aec070432f88d6019c0b1936b04160cba389c2c906861dda24ec067000a12142f9846b08ce0e2c29e8d1907c2465467c44858ab21c2c33987210be6007c23584730716049407483dd0a51038632680e11a510d8e00f84f30be215e2197c32f25ee2aa455883630262511c4bb432f8cba4bdc9438aa881c34cdc355849b1561001607084c70009052611d940726c1001600281490cea019c0708469003e0c342f9867306860cbc0b28123093a082c242449d8be6007c2be945309e512162428ab125ed121697b92bb155107966778494800b052403380e10be639a49c183d1003e0c3433a8343014a00120a4c4d501c104962f990430fba15ea070c67501c21e0c0708149024a187c03385f30c4202940f1946f0cae007c339847f03ca0594389854103fa00cc9938055246e05620f2c5f328de007c2bf849d0b92005482141d183a24c1a092c4cb01c319d40928343024a052407080670be60e2c0f2873f0ab612123a1d2d905511cfe33a80670be60e2c8218cc900ba0f0410e83870082347435a82670ba31af4154426785d250220f2c67500ce17cc1c586570af618f4322855b0fe2347428d880d06aa4e4411f80d32811049633a84ed0cea019c0a480e10be60e2c2f98657003e058c2e8857f05f20bec821857b04ce017409283871a3a1cfc9fd8b1703b2042c0f2473f84760f4432d81988e7716546e2457f8c8a15fa39bca6514da29bc3958a688e27007c2be857b077a17c224ec6570afa15ec24e863d0c8a18dc0c042958c8a0a521f7c01f07dd18860ef94810af9187e30f85bb0b8a275a30fc9630b7225ba2bfc637065d0fbe01985f106e70eb48214295a76a15ea070c0e1029219d403385f30cae007c27683b708fe348433994db0af201642bf863d0be2059414a432f86620dcc197429d803e51bc1db8d210af2157431040e18996007c033829d075a0eec2ca814902c619cc2f9865701c215dc2e8818f19ca1fe43938125091a508c1aa917b07de0ddca3441258b2a00cc1a8848b1d4204922e8d421091a481a070c067053a0eb40b585f30af6190c0704571858e08fa1f7c5c50b720ddc52f429d80ce17cc2bc855b0c8605ac070c1490cba19d43f88d1d0a362034070935707de51a414e92a516b1121632e86750fe2347428d80e126ae0fbca34874917d50fbe2e285b915250dce246941e82a303542b841498cea019c9a4938300ba156433885f30cae007c3908373029213b4a37847f0c2a537c58b84748293132c0b1867500ce0dcc33885590e424d249c1805d0be6195c00f8cc907820e2c370815107ba1ad411b83d1029234741f7821d033201040e684850ba20aa21b9d349076e0dcc27640058ab219c432b801f19324ffc002861f27c10dce00f865726924e0c2ac86710e4201741d685950e6e10cc90c843d0e760dcc389847c8e7715643388657003e4ffc0ee80051d851cde0b186711a0e052419a472b8bce101c96f458f9a863472033c0670b1e11bc036450d8a1a1a922c7c0670e5649ec2c7472b80ce17042d992f70bca2a72392c5e71c9d0886018801d0441163e2c78a908cfb11fc2614459922e1164148458f8b763332036c58f00da163c33e8a6a8523120428782908e43181c99746fd8bca286a232c4870a5a4fc2225c0d101aa14ba1a6c6590d0a1204324432d88fa0dca193c65907fa1852033c34d09aa019a132d4410465019e033851b069a0f6c132844b261d099603384b50a3619c433a8343065e0d544064067869a11941a683db0ce209940338647064e130a033c265069a0cb411b80668dab000c15540678bfe19d41a1801f08e203a40b380671a250cb613282370daa0d32132c34d07b6099419646e9a416056236ac3db003e176432193f108e203a2196c675068619c42d5832d0bfe019a0a5c6d50296321a119c2a504660aa21a6c41508fe19643388675069a17fc30380e122f6146c1aa84cb06861ba42d184c3064e166ca1280a5003a4842374c415069a17fc33a84cb06861bf21a6c415099633943fc8727082a13141a6930f096219d41a1861b03c64d9c1bb434d8cea0d0c33886e90a36203425a834c8dd310540a884c50dd211fc338872109860ca40f193688e4319641ef859d03ba50940528b17011d105620a861a8e27494405244158cea4bdc1dc84150b821cea387caaf083d1bf6338917b06aa0cac19684b904c91bae321859d09851ba633885ab01f6040236ac14b0bce318a359c1650275199e34f86950c25187e32184bf28b912460ec80e8851f17bc147448989223a4491a43618b1a35249a64235846a5172189c4890c3d0bde1348bf3177e322461a864f06c2199c3bf42698d5e09a43748ce50dfa1fbc3f687f90ec21acc39394cf033e506461542698d5e1ba433091e30fde1fb43b087570e1e) (q (ReplayFast.packedGroup 6 0x198400486770fde47ac0118d9100d617ac265849880d700f4004841f0cc219dc3f791eb193a01ac53c4499a94a32da244c03d0046107c95284cb18910d2e31184988557027c04d82aa807b49c424480090046198426586770cf21fbc3f691eb0ec245dc01e86b11c5e14949fa403d8b9e00f41a584c0807b2d1401e85008913151400486610cee19e43f785e523d612222a6c4d10045151626580228a13179c5fd44bd8bce2b12244cb4b294a3112242c64d253d0d762f3938680470024011835d134e29045d889550ff21c9c3fb87090fde47ac1bc8489083d0d760118485139225c400486610cee1fb43ab87ef23d6107c1ad835c890b002433086770fde47ac0118484832332dc0358a8481c347ac20f806b84264b92011c009004601ac4aa87ef23d61934a7c899f01c2268c4c092a51342145c1db934908ee269481882f1133103864ae8509130101ae00480e1004601ac0c889550ff21c9c3fb87090fde47ac9a88aa306f21226096861b060906460048a070bd24e1a070c06b0046002451b8ab5163a04b4107920c80d7008c33a8341001217dc0c8813f01c2195c2448b21025e3ff46bf81e30a8a15340354489801216844aa87f90e4e1fdc3848023262a28ec1bc812d0c5103864aa87ef01c22c9c25e8b2081c303842f28489178d03864aa87ef01c214248948a3a832319d41a085c10bee0642314d20d0c37093c0b845a18046002458e8787146e14245d685fb0cea0d040c885a08a1315542f28213206513f61058127106d0d7633092e50da2090c9c5402389fa002493880230b42198433b87ef23d6186c2848aa50bd213148948b448047168433a834124e21ae433086770fde4cdc8f5835d130a18a409f8b45025e10a40018d7f00462d1a314c5f303210d762f9835d0323000c0c8435d86ba38ca284d3750a11186e4b08e371445170600485a18cea0d042e041918a26064430d85a08c3f092489b461d8bee034c1748731054913f693884fc8c3709cc05245c183c6434227ec0090cc219dc3f791eb09fa179472744fd89fa271a2dcca0b0506084455245a1832218fc05284a909b239d2284ce33025a25e227ece37169512f62f29128896f17a435544b3a88e2b3a242ce37083d120e32994f888b3194c314440b8c6e1baa036c06d096d0ff61b984fc80c3158403043738ab60dca1d9c4830de90a26329828886eb018c918433f858e12f2197c5f703210c0e8b1916f07ce3e4a148d15f1f020f9c8ae41158522106c072811508b108261cf839d13b903ae04691c301d6130a070d129178d01060b99397272900561ed93430ab24e640b9400b87664daa004c009098e0052004c01508e2010400a820908de03840028675067e078c00f8123003249a409f80090016202c23480b702b1002600280088413005407084cd041109a631984b28413078c0028675067e08241b490c681c3135400a408584d24a943874041810a197402084690029010697b80410b76038453c85ef1435010602080e119410a7614e8abd0bca2afa14ec5e90bda2f42135c40b26263162104c00504d61704104426995fe2bf42f48cb6810b0054984808482e719bc7284085802a4bdc387808502e6198413485c1254a528c57e84e112f909a637e8a16810b17a42f680851532083c8954173800a2af42e08a06810b00145e885c1148101062f785e71629005600a861d065e09a400a8303010a0a740b983750bce01021bac01514de16ec6454041a546010214ec5f7053a187c020834d8cc2528a181c303069a0cbc29492a2869b0cbc1a685bb09090c0e1ba834d0cbe0c0a1bac34d0b660cbc002850925462ee21a6c32f002a00145dd812525450cbe00a861d04d20054036832f0b7217140028a9d147e29dc3308724865f16e42e280051a42049c4a18a3e81c319348f180e10fdd0c0e13483b71a42049c1974269802a09a4952938c84d3005430e41e5826a37ca042c01500d901060028a390b762eea00ac34d000a021413485592212082c0f2842d0b4202141348675000a0cec1a686af06d23a040f2855920464d0c00f85fb28de00cc884820b07fa15e421686590cde01041ba8015023a132c833830303be02ac2ff89bd23d2261a07ac0f5055116865de8b1f176a2e5c1f6c5e71cbd09a61a680050cea09a2042c34d03ca0fb4216938304164d241cc85a10a5202122d0c0050c9a2adc3668bb48a5314a456f85e715d514a62f485ef18cd021632687ff0d124b8438f92e5083e2a9c0428b2e87db0d3428483ed0c9a4b5c30d43ed800a2ee42e083ec8a13037434b434d83ca131433a8005067607942e283690996078c13590c6860719bc9f2867b0d820c0c06992d885d711fc28785030a120d3429682ea882b04fc00041e5882a4e0c10581e5000a168467285c50fde47ac29441e5882a4e0c10593490732001438985c50cba33940f287ef0c4e47ac17f8b4124e22c7a389c0050cba33940f287ef0c4e47ac17f8a2324e2287a2d0ca27225628ea294cbb725ca2d5224ec743054912160028a3887db001451c85bf1479076e6ea81da86c70b5419a4067875e019a197d35329b50c2e1cd830a857700c415d43278bf6168215dc02f003a48742fd836283b708ec16382a480cf15641de8326800b00142668005098a019a0b9ca650b763192092cc8b0bd22ba2070c6ab29f2) (ReplayFast.packedGroup 6 0x23419689fd01490a263a18c24836f1c9c38683790d6206da0cac19503c50a1e14481b70e321bbc67f91d50eea0c1414383788e8731741ac8b9101be280c05384cb0e850d2e379834a851b0d6414647cd8cae153c34686488923114c248473b8e762aca3e0ca1d0f82535c9ae8ab28f832a6ca6b8b12860347ac99b83008adb4cdc8f5856d22510c06180862726411ede00293e28f6b002481947b38c9e194c5ad47b1986a0d645f947aba8d62d02217c21b043200ca03fc42f00fd12f631b8645097a519a1ebc3d715811e96794824d215d09263d282491f1a092c7a8424984aa092489147a5a2823da412691068f4344f43d08255049a44123d0cf6704963d3a3cfcc8d0c02323a2dcd0430ab64aaa11fc2d5047e166c18d8268850716e41418b4b041e2b6224fc05d00ae513a108c211093d181e30385b08f071e0c1f283eb1e591e5e329894e8f0f0024868428d85ba0a323c1d0db07d23caa3bec5f70b23164407e808e8eef276c9408b608edf018c0348f70801b20dc006476ba21e11248894767800a2b8a1bac5e906e91d56420925305510ea61da83a90eaa13ca3b1c5fb289d017e02f854e8d93165401983511d421b223afc6570c8618f42ad810e8eb34d0c019821b07f9043e3398595021e00ca3aac1650e4a056c11d40f581ea1272392c6730e491b2617d91f086cb1b2458441d58ca61aec379836511f6082c0ea4751826a33ac0cf474d807a0902328c6510ca62d523a4c5790af601741a8405f80be17c23a3c3ad077616523a1c13519791cfe09a8a868e7704d45804211842608445534737842653ca39ac2132531124e327839f09251c7e38f8959042625d2398c12d12fd1c9617d947a8e430e7c5b140f79b9603da38fc215278116e62b285b88e2703fc08546d3802e00ac1e2947e8cf3038c072860a8cc3191c1a8457183fa00ca278c0312371067e0cf8b0c88c7457c2c9911a887f008c002824108c610fc61e876917f510fe97b843f08c609042f380090ed2307a21fc43f0482118c0048c590bce132c5a584f1138d10fe1208463087d0d4e0018352887f10fc5a540af815e513a231c0230d2e1b4c2318023000a25543fc87270ae2198400289550ff21c9c32e867928320bc4a4384cb137d19e600289550fde1c5c32e824117ae471c16d85e300060ab405184cb036e04b433c46618cc22d0a369c4630046001438987110da51c4e20f87118bca4e1a369d2a519211986a0c8b308adb04d4182856d1d5915c62f6866128322b122a2c75116cd13c609684f08413277c4f5839b13a907a610481e8856f19c415b44bd8ae20cd2167c213059d09069c1800c821f05940c040af80a60902006c023015e132c577855d0be6002432b8675097a000c36981db12aa1fdc38484c50ce619d40878343028e0324006835515c6461474e8b4d0a8a04b40b746d3800618f433985f30cae0ef407b809f0272132c0b2810e897b008c0048aef015e002c26287110da6132c06484bc8e2321c425e46d3877a19cc2f8816509421c4c25ec711270e1b4c579851d09791c4e735851b0da51c469c386d315e6179c2f7851d160d043e1a1810e83ab0e649b540af8e26514c38886750686008c00185fb0cae18e404d80f3014a0754057871f0e41075600181db0ce6043c00681d5284e494c152471180124e1c00487130e22008ca29872506aa3a72392c0030bf6076c9c886450c3a18e452880ae8e43195c057805706a11c7e30e8a508e231c442f3841f022a3122389d36b073200244aa87ef266e4e1c558841915510ebe0738758821f190c31e810e82730ef41d7813881930324010457f8afe15ea08ac1351cda48cc33b40fd81fa0ab2064c0c9022905de3cf81768d730a147ef424181ee090406982768a1b1ae428644bd95e217a464a44b38966511c25e4203840617c406c823a8da725549c387f70da62bca203cbff080e305237ec9f9080e279237ac18509850a36146873527111bae61f8c5f080e314a368c1fd0ff51b3696094be8d9302b464b46c7820a11d2358c2db25511abe3278796885711fc263842a8d532c040568c92871b1ef41c685628d2f00149c3467b8bd61a2233cc9ad0bd626d2330c5eb0bda2b4a314cc3525ae2efa2eecc8f18d2101c63e42918bba0a4230dc4731b3117762ee8f7907d2456a2eec3eb07ca3dea0f4c9cf03d227522e0d42d096a245a2a3cf270a8e43222d0ccbf0c0232f22a6c5870b0a4462249c6a91a5a22ec364849281ef03dc15244898a0a1224285450d8d0a14322a3c3e7219515164e1851d138912fe25f8330815702ac8334313a4120c4c0194411a7661042260c4c11ea216147ab452580b60f1227ec5470f1510d621a945e8983161c41c449987ce448a244c435255510be01c803700010dd613085dc80e3084403842e58c9e0b921abd155222e162c8ac4191a83e0cc209cc5f10e7504de363867680d7093c1ba40238a9a008a01ec42f106e342c09b81390be1008e2a2802324f62c949528bc48047198401e8009091219dc3fc8727083e0bbc8e8806b0046064409a837706ae30220c8c2ef0cc200248e884fd2255008e01e841f05de198401180090cee47443f791eb099604d40c8406b8912002401e841f2656082c33086770fde47ac33a806b0a8a52948e3945327060b6c19d8a85047a440a035c03d083e))))) (q (q (q (ReplayFast.packedGroup 6 0x13340278473011508b6266861b04e64daa10bc601083d080e0ea921d0fe107ee2038c2683ab1fc48ca81d483f31e7c61a882b17e507561c9854e83172dac0c58b80839b187c7b641c78ce650e20dec657252906e616e84b726e506be10b8a1f140e085451e41a78cd60a4a0c9c3450829062e395841e82ff1794327846b1012263a0b9c22b0089031e264898a80c3008c0048675130a0d0c063938321f2264438f85f712aa1fe439381690bfe01844c18359269a452c16d942704c9031e20f820b018e26442f285550f69031e33a800906863a347478023130a207406385ff02d3020c4c140c7a69201742ac870b0ce201842d385a9043a0e1c063848b085d054e4c792eb1315051653193d914a904de3218577095100de32f81370b2d00d65b78153180600dc01a8145066e27a406f8c4282a7300c1ac8c42828b00dc48f8034811f077c2c84035978a29fc01a8caf16de084c1178d30806b00d4105808f006e042e35b8669052500d601b86b7006a2bec2fb8bc5237e50a47878101864a0112047cc43196229fc5e28b6f05de4b943a58757239500de01b8c0316de310c6598cb5000a4e1c8ee85cf01070d643b34035806a310a01bc023196900d665985e914fe0b741bc87710d56194c5b74011821605cc08480bf09a6195c1f183070e4a0294022808f006e004400282bb0512162c0b48101146605147ec8ee11fbe0e140a9926b00661b6401a80590106131c0008131150d0406008810b008a134c0b980050512162c04780bf0ce609347b8830d020105a608587250212023c00882bb085e07e413a4145821602fc0088005008a0c1c2b283e3028a3d6c1c2872d0d86172a0a2c011000a15941f1814482a719cc0fd84bf03f9004601b810b008a0c1c05f83e31eea05a40088fe102a644c201bc0bf014a042c084808f0e4a19cc32b80550be20c9c90e8595281e0cc2008c169017e3dd408581730212023c02283070aca0f8c0fc930507523f848a880370dca480c81f86d90db644ec8ab926b0d7e0acc1168011074a108c2dc416982fe059c0b1810b017e212c0478725061a05a440b90d082ff042c0478673061a0cc2047c10b008a0c1c05f809d013e024404d80a1003e3f847ba913122ae426407682b9011e05fc8349159037604341af415387f21b92047c0bf021605cc0a9804502fe12e4047417f81b6036408581730c15054e050801f013e21a44a6884b0c1a35ea085c109017e0f8c0fb810b0b020f6c02083070ede054c04e809f0136028400f8fe11eea44c48ab9153213203b4a6984430f0a4acc8db876d20d20ca48a581bd10bd054e32b810b0ab204240fb8041017e02949ff84f32691042e0848f011b7a03640fb83a9208604247808dbd01b207dc90f864528ce1d7c683816500aa016407180d308de079c0d38158821302fc9b58aef270617cc1da81090216062c428857f02ca080a085c0bf02122bbc2ae9383047a2144269833a8213134c16c824100162a1c5508a7b0bce28cc0ea84d512e5031e30a86c0817f01f41fd936a80ff0a245a7807e811f53041ab407fa28a452a03ec4d5009e4af2034c1b90609011e06982cb29ed01160238f4d00fa44343ed806922261fa480780471e9a00e40228193236e1b7c373407d808e3d34022807d22221fa4807871908a201fc82a94ef1fae03b42589113088a0fd40d7407f89720112023c045011e42b2022d0ad0a9642b402281c90e3205fc0f0404580fe011c82a807d2222443c05f83cf008a1bec9e6870309de01a488984f5212242b40e383e30fb2482a051c461283901a685681cd0e321f8a022c07d2222443c82a8047017e0f3c1f18381088601fc3f4900f021201a404c87fb0e32054c813879b29ce0c1c88990912216042c87380450146103c3c7868303de2e6c88040a38e32027422b807d014502fe3f4900f021201f4888838108861fec38c87810f0a4f348db840f02a6409c3cd94e7060e444c848910b013a115c051cb9b1cad01fe82a910f00fa44443f4900f0ff63d3401c87d501460f3a023c7e9201e415403e9111221e110c3fd842300fe44342138fd701e63d3472d80470fbe028e3c28789236e1b8c05f902880ff443c85686bd1fae01fc28f8f4c80ff01f488887fb0e861ffa03ed0ad0e3201f47eb8437089e4b2c20d407d80fa01fa047c719011d01fe05182c5221a1fec7a680ed00fe12c48898193236e1b7c971911480ff3d34162910d0fd2403c3fd910f1cb601fc36c925b0df21f7c063876b20520ada0c9c7e9201e1fec25c8192858b0fdc2278433058a42b21fac0930fd2403c3fd87190212070c6b582af082e42b20c9d4bb20a9023e1fa8193011d1fa640184d10fd11b9e7a687fb01061b9c4064803900a1354401480d9fae212c92388509007200c09f4805900a200c91448059006466c85648038996078c85647ff8702110c48086e68ff742b40b581a88fd3131409f47e185a209c23eec70502e106be0d790908fb70fac88a47d59e9a443c3a1c3e922291c6608190ac856f12d482a40fba6c603ec25c82b68d63083ca214691a4921e822fcc5f90cda19543428e690ab21d1c9d1443b863a273c0968b548763000c2fd94db0cae089421d86a4844f289c096896682db05b40bb42258c7a46442fd91090af20ec421e86910d62022c11280d3044e0aa2358c433065b) (ReplayFast.packedGroup 6 0xa66264812992e6197414c8061057209040048837024e04a44af42b992e633943f78061041647ac14c8305024e0a8c4b2848312e10a8e1db84c71fdd0a664b98967254a018212dc1e302ff1e0c0bf42358ac208d206cc559221101ae37a84ec807700ec03540c184b628e415d82a301b2135c264896303c6299c0978a25027e0d1c14c90090bc60ae42b48259018215f212dc25b14ae39843b891eb294a289215dc4cf01b10ae615c8a0c85470a8c12d42b98bd229ba151c20b144a0a6609a830523d61dc452b9419148d096e06c84c914cd0366538800901b104f6045825881b329c44aa8a5706fe291a060c399053203640608c7317ce0adc1bf825a81830e6495280c117e503661dd82a3004e035c06c801f11c623f409e814306da04d481242998532179c63080c117c90a665f882990ee2506461942a387760eb432b891f0d6e4d0c0e986c90aee0ec20dbc20b036d0a6699b91eb217a31c2149c695285e199a146c37f1851031e2c68459041615440634273a54a2f9a12dcc35254a30a212ccbed16b60964617835901be135c4ea425999120bdc0028e4118da04b426589d48433180491e4101822a00d2038c1df0ef9010620f804116ca179c12c92f71711010612c8b8900460024020841f02022e14038842d0e222e0a038c67117122d640388897006a0b944aa8b830fde195c2ac934927064cdc8c883990e8e0864166945084b309640808b8500822d6412d84e3085a01840f18b8314560986400807b0b863cca12dc259006a01c42fb800309ae01840f1813f025e35d469c851116f2521401e425980822d6420f8b650bce132401a839b1a5a04bc26b898e8083107c0208b830bca134c5c4800912aa1fbc26382a2808304045c28071268601040c4c4d303120042080c10104b22e2451585bd04e509662dd8a2a820304045c4802302022e245a4841f0c02020c01e410182021adc13184c904b1040635b80710bee16045928a2b1e1e08ac080425980c2078c01a813f025e4022038c41f04b62e1401e8a2b155a09842f48b4900e22e0c9c1820b051901c65568a2b04b22e245a482dd00e2170c139427f85ba4c8c9b9427389a62d6212dc27304fe17cc12c8b8914562d642de825a84ff28ac1398b590b7a107c5c18425253109ce12c84d31711096e26484d7006a04fc0308621025e0b1212ccaad25f6107a02dc05b26d5033e1b98758807b033c01e84d30531033e01e80cf09a63072067c259006a2cdc0678c17056e15b43f740cf819e001401e923b0525033e0028c190cbe19dc3f787c504b200d459b803d04b6082c06782d904fe305a067cbf90482033a12dc0050cee1fbc8f58259006a40bc59b4259966e00f426f8c1d04b209cc60b825b056f00144aa4273807a137c60e8005166e52540058c1904163a2212ccb37007a13843ad403d807a0adc60e403d807a096415c8c1904e64e0a15ccbeb0576135c15c8a4d136609642f9803d17d601ec31082731e8d0b2e02b863885732cdc193820b05960ae2193c5f304b10b2e12c8beb237e306415dc5bd14990ae601e8035026a0adc60e825917d60ae415d84d71366293431082c580f63bf215dc2590bf61f4456542b9807a04fc15b84d718390ade01e80350012045459b403d84b22fac2648c1d149a171415b8c190cbe19dc3fb87090572082c120800d007a049c9ad89b285732cdc2648c1d17d629342e282b71832197c33b87ef23d60c140938259166e132460e8beb149a171415b8c190cbe19dc3f78c1b1a42120c5fc42b78992307412c8beb149a1714216829397f20d7460d4259982e096460e8beb0b7e255415c87ee84b71fbc13f917c84b32cdc60b8beb052619b415b89b3149a170c109807b0d6e14fc15c872f04b6096416d82290f92078c41f42b9982e2cdc5f58a4d0b86084c3e291c518350ade60b829327a62fac60b8b37149a306426485b50aa600d41cf813502ad0a660118c1c85272cdc5268023183a134c5f585c3149a2e7470e8c1a84ff084c5264273806a082c26984d717d626cc0ef8b37026240741cc9349149a26cc03d8c190b7a26cc01a8b37026204fc77e40cf819e305a132cebd07ce3aba0c8c343032106960d28b6082ff438486e83e71e65054e3298060818f342c120406182a601844cb80c700c2133c4cb415384ca49ec2648996818f262c20f898f018e054c4c485e725d5031e20f8273132205fc0634273883e09cc4c6898f0d6e53749a4904313261544300827f258e262213fc6850a22260c1e4800306ea25d2139c98f09a6261c4c5851d275a26240bf899126921d044c941539316263c1cc8153131a14748f741538d6e05fc4c886850a220f2400189750bd2054a063c061132e031c03089971312133c4c885eb25d6263a0b4c2990c25018633a899702d201844c94169883e265c01189850c0205a2132c4c5131d08be240838a811711ac32b85f301161434403800308ce09fa0c9d427093902ee05d8445089a45a205dd165088e45b2045c4cf098a152c29e84d1045e09cc2358265027e0d14045838308e617cc32b8345027e401c1e680030176064c354836509ea408421442738be611ac957822f09a2152c262813f068a4012132c6fd140908be268854b06861e1a116d1ff0af5022e266846b0be6195c116808b0af64dac31e86450c6e014426e87f28117)) (q (ReplayFast.packedGroup 6 0x11fc32c805b0bfa3bcc1d980531b8a158c6e5843d0da9014e019800d0992014a02dc003013e00cc262800d099219cc23f86590bee0194254868f00b63714057801d07264ecc27e808902fd016e02d825880cb00cc00684c9013e0194029c06d00a501963398659071a371202dc021087e323c2ee879f04ad014e001847f0d1a1a3c1a484a900a20222019c5f7006501261c882010b4a158a019c00300a6000c155804900ca016c251867308fe196400682010066000c308802c80b7027c0248dc500b613241a1949a80cb027c0248dc500b6000c32c84a30d4a0194340949a80cb000c024809f1b8a157c01881da8093016c0018089094a131418383a7083a0e8c024806500de0dec98d863506e21db408686fb0c0607b40f783d924921012037c68508fe01bc0588843011a114c76f40b1814a1a14339847f09860af48e1808d1c260c7c23e840880df0e8c05286850ce60c1c2c0806f0986470c046831f25da0f6423e837103da1024159888680df1a1431e86730962210c046831f1dea16c202fc0a525f2023202dc0030d66014e00d8053289d0036265806f0022027c0648dc50ab6157423f81bd0bf6132433980030cb20604a10816500b6144c28b850f039603340878139085e076c038800d00a60632006c003013e03246e2855d08fe06f4a1084c90ab61964339818102ca016c2898517019a043c038842f0272059c2fd800d0972017c05881e10a8e1dda066c0cd01b611d202dc6590ce6027c23f80c9037a06040b28dc50bf6000c02d84a9026e0aac09c405b81921964339809f08fe06f40c081651b8a1574a10813b00b2016a064c4cb098e18f481184c924225012057c5630da2006c07b409f8c8a027ca6480ae816f30fc62f86eb0bb502be26484c7015e027c17d82f9016d02be265809f01fa0bec06481ab015e0be411180550e8a0562057c09f05f2000c23f815b095217dc057415b8996027c06484c5087e056c07e82f900061a7ca2782ab1d6a09141a185470fca1042122c69f098a0be43208673000611fc32c82330fca212205bc245099604ec779409f85360be417d809f013600cc320813909e20eac001861d016d0a7e4048cd0813f0be414d8003094a18e404f8d21076621fc2ca409f80060a6c26584c905f20bec2d786450ce60bac31c829f04460bec32080030272035c1a18755013d0a7e17c8e1685370be4001805d05950916001847f0bfa02cc0ae8059289d03f626284cb03c5022675a80fd0111063621f81e30686011486490a51e4e43347e58245084e29ea0adcc7d008e2d8414f8bf2805b131c2648019005a132c90884c503c63c1432c819106860634864854721a242942b58258805b05940178019004e00b4001865901520a6c36484cb09920d0c0c8815b07e50a6e01694cb0bfa08ca14cc3451ff9074e054802f0032009c01686570aee1b220c8c16505f600b4339819110c902a605482d2831b122c17d8725014a1692054c1d305f600b4013802f0916006426a80a9031a195c05281bd021d04be097804082b30d0c0ac425d8ab60e5a092cb5d18de04941a34107905e402204fc01f0142027c04e81070a0e455a123cd7d1afe1a92121c731156507e612685c72166161485b4141877e0f1402b8140837307e4144417da66a00f20abc15702fa42ac12890b482fb091c12190c482af428c850824b214d04be2c6803c81f7133c034c069136a26ec4dc8037011600f2034c9bb001201a49c389ba80d317944dc403780124bdc2f38037087e04bc4d64037a5ee179400489550ff21c9c01b89b52832271a01bc0091a5247ac030865d0a62046c03480fb1a4210b44d489b7024e471c2ab8601006e090c1824069801234a48f586750a6201a4105815680d30184925806882af0b64276412f80c2082c92540fb80c2002433a8af70545036609a8213060a055c1a58752808f011c4ec40678ca605f472f868905b6082c391825d0549011e0978655008e03ec2fb80d904b2193c2f280670c7a06e2033c0670bfe03ec2fb812f01b218044eb8f1b0cd209642f2864f008e195491185a902a606e61e6880913a5054e34292512301036602380fb00e217dc03385ff025e1adc32a88292686184c30089d71e3603649a485592456086c14d864b06720e1c2ca832d062503ee03385ff025e1adc414815304b217cc0dc404780ce17fc09786b710521a84001897b0bd20a6412c864f0c02275c334861305b604144de86f1274a4ab43f582c7008e190c07d92cd13390a6600186a100ce17fc09786b7105206e6309860113ae1bc49d292ad0cd21564023406780ce26f44d5835904b21794327877e82a7193c08d89bd037225ea033c12f0236019c4bd85e90992054c03089cf0d4e083c18e922080cf04bc9a185f30c42022c41482991e360364734833904160e6403081e3205a06b403389ce8533275c33189bd27b226aa113c5e525ed04be4ed89bd001225541bf89aa825304bc113411b823625b40948961023625b4327877f06b2257a094c5e512e1046e045812909a617cc31080c1023639a42bc855b0fe2096a08dc96b0252134c060866b0532259c40c83990572190c2ad85590aee25bc3f88971057612543ce91772632146c28e84c312d2122408d83fd0616259215dc3990532259c31381e500c10ae62f9857b04160a644b3902d00c1) (q (ReplayFast.packedGroup 6 0x45bc1f5806f24820882037c441083611a404c80c0807311342248079007209e404b8274807312e4760400180f21114224844d088209e4000907920e60fc41c7806f237612b4003864b1b6e09e49a486a31f82087c8284001800209e428d833d088a1834832907704aa02c2000c449000200e43069062807309e405740019126146c1f884ad0002152c08184350c12470c2e98504800301e400085a30b3e1604822803900f209e40648d9320720204066903a8103030c13c919724d61b6404083eb208202e47d9860d04fa40f2064c24d04aa183482940018b32167c1c780a104f200046d08fed023252642568541019a18ba000c38f07e20324145860d1fd6035400080f9086e1f0a06ac27904fa0a147f485151fcd032625685990b3e0e3c05082792932032432c81190a8218340c180cd85a251e2064c2792932063c1f8838f01924a84a7e80d5019a0b449d5827081ab1e546c140cd8c1a060a064c433291d02ee25c80ba816302c47df80b920da0fc483b83eb018102c613c828504fa413c28a905e815f02bc82e8515000e41341428fbc815f09e413e827b1f7a4134029c05500a5029613c85892176437c861827d1d3610dc7e7409fa81e047433c80ca813311242268441287a4e9404c824d274e415c25c9124813341ec25c916e812f081c102940e812b19bc76140939eaa3e342c98f928123144416f40898e7e28ca037c445089241e46a1907280cb01944e5402188460082036c34300d90196034897300c20d64178830f12fe0d0c032806113e201b4365808b140a1794500406d827e078c14c4065802e13141b483410ef1015e5b580ad156501260248023056e1fbc38b8bcc809f082c3a64049809e019402b806d006a1324024406d9252025404c809309fe1ebc3868ccf0081019604a80930366012402b806500de022c036406f812a026449984ff098a248a036c09501322e8449584ff09b62462032c049012a024c3d7870d0e46022c0328ba1036a136c2748e9080cb025404b88f3069e2362027c057179a013c38a405b8c9e19ea02bc095012e015c46c88f300ca0d3a02bc06500ae025404b8881069e221202bc065009202540498c7900ae233c2f28d3f00b5015e024806518f222e40488099012e2f3402b871b0dde179c3768775117e1784730889b0bf2229a032c7650dde2f3202dc4c91185015e04c8097179a1c6c38686ed00ad01265e6871525c2012202bc5df0c2e1a22029c437017901460ec85d6809f025404b92e1009e23a41a788c8809f1e9c04a809919e5012646e8c791141010e0be8040804303f400b833b0042131c00b8deb0086012412c8051004617ac3144049898e4d5486484c5089e11d407f8f2707d64342021c0490042131c00b800304f2010c86584c50f86041491280ff0bee42fc15690c71e4e0ad402c845b219205d48684043a19a01247e58021098e005c001827900a6013c02191a080a737bc001832e809f4ecc3f2836f218e07cc1e586591e4e013c25390c90a8e109c028c02318d1013e6f78611217e434415a83e904aa2bd2010c049098e005c23f84c50996078c1a08ffd1f960084866804f00a2143c1604051802e131c26284cb0682078c7fe80491f960084866804f27661ba2027c34103c6532c864842700460afc4f24021802e131c98683ff098a132c1a081e30a1e1704010842b07321ef42d7861900a210fc2e4932913fe27942f58230809309b400b819d098a131c00b84cb01e6078c35e804900461dda024c54701f21f0a019d359055900be1b48798805b21bc0b988b6802f131c265865908fe19cc04f800d005a005c264802f00da077c1a4402f89e21b4200bc4cb005a0034264809f08fe00bc6e280170066131402e8059009e057433994390686078c1aa949b0972151c0a5927f0d2e016a019c47f0cb200bc00686730f8e00b200bc47f0ce6003401684cb005e027c32c8dc500661d142cd8049046e07f4111801700aa144c26581e309920d0c287809f0ce6014c33e8329246e536480f4053896a112c2488d12806700bc32c8673005a11fc0fe800d264a088a017c4cb005a0034339847f0c7a1a3c019802f0c0e0194a7084a8805f00b4265847f0d1e00340ef80a5005e538418f94df095100be01684cb08fe1a3c019809f001a014c01781df00621a1431e868d0ce6000c2d8929b22e228d415484c5095210e4302805f0cf9014e23f805700ca131402940658d0a18f433980d51b320294303831f064603aa02bc68f0c7a19cc23f84c50952014ca70860680a71a14339942527423b7c8fd867d03be017a019c0790d1e1a14265802d060e11fc1e583dd07be470ca128033098a12a476f92ed097218d40ef92890746149c05284f706e20c7c222810d01d20f6423e82970342247420492d5251500ce23f802d0d1e4c9400683c3284a1a148e184cb03be029418f843d01d100b626584c70bee0034264803324fe13140168ef303c610fc366829f06864324868856b214900b625080030556014c04f800d099219cc23f865900ca0ab475a805700de1a2c01684fa80df501435240658006003432c80651d6a10e403786a5014a11f418f808c80df014c0068057013e11fc32c868b1abe10f41e1406580a6196403280030c21019636a863d249218349f2405b8efe1aec93c8c5680a700cc006809f0ce6) (ReplayFast.packedGroup 6 0x1f9424e80bf0d21012613b823b093a03fc3d0402d8bf600b2022c41f16a22dac59f835925a100be00482b704821fbc10591eb0d5600bc20f85e716621da45a1402f8012163418286c50bce02ea016cdfb02be00ae1ac800300cd009e24492410a1500569a185fb002a0da419d823d008a008c144802d00062d3c03f914b00fa161c8a6917108be13ac15291370416092c09b40158676008c00893430bf6195c2ac9349270619bca398015045a082c1b48b4f005e537c8a4914b27ee007c21783130916048408b82ed1b62142c84a901b0996451c27a815f0e9e2e02008d3430bf6195c008802701ae038c07281d703b214b4922808d005601240118b4f067608e4022914b00fa1564116831280fb19e414485872299012632b8749038e156411d402b8d6e19ac72584ab064a06f43c940278022022c013855928e614bc3428080804f00449a185fb0106009c884855b00064d0c2fd802b00460da408481db0676506c03f402b802e17ec0019343004e15f424f944f021210f4a364027800600449a185fb0416086c0418049004e00ac04d8103012e1d540e38022809300442fd93430106012403e9249284e071a041c6b70cd614fc0a484b5064a0cd492980a30c25012610d820b0006004428d9343011617ec32b807d0106507c1e8814904760cfc34580d301ce196c1548351093a14bc35e843708d2190c2ad80491516066c04a809d02fe1ec204ec2910349020e045807d0416000c008851b0bf6071c1aa83af162e494c05187551dbe127433386bd06e610dc23487f11bd21c4c0cd8083012b0adc3f787f723d61bfc299812e81070a240d28153049203440618593060501f69a1802306d208f419d8083169e0a24022807f06e6452c331845d07c201f42c3814509d60732008c0030021020e01180f8802317ec322822d2992191c9a1808b00220274013802b0142035c06d82fd0a5e005c5458189078100462fd86450af6082c11694c905da146c045801109ae02ac19d830d002e16543a3831b229e1efc92086b5012a047c24e82db05ce02dc275860b08ca020a05bd14f0a3614ac230808381060a2405b912703160d840fd40ab8022135c2fd8645045a53242bd86412686022c26a80ab05fa033c09c814302c61ad407a832b03b2494c08240f587a206640a8852101e902ae17d802306d212c4134823d00fd00460ad8343005e048c00880bf022e04740118369169e02ac032402f8686022c0f1809f004600ba0adc5fb0c8a08b4a64863b0c82022c35b937b09a614fc19c85950e8e0c6c37082670525054e144906b152904ee3f891fa826f290c51991e914c5047e17485d08233179c97f40fd987e179c62f40f98512082c780833b008a03e407e8ba517820fb45e941038512237c4ab88a3020623e2087c66316a22cfc10b93d88107020c34b4105962e064a041c2b70fde1d848f582ff083e020c5a686010b9e4fe459d41038cc6086207ec22b05de298ca2d8a5481f32cac1158a328027070c00940f794f6179c5504083800a1b5c020851d168e020c59a40f38f9220fa075c6b7034d03a62a6846281ab03ac62580d5188e03a41058b4514b216ec9258bd881d303a401a80f30a3a310428d80eb1896035407b8023188a19cc12082d90a2236b44058e6a81ef035462480eb189619343eb8c4681e703ac62580d5188e29642dd85010dad03ae52c80f7188a03ac07940f78be6296407480d5188e140426984d71852270431085bd00f63e4ca01867903ce3cca079c0d5188e03cc2db8a5881e74a6462440e994b2022c62280e901d7084c5a240e9899e312c0758ba9056e1fbc3e2808b188a035462385b301d103ae2678c4b0116311406a8c47059e2d12074d1c5189103566248b4517b203a4625800925ee492c2f2820b01a903a65a28f1b11ce2f640748ad501d6397c2f385e5186e311406793492706074c19240eb968a082c9c1853881d317a472f820b042a03569c18c4481a300242de8288819b1bc430940c981a24e949f940c3a23a12647aa40bb822a2fd205ac64d0d5501262ce87f080270124009403b809200ea007c049001d02c602486f6815f012439940a580924ada04fc01709d9025e8ce823a810f16041e583070a4e054ca12808707b20c8420483a30566025c1b888871c2607ac0f894570809025e0e88e128103121c0de407985860e74390406fa68617cc91f917105ce184a02ac21314b5014e9528ca680734a94655403182620c02003c00705020a1472640079c2209f470a4001800200e430684bb0892111401884b904f2014c0fa800700aa01e403784af047d01be03c8449088a00c425c805304f207d4003805500de16b404f406f8a3611242228031072a073c25c8053030a01bc3c580a480df112422284b90a96029202acd591cb209f4737405384f244e40298515000e1ae487b4053a27209e4897842104f6014c87b4031897244fc0188019023a047c25d8eb700f209e43248589226609f405a8fe2806312e489f803100f212e489f8eb7095e12ec037913304fa09ec7f190fd013601542b8406f897201bc86f4031806201e425c8279095e12ec04087e12265020600e8eb704f209f413d8fe321fa02e412e87ac80df07242ea4039800212e4000803904f2146c22684490176001c7f2913504fa0a048a1844d089243fc32591610c1e)))) (q (q (ReplayFast.packedGroup 6 0x3a000c0f100c63a9475e8e9710e6071415a86dd02ea000405240938642044c1884091a972379a047cded0e02150c1f88025010e148c2a183f1010e00fc34d86570d3a1a4c32c86991b42399c7418855070e0efc98f8d4f0a4a108c70c8247049e0a140b64087810e150c68883f1010633f2043c70119f901fe03f8d2a80bb00fc32b869d0d3207dc02e4007807e001c6a58d4104f6351a041c6550cb2152c8d64081807e03c40768d4a80bb08cc10f403380ba00fc32b869d0cb21a6410f84f1114a0f1c21e803280e701cc132807f80fe406468f407f87ca0fa468d40798caa011c73f405b8f1202c2023c023169d00fe023803f02c2195419d8657043e386414181af27be0d6c73f40478c5618cc32a804705920b1ca1c4047807e476c32b821f05b619546ed87c1256a0a0a012c025099e011c2648024808f016c01a802500fe010403c808104b24f4c02381311906179497f405b8102016c0418c6b0a3a096432884f918e1020e040825900b6020c7e98c7a8107020c03c807f004a4f4c15380468107020412c805b0ca22d5c048929c80f3021c02384d70049016e03f8025012a0cdc02d801d04b2087c108808280b7009403f8095066e0304342805b0caa007435b825900061a940478195027e10ec2888eed20120efc0a5825320021e5c03c40878182021c6408b5d18de30c40988e6d00621c143b887b902e20de41bb853504aa1ab40494095804a00740438259012a2d746378c310ada1dc4a0c8bee812b3c6c012407f804a042c0438bbb1862020412c8b5d01820bbc1ad807e8123179420f40878cc6009400e82590f6603042db80910126107c2f2808681270094060801d04b2084c39a8c33247a2fc2048c025003a096406085810c0251a420f8bf1042651d2043c7ab2429020e0f1813f08763fd2040c01d0049016e012869f0d1a1a849e1801d04b217dc0408b4116a62a9c02d80ad0e3a398c06040818d421a7c34680250102021c041869f0d1a009435093c315be08542f1814f0f2e318409684e3008d021e04182110ca6178c3538e5f23aa0bfc31286af010e0a3c0418ac2810f0e8404180c1004a132457082dd01a9020e35080250d1a1a7ca7d4081a6f60962012c0250106020409e4083804a021c04182590c9a024415b87ef0fda47ac35585290cba024c2f48aa7254a2b841db851708ee031c561409384b2107c57592a5018231c41078f251a4102460118024810f020c12c8015010e0236265809e810f009415b87f90e4e021c5a09419165d021e01282b70fde47ac13994910519020e01280818c9a008c15b87ef267a1a9c06e85e5083e15b400b8c7080ff084c3a7402597e6009463e8b610e5230d2012cb61186a009457680c1041e0b741b08bf2804b2d840128c6917e6194c64785e70d120dac61a402580fe0bdc5b08c8f04b2179400b8c73004a2fca03fc90d0d0a033c24781b9037a0bec00a407d856e12143f74075806a524401e406f8202010202fc12d00810126212812e804f4c7c0a0401d804e1adc2f980eb04c6134c3108049003a038c066805f0cf10076024801d01d6009c2f982950116195c03a8511081a17e42e6855d0105012607586b709a6009c2f98295011603240248075255a1a141178c9900dd01d600e808b231d01be35b808b0be611d43639430803b009c03786b7011617cc956943d01d6098c336891f052a134c310801d00fa01fc3f891fb010217c436383bb00ea096c060407581d61adc2f980270cda134c00e806f255a098c48f82950c4250f403e807f0fe2020404584c90fce033415786431a320c840a393a524ca19d42b28087008e049440f809101260264046806300ea02ba049c4c1012502460e280e921b102363e981f90541021e07586b70be6009c33684d3003a01bc9568263123e0a54310943d00fa01fc3f891fb010217c404586c707764e94932817e810301bc01392ad0be61adc07582630cda134c310801d287a247c14a807d1c76195ca07833505921bc203fc6570ab216b404381dc80fb195c191833f091a0c7c20594250e9101be26985f3004e135c14a86b71002184c0458657210219fc075804908da017c101806f0af2190c31e8679047e079c079817f018101be0bc84550cae10cc1dd875d23f6507433c860b0be2032c1b1405f804e17cc14a86571cd24e0c2ac80b908660eec10e832d03ba08d2024c0270be6012473493830992486a024c5f30d6e184c22a808b0fca182a00ec01d243a51bc1b9946c804f132402f86370d6e14fc9a1808b032a009c00884d7027e0ce41d8804904360fbc08385f0804f022c02f863d0992009c28c85fb000634e2013c5fb0d6e000c02f863d0cae024403792c90c6e14fc17385590c860044013880b24be12f4192405f81d6022c48f833703c613242fd857b027e5324116934303a6017c1f78107019d017e2fd94c90d6e4864116865709a619ac1c58d3723921efc72583390022130c9f8805f019501262ac855b09a604ea022c675005b00b400a864d002e00ba016c015005a1a1c0228017009100b600a85fb0006005c8a780450d1200b45f18c0b026a06dc0cb404981ee03f403e82f106b201249c1820b0e9d01f661385e717fd0126144866306b2012416d934d206a1dc42d08067a3d65242024c003268617ec08280032686022c2fd804901a6) (q (ReplayFast.packedGroup 6 0x2aca011ca330013012401182b70012469c0204009806e012497b802f0046010c33a80330096013c01b92f7005e010c01982252686008c15b87f90e4e1fd436780090cea4a9406a88c506ee033c1aa801905f6007c33994391932014a019c023056e11a401980450fde47aca48837f01a901160048115158e17a46044033804a008c15b87f70e121fbc8f586751a4200cc093935b099601a2017c023056e1fbc8f5864d008a12cc5548033005d012e263808c8093022c01bc05b00124e1c035870f12aa1fbc8f5865d0086012c024805500ba52242658036809300244aa87ef23d601ac02d84c5009101ae004938700b60212031d491083d016e031805b08d610fa02dc20b08d600244aa87ef00b602d2031d27b0046002400b806e80bb012c20f94171621016e004804b0a8a492c2848c1e80ab307c2f48acc8087008c15b91a7008500ce2c6820b0065013e67287f9254a0152021c05b00460adc3f791eb00ba018c0208043007a04b42c6804f0235018e045805a80bb016c01182b70fde47ac04580750081016e0258a91145a008c15b87ef23d6293ca489335150204b426e896c806700cc1204053845230242018c068097089c0298023056e1fbc3fc804b002e15b4604805586d60352029c02300fa107a028c5030009012e01182b70ff24bdc2f285ed0aca09ac1b58ace807f316c6108b8f014e04d49998cb88037006c0598762807704a40c34001800206fa01cc0010b4900a600087fc804f11e420f401f8002190c330400f8a220012006c5c3007d001e177835b0e9d0016003808b001e001400684e9198d0036003800f000a00342748b80801b001c0078005001a13a4547400d801a084c00f800f000a001c26e84e7195a124c012401f800a0034014803a801f00140078007099e0192009c39f004900160098023004e001415b837f0052014c15b801f0fdd001600280270026045406a4027968e008c15b87f90e4e0142009c00709ba008c15b87f9000e003c4e1836b01f5003e003800f004a13640258027000e004c01c404b804e001c0458b7a804f009c01c8023056e1fe4393804b00a3506459a404b8072003c0129315025a53fc2638a7c8073003c012800709ca314c5c0812d02a900a60458006801f003c2628006801f00340b58389001e2d1c5c0865d23c61fbc3fb83b924e21c5c38481b102de06ec08680288027022c00940298666068a007c16b071200340078cad00621c14209400f8cba3394a4487ef001e007e2b68c00801f0d340074013a62a329a007c007001e001408a808b194d00362678007801a0074014801316f6007c59180071cc21dc499b84d3004a13245b6839f298d001e006803f001a004c00384c916d9001e006801d00262dec00f8b230052001c514401f801a004c35b801f04c6018200fc00d007e05ac0f18013001a28a400e826116f5004e006801f003a004c4f9811b042600e43cb85e513ed004e014812d014e00f400686530052004c025802500a23dcc5464051825a084c9dd935a8097134c0064013825a029c009403f89a6009201cc4c9071100a6179800c804f2d1c006801d189e31442f2812d00aa1e5a00fc4d7001b15bc0068c53168e4a9406a802318a20adc3f784b7002e2b5a006c00d00723052006c03f0072007c01182b70fde15bc60992a5096e30040068ac8803f008c15b87ef007e15bc3558029003e009a014c02300961794014404b80464a9400b8ca6807f2cd401cc03905e900ee66385e5199500e61dc8359014e037c09a8065099632b2019c00915ee20da014c0170071009e58387b71989007e1138b0280270074607400fa54a2f0a003c6650b860e7c1ad81111cc21dc43b987c5266e1cf424d8495025604cc311862708f615cc18a8317041a004a000c00700960002003c14d0003003c0038001007e1a6c34986990c26114c2378471004d003e014801f0c6619540e3800e805318cc315801f000212d419a8028803f007c003846f08e20004229803f0d361a4c34c84d50c26009c3d1807880531954023401f807e1a64349861305aa007c0ff8276803f000416a85ff0a3600fc32b869d0caa1a6402e82a50052007c00283090f82376a014ce2b0cae195436b87c0804f0b5c028400f867639fa003c007001e009403f86570cb2001c01480270f9e00fc6868d0104a234aa014c6570cb210f41df40278cb2195c1df8423000e1f3c676803f1a1a1a7434c8d01055a03bc15982b11a0a160c684400f89620002003c0010962001c01286570cb20efc0394007804a01cc2118001007e195c32a8659000e39bc29e843d09da35640b5800f02ee09e414280291c41003e01f8e6f049e00cc710400788d6195432c86570d321a6c369802507d213b40b58001096a00fc349846d086610f404086131cee36cc764845708863a7c15a81c1007600cc71540018002023c01f80831bce000432c8657001e023c318862b0caa0efc235806b070e4c7c21e878d003600fc34e8027010609d4003808709da05ac2118d3d1c0a09540bb400f80020094043808f001e0fac0418e04801f020c6fa4001811e021c1f880010a861c047004001807e1a64349861307ee0fc4237847107c6150c0a380930122018c07880010892003c7578e9f0fbe071415a805a801f112412a800f1d261f7c1708872801f112407881c5056a) (ReplayFast.packedGroup 6 0x18403d80330036000400f860d107d007e01e81df02ad00060158019001a018403d802f0066008c01b8b3906b20004794401b80160064015803f171600bc03085d90b5600e4205851b0a6a1eec3838e9102e10016006806100f600bc01f802b00322e2c0198017095a12c40208001035a3cc400d801f0d5a14742ff883f02f63ca4010862d001e4a84002401b807e00ac5c5803300463ccc0d68f350052007c01a801b0f4900fe00e801500f214c401f802500c201ec40081e31e6500ae00a800b00ea107c01582e2804700640058b4b083e288c00a807501aa004c73987cb0de6002c06a94c7004500b603790088057004c00340218032008410f85f702d200aa00fc02d003d00fe192801e807b097c00f40398646007a012c025003d00de18f801e806b0c6400f4033803e005c0ca402f8672007a011c00d00c1007e0118021003d00b618d803880030124000402ba9f60002013cd390001009619b8000804719ac00040218d6e000200fc53f000100262b48008803b005c020401b86b22ce2003c0070036006406a801d178e00344f5936516e1007600084d30d6e098c5b889eb027e01ec267800101aa3a5426981e3050e3bb457e800300e1006e0038001003a2a02003c001000e133c01a400d89ae0002003c0d50a62003400d873704fe2aac0038ab90002159410f86b709a6098c03a81e3214d006e000800d0d6e035400d8a11144e0a1c131803a8037003406a864f15fe4b5c51d400d801a03543278a850bca0d9c524400d80020354298864f003e003400d85e506ce134c2f2807507a62cca00dc0010d6e134c001826303c604fc03889ef268e006a00fc64f1cc24b5c3b885e501c10036000800d17921cd4590401b80f63bb200cc01d0001005e2678000802b134c0004011826200c43ee40098ace4072000c00b001201cc00080248013453c0008009002200f402282868023008c0174009a29e00fc2fb80010d4e1a248ea8009006e0c1400181b6801300fc2fb802b0003004400485ef007a0002004c009002201fc000801700b500460168009802200242f280208023022c036801926860dcc00180010036178c00a8011003e20448f5802704160aac9c183fd29b6076c2ca91fb0f520ebc0e3401f80320054008934306e6000c00d8225008e010c01980cf0b2a007c8fd81bd0fe1011e041808d0b2a007c0de80970126367a021c001026a00041788019002200541b9808b06fa37cc03483991a3a4d243f840198002022c2348019001e00842f480550086026c0338811008e1e4404b40478c02160403493191b3e146c04c858f00a1006602380190085011e000808b003201543a88052808b00dc3588088807b010c027809b014d009e2c680370609009606a808f25fd00662f48020802f04d4040400b899613240058341008e0da43bd400b804e0074013803d098a132c00b804d00b20064013803d002e0164005401983c60ef42f993490686432479381d5004a432a00bc027007a0ef423f84a900d6132c2628d21098e005c0f18019276624bca6a8158807b009c01e8d21098a132c032801703c602f4022809d010a017c2f7805710110116265803d098a078c24b403d804e19cc00b847f2506045c054803d0ab22aec3e6403da506132c0c840278992009c28b8017012249fc00480170a261aec37f803d0a76014a01ec6a723aa132c0328517007a01f404292da807b02b40228430804f132401384c5002e002423f803d264615d43dc853b008100f6093802f008601dc6fd4027802e11fc26284c909520e6404380090bda49fc01e804b264614dc3dc91a30a3601441ff8026807b0024020803d042a0bc439c8020810f132400b84c500a600243278077101101162638044806f04d401b405d80ba0822042c12d00f9015e32980571a7501b626a806c80471aac3b88022804b0f9c012407b80f6009203cc5bd004901d62e1802480df0fac01240058a160012035c50f000901a6243800480c71a14002401b8436006a00fc63f003d005600e801480bb15940f4403f80de01cc000803f24fe0d9a01fc001011600fc039914f06ce01ba011d3510045000604280210bd2179c2f2802f00fa002411280150002033c04f848f05f6326404b4001800a01bc039800106d61eba000c06f06a600842f485e70bca00bc03e8009044a000401f8041033e01aa016c02d0129016e03e828700e9012e2ba800880931adc1318800808b0e740124021808a0124010808b007f012c00a4021804201e40248045098a00fc00b805a804301240108044809301a40248045083e0a1c09684cb00c900fe0348111007e021a022c05d00d20114a0c877123d6018a01fc0690222146c6d6804503360f52004c009007d009e004802680db0024036409f8012043a02bc00900ad027600482428113002404440658012019204dc0090e75026600483d6812f0024144409580121b32049c0090b4101de004807681230024062408f8012057a046c0092829021e00491d2810b002445140838012249a040c009192501fe0048af880fb00245b540798012328a03ac009187d01ce0048b5080df002459f406b80122dda034c00918bd01760048cbe80b700245e9405580122c02029c009161d013e0048adc8093002458c40458012309a021c00915a100de0048c0a8067002446f402f8012))) (q (ReplayFast.packedGroup 3 0x4fc00480070002078c00789fb000a2a42007c1352012152420c806f10023bb2001c00b0012001c000801b002e000ca5291eb0ee23982001c001026a4bfc2fa8bcf053a10040018063001e009a004c00b000e00cc0008013003a007c09a8009254d007e1718001026a0794177801f004a290200fc00b027e402200dc00b0002035400d801f002a0076009801c803f006c000800b01aa29842f2930a803b01d406c401b803600344e3401b803611ac0058c5501aa0004018826e8037002c62c80d5000204c408c8c3c800b01ec0084001802e002c0208001001a289c00a8019145a004c01d92be8003005400e8005001a) (q (ReplayFast.packedGroup 1 0x1c09a81a920010016005800d027e3a440018007000a002c006813f1d22000c1df803320010016005800100ba0044019802c800711ac0058003004a) (ReplayFast.packedGroup 0 0x5400c800d0016001400183bf000204fc00380130016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36682 : (runProg 6 (evenMask 217) (s36682,get4 s36682 0) p36682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h46 h63 h64 h78 h84 h90 h93 h96 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36682 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R Z7074 u16 16),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4892,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,(R Z5543 u93 93),Z1873,Z1873⟩,⟨(R u63 Z2836 63),(R Z6338 u16 16),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z164,(R (R Z4259 u90 90) u93 93),(R Z7295 u16 16),Z164⟩,⟨Z1082,(R Z5151 u84 84),Z1082,Z1082⟩,⟨(R u121 Z2115 121),Z5688,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3116 108),(R Z6536 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z368 71),Z4486,(R Z7568 u28 28),(R u71 Z368 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5275,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,Z5974,Z2336,Z2336⟩,⟨Z3428,(R Z6749 u16 16),Z3428,Z3428⟩⟩,⟨⟨Z580,(R Z4784 u90 90),Z580,Z580⟩,⟨(R u1 Z1672 1),(R Z5395 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6134,Z2613,Z2613⟩,⟨Z3644,(R Z6854 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3994 u93 93),(R (R Z7135 u28 28) u116 116),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1923 u117 117),(R Z5575 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2941 57),Z6374,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4307 u90 90),(R Z7398 u16 16),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R (R Z5188 u84 84) u117 117),Z1121,Z1121⟩,⟨(R u108 Z2173 108),(R Z5743 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3208 126),(R Z6596 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4572,Z7615,(R u65 Z430 65)⟩,⟨Z1373,(R Z5317 u90 90),Z1373,Z1373⟩,⟨(R u63 Z2417 63),Z6004,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3491,(R Z6779 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z615,Z4803,Z615,Z615⟩,⟨Z1729,(R Z5426 u93 93),Z1729,Z1729⟩,⟨Z2657,(R Z6194 u28 28),Z2657,Z2657⟩,⟨Z3710,Z6890,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4121 u84 84),(R Z7194 u16 16),(R u1 Z41 1)⟩,⟨Z969,(R (R Z5098 u84 84) u117 117),Z969,Z969⟩,⟨Z1977,(R Z5609 u96 96),Z1977,Z1977⟩,⟨(R u121 Z2960 121),Z6428,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4380 u93 93),(R Z7436 u16 16),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z5220,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2233 107),Z5818,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3320,Z6650,Z3320,Z3320⟩⟩,⟨⟨(R Z490 u90 90),Z4668,(R Z7716 u116 116),(R Z490 u90 90)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5340 u90 90) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u104 Z2489 104),Z6046,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3534,Z6799,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),(R Z4828 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,Z5462,Z1760,Z1760⟩,⟨Z2681,Z6240,Z2681,Z2681⟩,⟨Z3764,Z6916,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,(R Z4160 u84 84),Z7237,Z88⟩,⟨Z1032,(R (R (R Z5123 u84 84) u96 96) u117 117),Z1032,Z1032⟩,⟨(R u71 Z2023 71),Z5653,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z6484,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4422 u96 96),(R (R Z7472 u16 16) u116 116),(R u71 Z329 71)⟩,⟨Z1203,Z5248,Z1203,Z1203⟩,⟨(R u108 Z2283 108),(R Z5894 u16 16),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3357,(R Z6721 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4755 u84 84) u96 96),Z7802,(R u107 Z526 107)⟩,⟨(R u63 Z1566 63),(R Z5361 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2548 121),Z6090,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z6823,Z3591,Z3591⟩⟩,⟨⟨(R Z806 u78 78),Z4854,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1814,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1814,Z1814⟩,⟨(R Z2745 u61 61),(R Z6300 u16 16),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3824,(R (R Z6999 u28 28) u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R (R Z7080 u16 16) u116 116),(R u1 Z13 1)⟩,⟨Z859,(R (R Z5059 u84 84) u93 93),Z859,Z859⟩,⟨Z1885,(R (R Z5547 u93 93) u117 117),Z1885,Z1885⟩,⟨(R u120 Z2858 120),(R Z6346 u16 16),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z189,(R Z4266 u90 90),(R Z7300 u16 16),Z189⟩,⟨Z1092,(R Z5165 u84 84),Z1092,Z1092⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5696,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6548 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4498 u117 117),(R Z7586 u116 116),(R u1 Z389 1)⟩,⟨Z1352,Z5290,Z1352,Z1352⟩,⟨Z2346,Z5982,Z2346,Z2346⟩,⟨Z3437,Z6756,Z3437,Z3437⟩⟩,⟨⟨(R u108 Z585 108),(R Z4788 u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u65 Z1692 65),(R Z5401 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2622,Z6146,Z2622,Z2622⟩,⟨Z3651,Z6863,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4004,(R Z7150 u116 116),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5080 u84 84) u90 90),Z917,Z917⟩,⟨Z1934,(R Z5588 u96 96),Z1934,Z1934⟩,⟨(R (R u57 Z2948 57) u61 61),Z6392,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4316 u93 93),(R Z7411 u16 16),(R u14 Z262 14)⟩,⟨Z1126,(R Z5197 u90 90),Z1126,Z1126⟩,⟨Z2187,Z5763,Z2187,Z2187⟩,⟨(R u63 Z3229 63),Z6608,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u14 Z446 14),Z4623,Z7622,(R u14 Z446 14)⟩,⟨Z1384,(R (R Z5323 u90 90) u117 117),Z1384,Z1384⟩,⟨(R u107 Z2434 107),Z6020,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3503,(R Z6784 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4813 u93 93) u96 96),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1741,(R Z5433 u96 96),Z1741,Z1741⟩,⟨(R Z2661 u116 116),Z6202,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3735,Z6894,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4126 u84 84) u90 90),Z7204,(R u1 Z45 1)⟩,⟨Z976,(R (R Z5105 u84 84) u93 93),Z976,Z976⟩,⟨(R u7 Z1995 7),(R (R Z5613 u96 96) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2964 121),Z6446,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4391 u93 93),(R (R Z7445 u16 16) u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z5227 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5828 u117 117),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3325,(R Z6666 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z496,Z4688,(R Z7738 u28 28),Z496⟩,⟨Z1464,(R (R Z5345 u90 90) u96 96),Z1464,Z1464⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6056,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3550,Z6806,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4834 u96 96) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1764,(R Z5469 u117 117),Z1764,Z1764⟩,⟨(R Z2691 u56 56),(R Z6254 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3780,(R Z6935 u16 16),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4172 u84 84),(R (R Z7255 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R Z5130 u84 84),Z1046,Z1046⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5661,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z3046 121),(R Z6496 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4439 u96 96),(R Z7499 u116 116),(R u71 Z333 71)⟩,⟨(R u120 Z1224 120),Z5253,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2287 108),Z5942,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3375,Z6728,Z3375,Z3375⟩⟩,⟨⟨Z540,(R Z4760 u84 84),Z7822,Z540⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5369 u90 90) u117 117),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2573,Z6098,Z2573,Z2573⟩,⟨Z3610,Z6832,Z3610,Z3610⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4861,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1828,(R Z5524 u93 93),Z1828,Z1828⟩,⟨(R u62 Z2781 62),(R Z6308 u16 16),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3835,Z7041,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,Z7100,(R u1 Z17 1)⟩,⟨Z877,(R Z5063 u84 84),Z877,Z877⟩,⟨Z1895,(R Z5561 u93 93),Z1895,Z1895⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6354,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨Z194,(R Z4276 u90 90),(R Z7322 u28 28),Z194⟩,⟨Z1103,(R Z5172 u84 84),Z1103,Z1103⟩,⟨Z2136,(R Z5713 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3199 126),(R Z6568 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4536,(R Z7591 u28 28),(R u1 Z405 1)⟩,⟨Z1361,(R Z5299 u117 117),Z1361,Z1361⟩,⟨(R u126 Z2382 126),(R Z5990 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,Z6765,Z3446,Z3446⟩⟩,⟨⟨Z589,(R Z4793 u90 90),Z589,Z589⟩,⟨(R u65 Z1700 65),(R Z5410 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2631,Z6172,Z2631,Z2631⟩,⟨Z3666,Z6871,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4020,(R Z7170 u116 116),(R u65 Z33 65)⟩,⟨Z942,(R (R (R Z5084 u84 84) u90 90) u117 117),Z942,Z942⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5593 u96 96),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 Z2952 121),Z6404,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z285,Z4340,(R Z7415 u16 16),Z285⟩,⟨(R u7 Z1132 7),(R (R Z5204 u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5769,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6624 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z456,Z4632,(R (R Z7650 u28 28) u116 116),Z456⟩,⟨Z1391,(R (R Z5329 u90 90) u93 93),Z1391,Z1391⟩,⟨Z2454,Z6028,Z2454,Z2454⟩,⟨Z3512,(R Z6790 u16 16),Z3512,Z3512⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R Z4818 u93 93),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1750,(R (R Z5439 u96 96) u117 117),Z1750,Z1750⟩,⟨Z2665,Z6224,Z2665,Z2665⟩,⟨Z3754,Z6900,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4136 u84 84) u93 93),Z7214,(R u65 Z65 65)⟩,⟨Z983,(R (R Z5110 u84 84) u93 93),Z983,Z983⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5628 u96 96) u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6456 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4400 u93 93),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R Z5233 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5841,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3333,(R Z6704 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R Z516 u43 43),Z4703,(R (R Z7746 u28 28) u116 116),(R Z516 u43 43)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5350 u90 90) u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,(R Z6064 u28 28),Z2507,Z2507⟩,⟨Z3568,Z6811,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),Z4841,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R Z5495 u117 117),Z1788,Z1788⟩,⟨Z2726,Z6268,Z2726,Z2726⟩,⟨Z3789,(R Z6940 u16 16),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4196,Z7275,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5136 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z5668 u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z3059 121),Z6508,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4452 u96 96),Z7515,(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),Z5260,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2306,Z5958,Z2306,Z2306⟩,⟨Z3385,Z6737,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4764 u84 84) u117 117),(R Z7842 u116 116),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5376 u90 90),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2582,Z6108,Z2582,Z2582⟩,⟨Z3615,(R Z6841 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),Z4866,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5528 u93 93) u117 117),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2795 u56 56),(R Z6314 u16 16),(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z3860,(R Z7053 u16 16),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3980 u84 84),(R Z7126 u116 116),(R u65 Z21 65)⟩,⟨Z897,(R Z5068 u84 84),Z897,Z897⟩,⟨Z1919,(R Z5567 u93 93),Z1919,Z1919⟩,⟨(R u57 Z2936 57),(R Z6362 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4292 u90 90),(R (R Z7360 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1113,(R (R Z5179 u84 84) u117 117),Z1113,Z1113⟩,⟨(R Z2161 u46 46),(R Z5734 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3204 126),Z6576,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4567,Z7598,(R u65 Z422 65)⟩,⟨Z1368,(R Z5308 u117 117),Z1368,Z1368⟩,⟨(R Z2396 u78 78),Z5996,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3454,Z6770,Z3454,Z3454⟩⟩,⟨⟨Z593,(R Z4799 u93 93),Z593,Z593⟩,⟨Z1712,(R Z5421 u93 93),Z1712,Z1712⟩,⟨Z2651,Z6180,Z2651,Z2651⟩,⟨Z3675,(R Z6886 u16 16),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4032,(R Z7189 u16 16),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z5090 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,(R Z5600 u96 96),Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z6416,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z296,(R (R Z4371 u93 93) u96 96),(R (R Z7424 u16 16) u28 28),Z296⟩,⟨(R u7 Z1141 7),Z5212,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5777,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6632,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z481,Z4650,(R Z7690 u28 28),Z481⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5334 u90 90) u93 93),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64),Z6040,(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2479 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3522,Z6794,Z3522,Z3522⟩⟩,⟨⟨Z705,(R (R Z4822 u93 93) u117 117),Z705,Z705⟩,⟨Z1756,Z5448,Z1756,Z1756⟩,⟨Z2674,Z6232,Z2674,Z2674⟩,⟨Z3759,Z6906,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4144 u84 84),Z7227,(R u65 Z69 65)⟩,⟨(R Z994 u28 28),(R (R Z5117 u84 84) u96 96),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u71 Z2018 71),(R (R Z5639 u96 96) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6466,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4407 u93 93) u117 117),(R Z7460 u16 16),(R u71 Z325 71)⟩,⟨Z1177,(R Z5241 u96 96),Z1177,Z1177⟩,⟨(R u108 Z2279 108),(R Z5858 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3351,Z6713,Z3351,Z3351⟩⟩,⟨⟨Z520,(R Z4751 u84 84),(R (R Z7768 u28 28) u116 116),Z520⟩,⟨(R u63 Z1557 63),(R Z5356 u90 90),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2535 121),Z6074,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z6818,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z751 71),(R Z4845 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1792,(R (R Z5511 u93 93) u96 96),Z1792,Z1792⟩,⟨Z2738,Z6292,Z2738,Z2738⟩,⟨Z3806,(R Z6972 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z160,Z4232,Z7282,Z160⟩,⟨Z1076,(R (R Z5144 u84 84) u117 117),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z5682,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6528 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4464 u96 96),(R (R Z7529 u28 28) u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1276 121),Z5266,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5968,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3422,Z6742,Z3422,Z3422⟩⟩,⟨⟨(R u108 Z576 108),(R Z4771 u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5390 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u116 116),Z6124,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3620,Z6848,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),Z4881,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1857 104),(R Z5535 u93 93),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 Z2815 126),(R Z6322 u16 16),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3864,(R Z7070 u16 16),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R Z7075 u16 16),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4896,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1874,(R Z5544 u93 93),Z1874,Z1874⟩,⟨(R u63 Z2839 63),(R Z6340 u16 16),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z165,(R (R Z4260 u90 90) u93 93),(R Z7296 u16 16),Z165⟩,⟨Z1086,(R Z5152 u84 84),Z1086,Z1086⟩,⟨(R u121 Z2117 121),(R Z5689 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3119 u116 116),(R Z6538 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4490,(R Z7578 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1312 u28 28),Z5286,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2342,Z5976,Z2342,Z2342⟩,⟨Z3430,Z6752,Z3430,Z3430⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4785 u90 90) u93 93),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u1 Z1677 1),(R Z5397 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2617,Z6136,Z2617,Z2617⟩,⟨Z3645,Z6855,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3996 u93 93),(R Z7136 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5075 u84 84) u90 90) u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R (R Z5577 u93 93) u117 117),Z1924,Z1924⟩,⟨(R u57 Z2945 57),Z6378,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,(R Z4308 u90 90),(R Z7400 u16 16),Z247⟩,⟨Z1123,(R Z5193 u90 90),Z1123,Z1123⟩,⟨(R u108 Z2175 108),(R Z5748 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3209 126),Z6600,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4575 u117 117),(R Z7616 u116 116),(R u65 Z431 65)⟩,⟨Z1375,(R Z5319 u90 90),Z1375,Z1375⟩,⟨(R Z2423 u43 43),Z6006,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3498,(R Z6780 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z625,Z4807,Z625,Z625⟩,⟨Z1734,(R (R Z5427 u93 93) u117 117),Z1734,Z1734⟩,⟨Z2658,(R Z6196 u28 28),Z2658,Z2658⟩,⟨Z3713,(R Z6891 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4122 u84 84),(R Z7195 u16 16),(R u1 Z42 1)⟩,⟨Z971,(R Z5100 u84 84),Z971,Z971⟩,⟨(R u7 Z1990 7),(R Z5610 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6440,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4383 u93 93),(R Z7437 u16 16),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R Z5223 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2241 107),Z5821,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3321,Z6652,Z3321,Z3321⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4674,Z7717,(R (R Z491 u78 78) u90 90)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5341 u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6048,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3545,Z6800,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),(R Z4830 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1761,Z5465,Z1761,Z1761⟩,⟨Z2682,Z6244,Z2682,Z2682⟩,⟨Z3775,(R Z6932 u16 16),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4162 u84 84),Z7241,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,(R (R Z5125 u84 84) u96 96),Z1038,Z1038⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5657,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6488 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4424 u96 96),(R (R Z7488 u16 16) u116 116),(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),Z5250,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2284 108),Z5910,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3359,Z6722,Z3359,Z3359⟩⟩,⟨⟨(R u107 Z529 107),(R Z4756 u84 84),(R Z7817 u116 116),(R u107 Z529 107)⟩,⟨(R u63 Z1569 63),(R Z5363 u90 90),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2556 u117 117),Z6092,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3593,Z6826,Z3593,Z3593⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4855 u117 117),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1818,(R (R Z5519 u93 93) u96 96),Z1818,Z1818⟩,⟨Z2772,(R Z6302 u16 16),Z2772,Z2772⟩,⟨Z3825,Z7016,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,(R Z7081 u16 16),(R u1 Z14 1)⟩,⟨Z864,(R (R Z5060 u84 84) u96 96),Z864,Z864⟩,⟨Z1888,(R Z5549 u93 93),Z1888,Z1888⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6348 u16 16),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4268 u90 90),(R Z7301 u16 16),(R Z190 u84 84)⟩,⟨Z1095,(R Z5167 u84 84),Z1095,Z1095⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5698 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3195 126),(R Z6560 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R Z7588 u28 28),(R u1 Z392 1)⟩,⟨Z1355,Z5292,Z1355,Z1355⟩,⟨Z2347,Z5984,Z2347,Z2347⟩,⟨Z3439,Z6758,Z3439,Z3439⟩⟩,⟨⟨Z586,(R Z4789 u90 90),Z586,Z586⟩,⟨(R u65 Z1694 65),(R Z5403 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6158,Z2623,Z2623⟩,⟨Z3661,Z6866,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4008,Z7155,(R u65 Z30 65)⟩,⟨Z926,(R (R Z5081 u84 84) u90 90),Z926,Z926⟩,⟨Z1943,(R Z5590 u96 96),Z1943,Z1943⟩,⟨(R u121 Z2949 121),(R Z6394 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4318 u96 96),(R Z7412 u16 16),(R u14 Z265 14)⟩,⟨Z1127,(R Z5198 u90 90),Z1127,Z1127⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5764 u117 117),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u63 Z3230 63),Z6618,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u14 Z447 14),Z4627,(R Z7630 u116 116),(R u14 Z447 14)⟩,⟨Z1388,(R Z5325 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2438 107),(R Z6022 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3505,(R Z6785 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4814 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1743,(R Z5435 u96 96),Z1743,Z1743⟩,⟨(R Z2662 u116 116),Z6208,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3737,Z6895,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4128 u84 84) u90 90),(R Z7205 u28 28),(R u65 Z62 65)⟩,⟨Z977,(R (R Z5107 u84 84) u93 93),Z977,Z977⟩,⟨(R u7 Z1996 7),(R Z5615 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2965,Z6448,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z317 7),(R Z4392 u93 93),(R (R Z7446 u16 16) u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z5228 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5833 u117 117),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3326,(R Z6668 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z499,(R Z4694 u117 117),(R (R Z7739 u28 28) u116 116),Z499⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5346 u90 90) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6058,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3563,Z6807,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z739 71),(R Z4836 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,Z5481,Z1765,Z1765⟩,⟨(R Z2692 u56 56),(R Z6256 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3782,(R (R Z6936 u16 16) u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4176 u84 84) u117 117),Z7262,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,(R Z5132 u84 84),Z1047,Z1047⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5664,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6500,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z334,(R Z4440 u96 96),Z7501,Z334⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5254 u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 Z2288 108),Z5950,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3380,Z6732,Z3380,Z3380⟩⟩,⟨⟨Z546,(R Z4761 u84 84),(R Z7830 u116 116),Z546⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5371 u90 90),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2576,Z6100,Z2576,Z2576⟩,⟨Z3611,(R Z6837 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z811,Z4862,Z811,Z811⟩,⟨Z1834,(R Z5525 u93 93),Z1834,Z1834⟩,⟨(R u62 Z2789 62),(R (R Z6309 u16 16) u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3854,Z7042,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R Z7105 u116 116),(R u1 Z18 1)⟩,⟨Z879,(R Z5065 u84 84),Z879,Z879⟩,⟨Z1897,(R (R Z5562 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6356,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4284 u90 90),Z7340,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5173 u84 84),Z1105,Z1105⟩,⟨Z2145,Z5715,Z2145,Z2145⟩,⟨(R u126 Z3200 126),Z6570,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4548,(R Z7594 u28 28),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),Z5301,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2386 126),(R Z5992 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,Z6767,Z3447,Z3447⟩⟩,⟨⟨(R u108 Z590 108),(R Z4794 u90 90),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u65 Z1701 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R Z6174 u16 16),Z2632,Z2632⟩,⟨Z3668,(R Z6883 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4022,(R Z7172 u116 116),(R u65 Z34 65)⟩,⟨Z943,(R (R Z5086 u84 84) u90 90),Z943,Z943⟩,⟨(R u104 Z1951 104),(R (R Z5594 u96 96) u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2953 121),Z6408,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z292,Z4352,(R Z7416 u16 16),Z292⟩,⟨(R u7 Z1135 7),(R Z5206 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5770 u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6626,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4635 u117 117),Z7667,(R u14 Z458 14)⟩,⟨Z1392,(R (R Z5330 u90 90) u93 93),Z1392,Z1392⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6030,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3517,(R (R Z6791 u16 16) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R Z4819 u93 93),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨Z1752,(R Z5441 u96 96),Z1752,Z1752⟩,⟨Z2668,(R Z6226 u116 116),Z2668,Z2668⟩,⟨Z3755,(R Z6902 u16 16),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4138 u84 84) u96 96),Z7216,(R u65 Z66 65)⟩,⟨Z986,(R (R (R Z5111 u84 84) u93 93) u117 117),Z986,Z986⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5630 u96 96),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6460,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4403 u93 93),(R (R Z7452 u16 16) u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5236 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5845,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3337,Z6708,Z3337,Z3337⟩⟩,⟨⟨(R Z517 u43 43),Z4704,(R (R Z7752 u28 28) u116 116),(R Z517 u43 43)⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R Z5352 u90 90),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨(R u57 Z2509 57),Z6066,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,Z6812,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z746 71),Z4842,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1789 u43 43),(R Z5504 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2729,Z6272,Z2729,Z2729⟩,⟨Z3793,(R (R Z6944 u16 16) u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z141,(R Z4197 u93 93),Z7277,Z141⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5138 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5670,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6512,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4455 u96 96) u117 117),Z7516,(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),Z5261,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2308,Z5960,Z2308,Z2308⟩,⟨Z3386,(R Z6738 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z573,(R Z4766 u84 84),(R Z7852 u116 116),Z573⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5377 u90 90),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2584,(R Z6110 u16 16),Z2584,Z2584⟩,⟨Z3616,(R Z6842 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z828 1),Z4877,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1851 104),(R Z5530 u93 93),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6316 u16 16),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3861,Z7062,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3986 u90 90),(R Z7128 u28 28),(R u65 Z22 65)⟩,⟨Z909,(R (R Z5069 u84 84) u117 117),Z909,Z909⟩,⟨(R Z1920 u117 117),(R (R Z5568 u93 93) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2937 57),Z6366,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4295 u90 90),Z7364,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R Z5181 u84 84),Z1114,Z1114⟩,⟨(R (R Z2162 u44 44) u46 46),Z5736,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3205 126),Z6580,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4568,(R Z7603 u116 116),(R u65 Z424 65)⟩,⟨Z1369,(R (R Z5313 u90 90) u93 93),Z1369,Z1369⟩,⟨Z2401,Z5998,Z2401,Z2401⟩,⟨Z3455,Z6772,Z3455,Z3455⟩⟩,⟨⟨Z599,(R Z4800 u96 96),Z599,Z599⟩,⟨Z1723,(R Z5423 u93 93),Z1723,Z1723⟩,⟨Z2652,Z6184,Z2652,Z2652⟩,⟨Z3677,Z6887,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4036 u117 117),(R Z7190 u16 16),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z5092 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1961 104),(R Z5601 u96 96),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2957 121),Z6420,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4372 u93 93) u96 96),(R Z7427 u16 16),(R Z297 u78 78)⟩,⟨(R u7 Z1143 7),Z5214,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5779 u117 117),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3317,Z6644,Z3317,Z3317⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4654,(R (R Z7695 u28 28) u116 116),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5335 u90 90) u93 93),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R (R (R (R Z2480 u16 16) u40 40) u44 44) u46 46) u64 64),(R Z6041 u16 16),(R (R (R (R (R Z2480 u16 16) u40 40) u44 44) u46 46) u64 64),(R (R (R (R (R Z2480 u16 16) u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3524,Z6795,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z4824 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,Z5449,Z1757,Z1757⟩,⟨Z2675,(R Z6234 u16 16),Z2675,Z2675⟩,⟨Z3760,(R Z6907 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4148 u84 84),(R Z7228 u28 28),(R u65 Z70 65)⟩,⟨(R Z996 u28 28),(R (R Z5119 u84 84) u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2019 71),(R Z5641 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z6468,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4408 u93 93) u117 117),(R Z7461 u16 16),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5243 u96 96) u117 117),Z1182,Z1182⟩,⟨(R u108 Z2280 108),Z5874,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3352,Z6714,Z3352,Z3352⟩⟩,⟨⟨Z522,(R (R Z4752 u84 84) u90 90),Z7769,Z522⟩,⟨(R u63 Z1560 63),(R Z5357 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2541 121),Z6076,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z6819 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z754,Z4847,Z754,Z754⟩,⟨(R u107 Z1799 107),(R (R Z5513 u93 93) u96 96),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2740 u61 61),(R Z6294 u16 16),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3809,Z6979,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z161,(R Z4240 u117 117),(R Z7292 u116 116),Z161⟩,⟨Z1077,(R Z5146 u84 84),Z1077,Z1077⟩,⟨(R u57 Z2091 57),(R Z5683 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6532,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4474,(R Z7530 u28 28),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z5270,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5969 u16 16),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3424,Z6745,Z3424,Z3424⟩⟩,⟨⟨Z577,Z4772,Z577,Z577⟩,⟨Z1659,(R Z5391 u90 90),Z1659,Z1659⟩,⟨(R Z2608 u116 116),Z6128,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3632,Z6849,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z845 65),Z4883,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1859 108),(R Z5536 u93 93),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 Z2816 126),(R Z6324 u16 16),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3866,(R Z7071 u16 16),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R Z7076 u16 16),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4899 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,(R Z5545 u93 93),Z1876,Z1876⟩,⟨(R Z2848 u56 56),(R (R Z6342 u16 16) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z166,(R (R Z4263 u90 90) u96 96),(R (R Z7297 u16 16) u28 28),Z166⟩,⟨Z1088,(R (R Z5153 u84 84) u117 117),Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z5693,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6542 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4494,Z7579,(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5287,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2344,Z5978,Z2344,Z2344⟩,⟨Z3433,(R Z6754 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4786 u90 90) u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u1 Z1678 1),(R Z5398 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2619,Z6138,Z2619,Z2619⟩,⟨Z3647,Z6856,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3998 u96 96),(R Z7143 u116 116),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R (R Z5076 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1930,(R Z5579 u93 93),Z1930,Z1930⟩,⟨(R u57 Z2946 57),Z6380,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z259,(R Z4313 u93 93),(R (R Z7401 u16 16) u28 28),Z259⟩,⟨Z1124,(R (R Z5195 u90 90) u96 96),Z1124,Z1124⟩,⟨(R u108 Z2177 108),Z5761,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3210 126),Z6602,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z436,(R Z4576 u117 117),Z7617,Z436⟩,⟨Z1376,(R Z5320 u90 90),Z1376,Z1376⟩,⟨(R u107 Z2428 107),Z6008,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3500,(R Z6782 u16 16),Z3500,Z3500⟩⟩,⟨⟨Z638,Z4808,Z638,Z638⟩,⟨Z1735,(R Z5429 u93 93),Z1735,Z1735⟩,⟨Z2659,Z6198,Z2659,Z2659⟩,⟨Z3715,Z6892,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4123 u84 84),(R (R Z7200 u16 16) u116 116),(R u1 Z43 1)⟩,⟨Z973,(R (R (R Z5102 u84 84) u93 93) u96 96),Z973,Z973⟩,⟨(R u7 Z1992 7),(R Z5611 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z6442 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4384 u93 93),(R (R Z7442 u16 16) u116 116),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z5224 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5824 u117 117),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3322,Z6662,Z3322,Z3322⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4680 u117 117),(R Z7734 u28 28),(R (R Z492 u78 78) u90 90)⟩,⟨Z1459,(R (R Z5342 u90 90) u96 96),Z1459,Z1459⟩,⟨(R u108 Z2493 108),Z6052,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3546,Z6803,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),(R Z4831 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,Z5466,Z1762,Z1762⟩,⟨Z2686,Z6248,Z2686,Z2686⟩,⟨Z3776,(R Z6933 u16 16),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4168 u84 84),Z7242,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,(R Z5127 u84 84),Z1041,Z1041⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5658,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6492,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4428 u96 96),Z7490,(R u71 Z331 71)⟩,⟨(R Z1207 u56 56),Z5251,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 Z2285 108),Z5918,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3372,Z6724,Z3372,Z3372⟩⟩,⟨⟨(R u107 Z535 107),(R Z4757 u84 84),Z7820,(R u107 Z535 107)⟩,⟨Z1574,(R Z5366 u90 90),Z1574,Z1574⟩,⟨Z2560,(R Z6094 u116 116),Z2560,Z2560⟩,⟨Z3595,(R Z6829 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4857,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1821,(R Z5521 u93 93),Z1821,Z1821⟩,⟨(R u62 Z2777 62),(R Z6304 u16 16),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,Z7021,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,Z7096,(R u1 Z15 1)⟩,⟨Z868,(R Z5061 u84 84),Z868,Z868⟩,⟨Z1893,(R Z5559 u93 93),Z1893,Z1893⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6350,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4272 u90 90),(R (R Z7305 u16 16) u116 116),(R Z191 u84 84)⟩,⟨(R Z1098 u30 30),(R (R Z5168 u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),Z5700,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),(R (R Z6562 u28 28) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4508,(R Z7589 u28 28),(R u1 Z398 1)⟩,⟨Z1358,(R Z5294 u117 117),Z1358,Z1358⟩,⟨(R u126 Z2377 126),Z5986,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z6761,Z3443,Z3443⟩⟩,⟨⟨(R u108 Z587 108),(R Z4791 u90 90),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1695 65),(R (R Z5404 u90 90) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2626,Z6166,Z2626,Z2626⟩,⟨Z3663,(R Z6867 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4010,(R Z7156 u116 116),(R u65 Z31 65)⟩,⟨Z938,(R (R Z5082 u84 84) u90 90),Z938,Z938⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5591 u96 96),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2950 121),Z6398,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4320 u96 96),(R (R Z7413 u16 16) u28 28),(R u14 Z267 14)⟩,⟨Z1128,(R Z5201 u90 90),Z1128,Z1128⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5766,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u63 Z3231 63),Z6620,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u14 Z452 14),Z4628,Z7631,(R u14 Z452 14)⟩,⟨Z1389,(R (R (R Z5327 u90 90) u93 93) u96 96),Z1389,Z1389⟩,⟨(R u107 Z2440 107),(R Z6024 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3506,(R Z6786 u16 16),Z3506,Z3506⟩⟩,⟨⟨(R Z651 u93 93),(R Z4815 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1744,(R Z5437 u96 96),Z1744,Z1744⟩,⟨(R Z2663 u116 116),Z6212,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3739,Z6898,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4132 u84 84),Z7208,(R u65 Z63 65)⟩,⟨Z980,(R (R Z5108 u84 84) u93 93),Z980,Z980⟩,⟨(R u7 Z1997 7),(R Z5625 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6450,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4395 u93 93),(R (R Z7447 u16 16) u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5229 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5838,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3328,Z6670,Z3328,Z3328⟩⟩,⟨⟨Z514,(R Z4696 u117 117),(R Z7740 u28 28),Z514⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5347 u90 90) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2499 108),Z6060,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3564,(R Z6808 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z740 71),Z4838,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1768,Z5483,Z1768,Z1768⟩,⟨Z2722,Z6260,Z2722,Z2722⟩,⟨Z3783,(R Z6937 u16 16),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4182 u84 84),Z7266,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R Z5133 u84 84),Z1049,Z1049⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5666,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z3048 121),Z6504,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4448 u96 96),(R Z7512 u28 28),(R u7 Z335 7)⟩,⟨Z1235,Z5256,Z1235,Z1235⟩,⟨(R u108 Z2294 108),Z5954,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3382,(R Z6733 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z548,(R Z4762 u84 84),Z7831,Z548⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5374 u90 90),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2579,Z6102,Z2579,Z2579⟩,⟨Z3613,(R Z6839 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),Z4863,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1845 104),(R Z5526 u93 93),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u62 Z2790 62),(R (R Z6310 u16 16) u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3858,(R Z7043 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,Z7115,(R u65 Z19 65)⟩,⟨Z882,(R Z5066 u84 84),Z882,Z882⟩,⟨Z1899,(R Z5564 u93 93),Z1899,Z1899⟩,⟨(R u57 Z2933 57),Z6358,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4286 u90 90),(R Z7353 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R Z5176 u84 84),Z1107,Z1107⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5728 u117 117),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3202 126),Z6572,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4560,(R (R Z7595 u28 28) u116 116),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R Z5303 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2388 126),Z5993,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,Z6768,Z3451,Z3451⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4795 u90 90) u117 117),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u65 Z1704 65),(R (R Z5418 u93 93) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,(R Z6176 u16 16),Z2634,Z2634⟩,⟨Z3670,Z6884,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z35,Z4028,Z7179,Z35⟩,⟨Z958,(R (R Z5088 u84 84) u93 93),Z958,Z958⟩,⟨(R u104 Z1952 104),(R Z5596 u96 96),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2954 121),(R Z6410 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4356 u117 117),(R (R Z7421 u16 16) u116 116),(R Z294 u78 78)⟩,⟨(R u7 Z1137 7),(R Z5209 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5772,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6628,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4636 u117 117),Z7672,(R u14 Z459 14)⟩,⟨Z1393,(R (R Z5332 u90 90) u93 93),Z1393,Z1393⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6032,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3519,(R Z6792 u16 16),Z3519,Z3519⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z4820 u93 93),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1754,Z5443,Z1754,Z1754⟩,⟨Z2669,(R Z6228 u116 116),Z2669,Z2669⟩,⟨Z3756,Z6903,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4140 u84 84) u96 96),(R Z7217 u28 28),(R u65 Z67 65)⟩,⟨Z989,(R (R Z5113 u84 84) u93 93),Z989,Z989⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5632 u96 96),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6462,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4404 u93 93),(R Z7453 u16 16),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5237 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z5848 u117 117),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3339,(R Z6710 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z518 u43 43),(R Z4714 u117 117),(R Z7753 u28 28),(R Z518 u43 43)⟩,⟨Z1553,(R Z5353 u90 90),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6068,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,(R Z6816 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z748 71),Z4843,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u43 43),(R (R Z5509 u93 93) u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2731,Z6284,Z2731,Z2731⟩,⟨Z3800,Z6948,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z158,(R Z4200 u93 93),Z7280,Z158⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5142 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 Z2078 104),Z5680,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3071,Z6524,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4456 u96 96) u117 117),(R Z7520 u116 116),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),Z5262,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,Z5962,Z2310,Z2310⟩,⟨Z3388,Z6740,Z3388,Z3388⟩⟩,⟨⟨Z574,(R Z4768 u90 90),Z574,Z574⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5378 u90 90) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2585,(R Z6112 u16 16),Z2585,Z2585⟩,⟨Z3618,(R (R Z6846 u28 28) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u1 Z830 1),Z4878,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u108 Z1853 108),(R Z5532 u93 93),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6318 u16 16),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3862,(R Z7068 u16 16),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3988 u90 90),(R Z7130 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5071 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z5570 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2939 57),Z6368,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4296 u90 90),Z7367,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,(R (R Z5183 u84 84) u117 117),Z1116,Z1116⟩,⟨(R u108 Z2164 108),(R Z5739 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3206 126),Z6592,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4570,(R Z7610 u116 116),(R u65 Z427 65)⟩,⟨Z1370,(R (R Z5314 u90 90) u96 96),Z1370,Z1370⟩,⟨(R u63 Z2404 63),Z6000,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3456,Z6773,Z3456,Z3456⟩⟩,⟨⟨(R u14 Z606 14),Z4801,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1724,(R Z5424 u93 93),Z1724,Z1724⟩,⟨Z2655,Z6188,Z2655,Z2655⟩,⟨Z3707,Z6888,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4042,(R Z7191 u16 16),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z5096 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1963 104),(R Z5602 u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2958 121),Z6422,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4376 u93 93),(R (R Z7432 u16 16) u116 116),(R Z298 u78 78)⟩,⟨(R u7 Z1145 7),Z5216,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2226 107),Z5781,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3318,(R Z6646 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z488 u78 78),Z4655,(R Z7703 u116 116),(R Z488 u78 78)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z6042 u16 16),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3528,(R Z6796 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z719 7),(R Z4826 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5450 u117 117),Z1758,Z1758⟩,⟨Z2676,(R Z6236 u16 16),Z2676,Z2676⟩,⟨Z3762,Z6910,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4150 u84 84),Z7231,(R u65 Z71 65)⟩,⟨Z1023,(R (R Z5121 u84 84) u96 96),Z1023,Z1023⟩,⟨(R u71 Z2021 71),(R Z5645 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6470,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4415 u93 93),(R (R Z7466 u16 16) u116 116),(R u71 Z327 71)⟩,⟨Z1193,(R Z5245 u96 96),Z1193,Z1193⟩,⟨(R u108 Z2281 108),Z5878,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3353,Z6715,Z3353,Z3353⟩⟩,⟨⟨(R u107 Z523 107),(R Z4753 u84 84),(R Z7774 u116 116),(R u107 Z523 107)⟩,⟨(R u63 Z1562 63),(R Z5358 u90 90),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2542 121),Z6078,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,Z6820,Z3579,Z3579⟩⟩,⟨⟨Z791,Z4849,Z791,Z791⟩,⟨(R u107 Z1805 107),(R (R Z5514 u93 93) u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2741 u61 61),(R Z6296 u16 16),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3817,(R Z6992 u28 28),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z162,Z4248,(R Z7293 u16 16),Z162⟩,⟨Z1079,(R Z5149 u84 84),Z1079,Z1079⟩,⟨(R u57 Z2093 57),Z5685,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6533 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4476,Z7546,(R u71 Z366 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5271,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5970 u16 16),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3425,(R Z6746 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z578,Z4778,Z578,Z578⟩,⟨(R u1 Z1663 1),(R Z5392 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z6130 u28 28),Z2611,Z2611⟩,⟨Z3633,Z6850,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z847 65),(R Z4885 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R Z5538 u93 93) u117 117),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u126 Z2818 126),(R Z6326 u16 16),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3868,(R (R Z7072 u16 16) u28 28),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R Z7079 u16 16),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z5058 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z5546 u93 93),Z1879,Z1879⟩,⟨(R u120 Z2857 120),(R (R Z6344 u16 16) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4264 u90 90) u96 96),(R Z7298 u16 16),(R Z188 u84 84)⟩,⟨Z1089,(R Z5155 u84 84),Z1089,Z1089⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5694 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 Z3188 62),(R Z6546 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z387,Z4496,Z7581,Z387⟩,⟨Z1341,(R Z5288 u117 117),Z1341,Z1341⟩,⟨Z2345,Z5980,Z2345,Z2345⟩,⟨Z3434,Z6755,Z3434,Z3434⟩⟩,⟨⟨Z584,(R Z4787 u90 90),Z584,Z584⟩,⟨(R u65 Z1689 65),(R (R Z5399 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,Z6144,Z2620,Z2620⟩,⟨Z3649,Z6857,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4000 u96 96),Z7145,(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5078 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1931,(R (R Z5582 u93 93) u117 117),Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z6390,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4315 u93 93),(R (R Z7409 u16 16) u116 116),(R u14 Z261 14)⟩,⟨Z1125,(R Z5196 u90 90),Z1125,Z1125⟩,⟨Z2180,Z5762,Z2180,Z2180⟩,⟨(R u63 Z3228 63),Z6604,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z440,Z4584,(R Z7621 u116 116),Z440⟩,⟨Z1381,(R Z5321 u90 90),Z1381,Z1381⟩,⟨(R u107 Z2432 107),Z6018,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3501,(R (R Z6783 u16 16) u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4809 u117 117),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1739,(R Z5431 u96 96),Z1739,Z1739⟩,⟨(R Z2660 u116 116),Z6200,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3733,Z6893,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4124 u84 84),Z7203,(R u1 Z44 1)⟩,⟨Z974,(R (R Z5103 u84 84) u93 93),Z974,Z974⟩,⟨(R u7 Z1993 7),(R Z5612 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z6444 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4390 u93 93),(R (R Z7444 u16 16) u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5225 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5826,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3323,Z6664,Z3323,Z3323⟩⟩,⟨⟨Z493,Z4686,(R Z7735 u28 28),Z493⟩,⟨Z1461,(R (R Z5344 u90 90) u96 96),Z1461,Z1461⟩,⟨(R u104 Z2495 104),Z6054,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3547,(R Z6804 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),(R Z4832 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1763,Z5467,Z1763,Z1763⟩,⟨(R Z2687 u56 56),Z6252,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3778,(R Z6934 u16 16),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4170 u84 84),(R Z7248 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z5128 u84 84),Z1044,Z1044⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5659 u117 117),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z3033 57),(R Z6494 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4432 u96 96),(R Z7491 u28 28),(R u71 Z332 71)⟩,⟨(R u120 Z1212 120),Z5252,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2286 108),Z5930,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3373,Z6725,Z3373,Z3373⟩⟩,⟨⟨(R u107 Z538 107),(R Z4758 u84 84),(R Z7821 u116 116),(R u107 Z538 107)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5367 u90 90),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2572,(R Z6096 u116 116),Z2572,Z2572⟩,⟨Z3596,Z6830,Z3596,Z3596⟩⟩,⟨⟨(R Z809 u96 96),Z4860,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1822,(R Z5522 u93 93),Z1822,Z1822⟩,⟨(R u62 Z2780 62),(R Z6306 u16 16),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3833,Z7039,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R Z7097 u28 28),(R u1 Z16 1)⟩,⟨Z875,(R Z5062 u84 84),Z875,Z875⟩,⟨Z1894,(R Z5560 u93 93),Z1894,Z1894⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6352,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4274 u90 90),Z7309,(R Z192 u84 84)⟩,⟨(R Z1102 u30 30),(R Z5170 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5703 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),(R (R Z6564 u28 28) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4524,(R Z7590 u28 28),(R u1 Z404 1)⟩,⟨Z1359,Z5296,Z1359,Z1359⟩,⟨(R u126 Z2380 126),Z5988,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3445,(R Z6764 u16 16),Z3445,Z3445⟩⟩,⟨⟨(R u108 Z588 108),(R Z4792 u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1698 65),(R Z5406 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,Z6168,Z2629,Z2629⟩,⟨Z3665,Z6868,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4012,(R Z7161 u116 116),(R u65 Z32 65)⟩,⟨Z940,(R (R Z5083 u84 84) u90 90),Z940,Z940⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5592 u96 96),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2951 121),Z6400,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z270,Z4322,(R Z7414 u16 16),Z270⟩,⟨Z1129,(R Z5202 u90 90),Z1129,Z1129⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5768,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6622 u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u14 Z453 14),Z4630,(R Z7645 u28 28),(R u14 Z453 14)⟩,⟨Z1390,(R (R Z5328 u90 90) u93 93),Z1390,Z1390⟩,⟨(R Z2451 u127 127),Z6026,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3509,(R Z6787 u16 16),Z3509,Z3509⟩⟩,⟨⟨(R u14 Z657 14),(R Z4816 u93 93),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1746,(R Z5438 u96 96),Z1746,Z1746⟩,⟨(R Z2664 u116 116),Z6222,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3741,(R Z6899 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4134 u84 84) u93 93),Z7209,(R u65 Z64 65)⟩,⟨Z982,(R (R Z5109 u84 84) u93 93),Z982,Z982⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5626 u96 96),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6452,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4399 u93 93),(R (R Z7450 u16 16) u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5839 u117 117),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3331,Z6672,Z3331,Z3331⟩⟩,⟨⟨(R Z515 u43 43),Z4702,(R Z7741 u28 28),(R Z515 u43 43)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5348 u90 90) u96 96) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u104 Z2500 104),(R Z6062 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3566,Z6809,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z742 71),Z4839,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1787 u43 43),Z5488,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2723,Z6264,Z2723,Z2723⟩,⟨Z3784,(R Z6939 u16 16),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4184 u84 84),Z7272,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z5134 u84 84) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5667,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6506,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4450 u96 96),Z7513,(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),Z5258,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z5956,Z2295,Z2295⟩,⟨Z3384,Z6735,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4763 u84 84),(R Z7832 u116 116),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5375 u90 90),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2581,Z6106,Z2581,Z2581⟩,⟨Z3614,(R Z6840 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z817 1),(R Z4864 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1846 108),(R Z5527 u93 93),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2792 62),(R (R Z6312 u16 16) u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3859,(R Z7051 u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3978 u84 84),(R Z7116 u116 116),(R u65 Z20 65)⟩,⟨Z887,(R Z5067 u84 84),Z887,Z887⟩,⟨Z1902,(R Z5566 u93 93),Z1902,Z1902⟩,⟨(R u57 Z2935 57),Z6360,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4288 u90 90),(R Z7355 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5178 u84 84),Z1108,Z1108⟩,⟨(R (R Z2159 u44 44) u46 46),Z5730,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3203 126),Z6574,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4562,(R Z7596 u28 28),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),Z5305,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2391 126),Z5994,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3452,(R Z6769 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u108 Z592 108),(R Z4797 u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1706,(R Z5419 u93 93),Z1706,Z1706⟩,⟨Z2635,Z6178,Z2635,Z2635⟩,⟨Z3672,Z6885,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4030,Z7185,(R u1 Z36 1)⟩,⟨Z961,(R (R Z5089 u84 84) u96 96),Z961,Z961⟩,⟨(R u104 Z1954 104),(R Z5598 u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2955 121),(R Z6412 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4364,(R Z7422 u16 16),(R Z295 u78 78)⟩,⟨(R u7 Z1139 7),Z5210,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5775 u117 117),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6630,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z470,Z4644,(R Z7688 u28 28),Z470⟩,⟨Z1430,(R (R Z5333 u90 90) u93 93),Z1430,Z1430⟩,⟨(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),Z6036,(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3521,Z6793,Z3521,Z3521⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R Z4821 u93 93),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨Z1755,Z5444,Z1755,Z1755⟩,⟨Z2670,Z6230,Z2670,Z2670⟩,⟨Z3758,Z6905,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4142 u84 84),Z7226,(R u65 Z68 65)⟩,⟨(R Z992 u28 28),(R (R Z5115 u84 84) u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2016 71),(R Z5636 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6464,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4406 u93 93) u117 117),(R (R Z7459 u16 16) u116 116),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z5239 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5855,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3341,(R Z6712 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z519 u43 43),(R Z4716 u117 117),(R (R Z7757 u28 28) u116 116),(R Z519 u43 43)⟩,⟨Z1554,(R Z5355 u90 90),Z1554,Z1554⟩,⟨(R u57 Z2518 57),Z6070,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,Z6817,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z749 71),Z4844,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1791 u43 43),(R (R Z5510 u93 93) u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2735,(R Z6288 u116 116),Z2735,Z2735⟩,⟨Z3803,(R Z6961 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z159,Z4206,(R Z7281 u116 116),Z159⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5143 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2083,Z5681,Z2083,Z2083⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6526 u116 116),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4462 u96 96),(R Z7524 u28 28),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5263,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,Z5964,Z2313,Z2313⟩,⟨Z3390,Z6741,Z3390,Z3390⟩⟩,⟨⟨Z575,(R Z4770 u93 93),Z575,Z575⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5380 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2596,Z6120,Z2596,Z2596⟩,⟨Z3619,(R Z6847 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z840 65),(R Z4879 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5534 u93 93),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6320 u16 16),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3863,(R Z7069 u16 16),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3990,(R Z7134 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5073 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R (R Z5573 u93 93) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2940 57),Z6370,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4300 u90 90) u117 117),Z7385,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R Z5185 u84 84),Z1119,Z1119⟩,⟨Z2171,Z5741,Z2171,Z2171⟩,⟨(R u126 Z3207 126),(R Z6594 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4571,Z7612,(R u65 Z428 65)⟩,⟨Z1372,(R Z5315 u90 90),Z1372,Z1372⟩,⟨(R u63 Z2415 63),Z6002,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3458,Z6776,Z3458,Z3458⟩⟩,⟨⟨(R u14 Z609 14),Z4802,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1726,(R Z5425 u93 93),Z1726,Z1726⟩,⟨Z2656,Z6192,Z2656,Z2656⟩,⟨Z3708,Z6889,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4044,(R (R Z7192 u16 16) u28 28),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R Z5097 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1975,(R Z5606 u96 96),Z1975,Z1975⟩,⟨(R u121 Z2959 121),Z6424,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4379 u93 93),(R (R Z7434 u16 16) u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),(R Z5218 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2230 107),(R Z5784 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3319,(R Z6648 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4666,Z7712,(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5338 u90 90) u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2487 108),(R Z6044 u16 16),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3531,Z6797,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R Z4827 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,Z5452,Z1759,Z1759⟩,⟨Z2680,Z6238,Z2680,Z2680⟩,⟨Z3763,Z6911,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z87,(R Z4152 u84 84),Z7232,Z87⟩,⟨Z1030,(R (R Z5122 u84 84) u96 96),Z1030,Z1030⟩,⟨(R u71 Z2022 71),(R (R Z5648 u96 96) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z6472,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4416 u93 93),(R Z7468 u16 16),(R u71 Z328 71)⟩,⟨Z1199,Z5247,Z1199,Z1199⟩,⟨(R u108 Z2282 108),Z5890,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3355,(R Z6716 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z525,(R (R Z4754 u84 84) u93 93),(R Z7780 u116 116),Z525⟩,⟨(R u63 Z1563 63),(R (R Z5359 u90 90) u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2547 121),Z6080,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z6822,Z3589,Z3589⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4853,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u107 Z1808 107),(R (R Z5515 u93 93) u96 96),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2744 u61 61),(R Z6298 u16 16),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3823,(R Z6994 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z163,(R Z4256 u90 90),(R Z7294 u16 16),Z163⟩,⟨Z1080,(R Z5150 u84 84),Z1080,Z1080⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5687,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u108 Z3107 108),(R Z6534 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4484,Z7551,(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5273 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5972 u16 16),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,Z6748,Z3427,Z3427⟩⟩,⟨⟨(R u108 Z579 108),Z4782,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u1 Z1666 1),(R (R Z5393 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u116 116),(R Z6132 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3642,Z6853,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z849 65),Z4887,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z5540 u93 93),Z1871,Z1871⟩,⟨Z2825,(R Z6328 u16 16),Z2825,Z2825⟩,⟨Z3873,(R Z7073 u16 16),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36682 ok36682)
