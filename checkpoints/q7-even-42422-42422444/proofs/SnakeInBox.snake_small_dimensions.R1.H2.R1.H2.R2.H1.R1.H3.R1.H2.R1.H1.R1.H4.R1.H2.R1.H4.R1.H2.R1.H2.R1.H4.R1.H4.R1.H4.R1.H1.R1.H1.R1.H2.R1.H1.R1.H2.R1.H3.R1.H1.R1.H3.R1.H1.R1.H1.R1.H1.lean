import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31186 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85767946993675) (lf 828759099465662500) (lf 57349)) (node (lf 125905692565637) (lf 963856087936090140) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344237589254090412032012) (lf 109956800512064) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056419) (lf 6124994647185017716744) (lf 2056419) (lf 2056419))) (node (node (lf 900799099506311300) (lf 125351036928011) (lf 101166881488944) (lf 900799099506311300)) (node (lf 1062946280693907620) (lf 136347495383080) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775720983) (lf 8486466156383682871372) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 936823496263729160) (lf 3449251) (lf 3449251))) (node (node (lf 11879456905) (lf 1117018061242564708) (lf 1071978764487606342) (lf 11879456905)) (node (lf 105015642841255) (lf 900814488306450476) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087639) (lf 1130496974353940492) (lf 6376087639) (lf 6376087639)) (node (lf 3506491) (lf 828753600833699860) (lf 3506491) (lf 3506491))) (node (node (lf 33537050976269) (lf 125351036977176) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026930679425286276) (lf 900819988146356278) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755017) (lf 1130514568285077542) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359083) (lf 972862188887408666) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597575) (lf 4295294987) (lf 828755801064947750) (lf 1597575)) (node (lf 1035927981061849222) (lf 900805694495195164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132620) (lf 126450682986560) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974935) (lf 972865489569775624) (lf 974935) (lf 974935))) (node (node (lf 42334217805837) (lf 7114063883) (lf 936856486981271620) (lf 42334217805837)) (node (lf 12819226795) (lf 1117002666804314152) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568553951382) (lf 136347495645268) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293455) (lf 882793497290637324) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 94560953106456) (lf 14161207443) (lf 14161207443)) (node (lf 11584825526706189451290) (lf 9150485875051465343020) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1585318752055656528) (lf 1130534358286712852) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3260743) (lf 81370840350740) (lf 3260743) (lf 3260743))) (node (node (lf 990878240020267148) (lf 112157300195352) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852103) (lf 8486466144289054965814) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742821) (lf 972874284387729456) (lf 7315742821) (lf 7315742821)) (node (lf 3539321) (lf 91270203375654) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483200005) (lf 136348502523944) (lf 936853187238428710) (lf 2483200005)) (node (lf 1400875) (lf 1035913683316555804) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 136347495776320) (lf 16040730831) (lf 16040730831)) (node (lf 141303956054201) (lf 747672311913824264) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 647185) (lf 112159514902604) (lf 999906882167226436) (lf 647185)) (node (lf 3959873587) (lf 117654858416168) (lf 3959873587) (lf 3959873587)) (node (lf 8120901705) (lf 125351439925338) (lf 8120901705) (lf 8120901705)) (node (lf 3195163) (lf 7969759128750899150860) (lf 3195163) (lf 3195163))) (node (node (lf 47832447000599) (lf 918828887084204056) (lf 47832447000599) (lf 47832447000599)) (node (lf 21475369008) (lf 9150548925446248644652) (lf 21475369008) (lf 21475369008)) (node (lf 57731139018789) (lf 138001461231642) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473749) (lf 7969741119849947774998) (lf 3473749) (lf 3473749))) (node (node (lf 8191210140627843104918) (lf 1117018059967332376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485861384) (lf 126450682822714) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927759) (lf 138004682752110) (lf 7449927759) (lf 7449927759)) (node (lf 3539327) (lf 107764891516996) (lf 3539327) (lf 3539327)))) (node (node (node (lf 581639) (lf 100059450884107) (lf 7969786166841337839658) (lf 581639)) (node (lf 24741897609229) (lf 900819985864507432) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 9150548940839411433544) (lf 1728595) (lf 1728595)) (node (lf 140754267504860) (lf 882809989696618504) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1433759) (lf 136348770959444) (lf 130854635290728) (lf 1433759)) (node (lf 12349374612) (lf 819749695819005996) (lf 12349374612) (lf 12349374612)) (node (lf 12765561280206010400794) (lf 1130493675550572552) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195179) (lf 7969903243938975268876) (lf 3195179) (lf 3195179))) (node (node (lf 48929945329673) (lf 100062672109592) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042054213) (lf 1026920777309962294) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 16845635654) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440993) (lf 7969930271034297679894) (lf 3440993) (lf 3440993))) (node (node (lf 12013854883) (lf 7379472334386467536924) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 136347495596090) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140753461969072) (lf 720652915320127496) (lf 140753461969072) (lf 140753461969072)) (node (lf 9060433944) (lf 936859783905542218) (lf 9060433944) (lf 9060433944))))) (node (node (node (node (lf 286731) (lf 1035913685262712860) (lf 8781442902787499622436) (lf 286731)) (node (lf 30239724216359) (lf 1116978477548388380) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082829) (lf 1035937872303685696) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 7969669054559328321544) (lf 1859763) (lf 1859763))) (node (node (lf 1138699) (lf 136347495383051) (lf 972881984928546864) (lf 1138699)) (node (lf 1433647) (lf 6040322088) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 8486529206778466173004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 1071931485487693832) (lf 3178761) (lf 3178761))) (node (node (lf 14027202705) (lf 1117019159478976523) (lf 972891875701358672) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 94564040310828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778271) (lf 137998105100300) (lf 778271) (lf 778271)) (node (lf 3408193) (lf 747678908983590932) (lf 3408193) (lf 3408193))) (node (node (lf 10478164998020038557708) (lf 918844280247222296) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 47834058006599) (lf 918834385582129206) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738601) (lf 1130500274902138922) (lf 66527500738601) (lf 66527500738601)) (node (lf 3285391) (lf 936838893184614436) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 112159514787880) (lf 792724800862027814) (lf 1335443)) (node (lf 22542605918217) (lf 8412634117704157593628) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465227) (lf 1026938369496236096) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 6493992579054663139336) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017453136196747268) (lf 136348770959424) (lf 118759604551750) (lf 81000834017453136196747268)) (node (lf 16040583343) (lf 1035940071326973992) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 1117019159478976596) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227925) (lf 972865489838211084) (lf 3227925) (lf 3227925))) (node (node (lf 1220629) (lf 109955994943512) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 8412634126500250615852) (lf 4362575917) (lf 4362575917)) (node (lf 193520221225040) (lf 138001058545686) (lf 193520221225040) (lf 193520221225040)) (node (lf 3490121) (lf 747685509140365334) (lf 3490121) (lf 3490121))) (node (node (lf 6375596059) (lf 125351037141016) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 100062672404534) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693613) (lf 16845832262) (lf 7315693613) (lf 7315693613)) (node (lf 3391869) (lf 999892586502799402) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074084997) (lf 94567328596012) (lf 1071961176059789350) (lf 11074084997)) (node (lf 58827831861283) (lf 94561892663336) (lf 58827831861283) (lf 58827831861283)) (node (lf 1712209) (lf 918844282260521032) (lf 1712209) (lf 1712209)) (node (lf 136905708208312) (lf 855780695350837256) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 81605370723245044590002182) (lf 1035940073810214988) (lf 122058542137414) (lf 81605370723245044590002182)) (node (lf 1466531) (lf 7114276904) (lf 1466531) (lf 1466531)) (node (lf 103972048106303450790821912) (lf 136347495776346) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3490077) (lf 7969786150348663422988) (lf 3490077) (lf 3490077))) (node (node (lf 84023517546408279781031942) (lf 1026915279751708696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033730115) (lf 1116987273641672748) (lf 5033730115) (lf 5033730115)) (node (lf 107598678058756990325784612) (lf 1130517866014703642) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490135) (lf 104465953898518) (lf 3490135) (lf 3490135))) (node (node (lf 88521290514576) (lf 819740897712603164) (lf 88521290514576) (lf 88521290514576)) (node (lf 119311039013001) (lf 963880277192015930) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407076245678) (lf 138003608223814) (lf 131407076245678) (lf 131407076245678)) (node (lf 9060024344) (lf 118760007794776) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 1122313) (lf 100061598367755) (lf 972878685991010346) (lf 1122313)) (node (lf 33538124849165) (lf 100061598367784) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134467) (lf 1117002666804461640) (lf 14430134467) (lf 14430134467)) (node (lf 25636552798) (lf 999903580008464392) (lf 25636552798) (lf 25636552798))) (node (node (lf 1187857) (lf 1035945568885194763) (lf 7969903274725300846660) (lf 1187857)) (node (lf 1396146124410372118) (lf 819749697295401004) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6241869909) (lf 138001058430984) (lf 6241869909) (lf 6241869909)) (node (lf 3457325) (lf 855766402504769556) (lf 3457325) (lf 3457325))) (node (node (lf 1269787) (lf 5637619736) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 100061195796534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214755541699262988326) (lf 138003608764510) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375461) (lf 104464343318554) (lf 3375461) (lf 3375461))) (node (node (lf 1351717) (lf 8412490002516081475612) (lf 1351717) (lf 1351717)) (node (lf 113263389532298) (lf 117654858416186) (lf 113263389532298) (lf 113263389532298)) (node (lf 958515) (lf 5682263782215928414216) (lf 958515) (lf 958515)) (node (lf 9329000472) (lf 999917875270238296) (lf 9329000472) (lf 9329000472))))) (node (node (node (node (lf 1106053) (lf 94560953106439) (lf 972881984123240484) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 963856087936139292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301381) (lf 963882476215304256) (lf 121510062301381) (lf 121510062301381)) (node (lf 958565) (lf 738678308946083848) (lf 958565) (lf 958565))) (node (node (lf 614411) (lf 5637668875) (lf 8191327243009885143088) (lf 614411)) (node (lf 3154468903) (lf 136347495432232) (lf 3154468903) (lf 3154468903)) (node (lf 135804653084887) (lf 1117004865827848268) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326217) (lf 6272586616372495335436) (lf 3326217) (lf 3326217))) (node (node (lf 1812127763) (lf 774704900767711256) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1116987273641459756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967029966) (lf 1130525561656688652) (lf 14967029966) (lf 14967029966)) (node (lf 3547567) (lf 972878684514615316) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 1026930672914726936) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821732469624815622) (lf 963870381587464246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930564976683) (lf 1130517867088445482) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424627) (lf 792724804620124198) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1089541) (lf 9328869416) (lf 909828290939273254) (lf 1089541)) (node (lf 57727112241161) (lf 85769021194268) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214727) (lf 125351037190208) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 738665112659066888) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552835717) (lf 109960491647048) (lf 111063023288394) (lf 112711552835717)) (node (lf 26941055115281) (lf 6040485928) (lf 26941055115281) (lf 26941055115281)) (node (lf 5973401625) (lf 117654858448982) (lf 5973401625) (lf 5973401625)) (node (lf 3227927) (lf 738667311682322444) (lf 3227927) (lf 3227927))) (node (node (lf 83418980732527781374738436) (lf 6040125464) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819284142) (lf 963864884029325356) (lf 12819284142) (lf 12819284142)) (node (lf 7181492323) (lf 1130525562327777302) (lf 7181492323) (lf 7181492323)) (node (lf 3375437) (lf 87970997125142) (lf 3375437) (lf 3375437))) (node (node (lf 12819112095) (lf 117653784674328) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 1035927976967716918) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941677) (lf 138004682702958) (lf 1941677) (lf 1941677)) (node (lf 3506557) (lf 96767761514544) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221601413) (lf 918828891043889196) (lf 7969903258232626429990) (lf 13221601413)) (node (lf 95669055742090) (lf 94563637493800) (lf 95669055742090) (lf 95669055742090)) (node (lf 12396576851988690042896) (lf 1026930672914825288) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 761917) (lf 104465953783816) (lf 761917) (lf 761917))) (node (node (lf 1433745) (lf 6040485899) (lf 999910180702109770) (lf 1433745)) (node (lf 12416606373) (lf 1117018059967332392) (lf 12416606373) (lf 12416606373)) (node (lf 16644776150) (lf 1117019159479009382) (lf 16644776150) (lf 16644776150)) (node (lf 3227941) (lf 972878683977744396) (lf 3227941) (lf 3227941))) (node (node (lf 819742003734659206) (lf 100059450884120) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624713411) (lf 1035922479409578028) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 137999716450340) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391835) (lf 101165136936982) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 85767544438812) (lf 2617548835) (lf 2617548835)) (node (lf 118760746287240) (lf 1117002666804314170) (lf 118760746287240) (lf 118760746287240)) (node (lf 17248936113) (lf 1130525565817438282) (lf 17248936113) (lf 17248936113)) (node (lf 9328607256) (lf 936856485370658884) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 79790579942186610048679940) (lf 9328656442) (lf 104465013997610) (lf 79790579942186610048679940)) (node (lf 97318390292645) (lf 4295442472) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 1035937872572366920) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 7969876220142187741192) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 126452897726554) (lf 972888576092618822) (lf 3288473609)) (node (lf 101717107957927) (lf 918828887084318764) (lf 101717107957927) (lf 101717107957927)) (node (lf 761933) (lf 1130517864806744072) (lf 761933) (lf 761933)) (node (lf 3359031) (lf 101165808386068) (lf 3359031) (lf 3359031))) (node (node (lf 85232590957989897410068490) (lf 126450682773528) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311491) (lf 1035927976698970166) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846502) (lf 138001461313572) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506533) (lf 87971265839130) (lf 3506533) (lf 3506533))) (node (node (lf 88255274378863047984037892) (lf 819740898383806492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921925) (lf 7114276922) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 828743704423596040) (lf 811091) (lf 811091)) (node (lf 774704907143184412) (lf 6494001601647080685604) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1597573) (lf 100064618266664) (lf 7969930278730879074340) (lf 1597573)) (node (lf 127005875298467) (lf 1116978477548437532) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886822541) (lf 1117004865827602496) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 104464343171080) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 9060433984) (lf 118760007991384) (lf 1663115)) (node (lf 11879702695) (lf 109957203165224) (lf 11879702695) (lf 11879702695)) (node (lf 999917878962176150) (lf 1117010363385823316) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3326221) (lf 747685508469276684) (lf 3326221) (lf 3326221))) (node (node (lf 12013707411) (lf 85767544340504) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 900814489514475564) (lf 32439015923739) (lf 32439015923739)) (node (lf 122609909481630) (lf 137999447916564) (lf 122609909481630) (lf 122609909481630)) (node (lf 3342661) (lf 972881983049498644) (lf 3342661) (lf 3342661))) (node (node (lf 121506572181645) (lf 112155823800344) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453701) (lf 100062672355382) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164705535279146) (lf 138001461411888) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3424633) (lf 91270203097126) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630585349) (lf 126453166161960) (lf 101166210678822) (lf 4630585349)) (node (lf 57727649128457) (lf 1026906483659063324) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 1035953265466703936) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 855775197792616456) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7527046280383705464964) (lf 109960223342664) (lf 130854232637544) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 136347495596072) (lf 11879702701) (lf 11879702701)) (node (lf 5973385241) (lf 1035945569153761366) (lf 5973385241) (lf 5973385241)) (node (lf 3424537) (lf 828755799320117260) (lf 3424537) (lf 3424537))) (node (node (lf 85771907383428) (lf 136347495235608) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015575691422) (lf 94565114216492) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007363) (lf 1130494776270176282) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 87970997403670) (lf 3342673) (lf 3342673))) (node (node (lf 14966579355) (lf 1117010363385823256) (lf 14966579355) (lf 14966579355)) (node (lf 57730333810761) (lf 5637668922) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 114361960931408) (lf 1957999) (lf 1957999)) (node (lf 3408255) (lf 114361558630480) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1105927) (lf 94567328858156) (lf 8191327237512327004198) (lf 1105927)) (node (lf 26941055131685) (lf 94565113888808) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724066449) (lf 963880277460566088) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056413) (lf 936849886690279432) (lf 2056413) (lf 2056413))) (node (node (lf 1695883) (lf 126452897726548) (lf 999917877283504216) (lf 1695883)) (node (lf 12349489316) (lf 819749694074175532) (lf 12349489316) (lf 12349489316)) (node (lf 52232909840411) (lf 1130484879457419272) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 999903580276899852) (lf 3309863) (lf 3309863))) (node (node (lf 7896026205551422750854) (lf 963870381587218456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235375299) (lf 900819985864540214) (lf 15235375299) (lf 15235375299)) (node (lf 1062975421309026468) (lf 138000521756720) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539291) (lf 999903580947988502) (lf 3539291) (lf 3539291))) (node (node (lf 11476967587) (lf 85769020833820) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 6040485946) (lf 58829979623499) (lf 58829979623499)) (node (lf 140753462198480) (lf 138003205652568) (lf 140753462198480) (lf 140753462198480)) (node (lf 112159246352408) (lf 114359947362374) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 79791760605869320014209030) (lf 9328820282) (lf 7969930282029413957674) (lf 79791760605869320014209030)) (node (lf 97318390243469) (lf 6040272936) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726246480931749908) (lf 1035940071327039564) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3260675) (lf 999873890375745544) (lf 3260675) (lf 3260675))) (node (node (lf 10805715085) (lf 9329000538) (lf 999917870841004102) (lf 10805715085)) (node (lf 135802505339063) (lf 1026915279751823404) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241755165) (lf 1130534357481406472) (lf 6241755165) (lf 6241755165)) (node (lf 3522871) (lf 936836693356052500) (lf 3522871) (lf 3522871))) (node (node (lf 85772310036618) (lf 112155286831128) (lf 85772310036618) (lf 85772310036618)) (node (lf 125907840311429) (lf 7896107283534492270646) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 101166210785318) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457383) (lf 909828290133966874) (lf 3457383) (lf 3457383))) (node (node (lf 125905692565667) (lf 85766202408988) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 126450951569466) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 7674512142180183867400) (lf 2056439) (lf 2056439)) (node (lf 900805696441352220) (lf 8781397866791225835556) (lf 900805696441352220) (lf 900805696441352220)))))) (node (node (node (node (node (lf 155653) (lf 85771235835932) (lf 855780697229885476) (lf 155653)) (node (lf 15369281669) (lf 85767947239452) (lf 15369281669) (lf 15369281669)) (node (lf 114912724082885) (lf 963880277192015936) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056403) (lf 6493929528659879837704) (lf 2056403) (lf 2056403))) (node (node (lf 109960357789828) (lf 125353654517818) (lf 972878686393663536) (lf 109960357789828)) (node (lf 1062946280693907596) (lf 109955995140136) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106488855) (lf 1026932871938129996) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 8191327221019652587528) (lf 3514795) (lf 3514795))) (node (node (lf 14026940553) (lf 126450951569419) (lf 7969930299621600002122) (lf 14026940553)) (node (lf 100617327796375) (lf 918828887084367916) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 792710508083281932) (lf 778331) (lf 778331)) (node (lf 3522875) (lf 855775198597922836) (lf 3522875) (lf 3522875))) (node (node (lf 10478164980977407000588) (lf 126450682822680) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026932878448541828) (lf 9150485880549023481910) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500754985) (lf 1130525563401519142) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391851) (lf 747687708834709540) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 9328656424) (lf 828759099599880230) (lf 1204363)) (node (lf 1035927981531652230) (lf 9150485866255372320796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854107422429315212) (lf 7114227776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974903) (lf 999887087334047752) (lf 974903) (lf 974903))) (node (node (lf 80999653353768227677749252) (lf 9329000512) (lf 972885284000301124) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 112155823800360) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 1035953265466703956) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 87970326036492) (lf 3326223) (lf 3326223))) (node (node (lf 12013756563) (lf 100059182333976) (lf 12013756563) (lf 12013756563)) (node (lf 4362575931) (lf 918828887621337132) (lf 4362575931) (lf 4362575931)) (node (lf 193520355475544) (lf 1130488178931875862) (lf 193520355475544) (lf 193520355475544)) (node (lf 3293511) (lf 7969930269934786052116) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489035404) (lf 1117004865827602456) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729796874311) (lf 963870382929657910) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742797) (lf 1130525564072607792) (lf 7315742797) (lf 7315742797)) (node (lf 3187075) (lf 792727003643379754) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 136348770959400) (lf 972881984257458214) (lf 4630683653)) (node (lf 58826892337187) (lf 9150620974244193681436) (lf 58826892337187) (lf 58826892337187)) (node (lf 14966972619) (lf 918844281186779208) (lf 14966972619) (lf 14966972619)) (node (lf 140754200477912) (lf 8781397851398063046664) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 647179) (lf 1026932874555457612) (lf 107764891058244) (lf 647179)) (node (lf 3691405347) (lf 1117010363385823272) (lf 3691405347) (lf 3691405347)) (node (lf 5973286937) (lf 1117018059967332442) (lf 5973286937) (lf 5973286937)) (node (lf 3293467) (lf 8191120057635816423436) (lf 3293467) (lf 3293467))) (node (node (lf 84022336846697872777953286) (lf 94563637493784) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 175926223011888) (lf 1026915279752085548) (lf 175926223011888) (lf 175926223011888)) (node (lf 59930162274341) (lf 1130511268944838682) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490133) (lf 747680008495218710) (lf 3490133) (lf 3490133))) (node (node (lf 88521290514576) (lf 126450951569432) (lf 88521290514576) (lf 88521290514576)) (node (lf 119311039013061) (lf 7114063930) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927727) (lf 1130522266879852612) (lf 7449927727) (lf 7449927727)) (node (lf 9059893259) (lf 12751994950) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1122439) (lf 100059853537291) (lf 792726999885283370) (lf 1122439)) (node (lf 59926403964965) (lf 918834384642424872) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839167571) (lf 1026930672914874440) (lf 5839167571) (lf 5839167571)) (node (lf 7986864223) (lf 104462732017672) (lf 7986864223) (lf 7986864223))) (node (node (lf 1695903) (lf 117656804606038) (lf 936856480001867844) (lf 1695903)) (node (lf 1499191) (lf 819749696221659180) (lf 1499191) (lf 1499191)) (node (lf 12765570287405265141786) (lf 1130494775062216712) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375405) (lf 936825695286984716) (lf 3375405) (lf 3375405))) (node (node (lf 1261056275853262868) (lf 4295442456) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 55531042086981) (lf 1035927976698921014) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 138002266587210) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490145) (lf 972859989864153110) (lf 3490145) (lf 3490145))) (node (node (lf 15235080355) (lf 7527046286976412385308) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 117653784674362) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753327751344) (lf 828739306377019400) (lf 140753327751344) (lf 140753327751344)) (node (lf 9328869400) (lf 972888580924571722) (lf 9328869400) (lf 9328869400))))) (node (node (node (node (lf 548883) (lf 85771235967004) (lf 104465954013220) (lf 548883)) (node (lf 56628540153895) (lf 900805692213428252) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886871749) (lf 109958276907072) (lf 130305886871749) (lf 130305886871749)) (node (lf 1728691) (lf 8191029983444245594120) (lf 1728691) (lf 1728691))) (node (node (lf 106507) (lf 136348770959418) (lf 104465416650800) (lf 106507)) (node (lf 3288719403) (lf 125351036977192) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 1026932872340865100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 720657313635139596) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 1117019160754192486) (lf 999913473465630800) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1026915279751872556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087639) (lf 1130514566540247052) (lf 6376087639) (lf 6376087639)) (node (lf 3440961) (lf 7969786154746709934100) (lf 3440961) (lf 3440961))) (node (node (lf 88521223397525) (lf 109956800512024) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630687899719) (lf 8412634131997808754742) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139051561) (lf 138001461362730) (lf 57731139051561) (lf 57731139051561)) (node (lf 3482023) (lf 972867690203643940) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 9060384808) (lf 104465954029606) (lf 1597587)) (node (lf 57727112241189) (lf 918820093004709916) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465223) (lf 1035945568885194816) (lf 5436465223) (lf 5436465223)) (node (lf 16712130775) (lf 828752500516749320) (lf 16712130775) (lf 16712130775))) (node (node (lf 95117487743109) (lf 109960223162440) (lf 12348883014) (lf 95117487743109)) (node (lf 1450033) (lf 112157300195368) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 136347495776340) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326229) (lf 87970326315020) (lf 3326229) (lf 3326229))) (node (node (lf 46731190542357) (lf 112155286634520) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575901) (lf 8486421102795223040044) (lf 4362575901) (lf 4362575901)) (node (lf 1859683) (lf 138001461198870) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 792721505414152214) (lf 3162443) (lf 3162443))) (node (node (lf 6375596055) (lf 126450682986520) (lf 6375596055) (lf 6375596055)) (node (lf 57729259986953) (lf 1116992771199811638) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315497005) (lf 138002669437008) (lf 7315497005) (lf 7315497005)) (node (lf 3416479) (lf 104465417109552) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 94562295316491) (lf 936839987327451174) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 94562295316520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465229) (lf 9150503904843137646664) (lf 5436465229) (lf 5436465229)) (node (lf 140754200232120) (lf 7969786148149640167432) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1187979) (lf 112159515033676) (lf 12751536198) (lf 1187979)) (node (lf 1466515) (lf 136347495645224) (lf 1466515) (lf 1466515)) (node (lf 136903762043081) (lf 1035953265735155812) (lf 136903762043081) (lf 136903762043081)) (node (lf 3522845) (lf 792710507210866700) (lf 3522845) (lf 3522845))) (node (node (lf 100615985488019) (lf 1035922479140667416) (lf 100615985488019) (lf 100615985488019)) (node (lf 5033746499) (lf 8486529189186280128556) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076771388835266596) (lf 1130525562596212762) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178841) (lf 101165136658454) (lf 3178841) (lf 3178841))) (node (node (lf 10805821584) (lf 85765799608348) (lf 10805821584) (lf 10805821584)) (node (lf 118761216090308) (lf 109957203165242) (lf 118761216090308) (lf 118761216090308)) (node (lf 16040960209) (lf 138004682096710) (lf 16040960209) (lf 16040960209)) (node (lf 94567328481304) (lf 122058542678110) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 22541666230281) (lf 1035927978913873974) (lf 101166479114282) (lf 22541666230281)) (node (lf 90673421238059478307651620) (lf 1026920777309929512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134419) (lf 8486529204579442917448) (lf 14430134419) (lf 14430134419)) (node (lf 25636487262) (lf 104462732296200) (lf 25636487262) (lf 25636487262))) (node (node (lf 1140957193) (lf 1035945571368353878) (lf 7969930296323065118788) (lf 1140957193)) (node (lf 1396180759362289702) (lf 9150404810258172526636) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6241869901) (lf 138001461084168) (lf 6241869901) (lf 6241869901)) (node (lf 3522861) (lf 747685509006147604) (lf 3522861) (lf 3522861))) (node (node (lf 50031738724379) (lf 117653516009496) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681115943860034904068) (lf 963870381587300406) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526567) (lf 16845635688) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391845) (lf 87971265560602) (lf 3391845) (lf 3391845))) (node (node (lf 24741763391493) (lf 774704904928591900) (lf 24741763391493) (lf 24741763391493)) (node (lf 112163810721930) (lf 1117010363385823290) (lf 112163810721930) (lf 112163810721930)) (node (lf 974947) (lf 720657313366704136) (lf 974947) (lf 974947)) (node (lf 136348502523928) (lf 118757994070104) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 1138821) (lf 94567060045864) (lf 104464611344420) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 85767947288604) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724033677) (lf 112156226453568) (lf 114912724033677) (lf 114912724033677)) (node (lf 958549) (lf 747685508200841224) (lf 958549) (lf 958549))) (node (node (lf 1155211) (lf 9328820288) (lf 972874283515314224) (lf 1155211)) (node (lf 7449468971) (lf 918844280247222312) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881943) (lf 117653784674388) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 828747003226963980) (lf 3178765) (lf 3178765))) (node (node (lf 5570224147) (lf 85765799510040) (lf 5570224147) (lf 5570224147)) (node (lf 16711622839) (lf 7527172396562072010796) (lf 16711622839) (lf 16711622839)) (node (lf 122609909481630) (lf 1130534357749841932) (lf 122609909481630) (lf 122609909481630)) (node (lf 3178821) (lf 999900282278887444) (lf 3178821) (lf 3178821))) (node (node (lf 88521223348365) (lf 1035937872303685656) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768226848774) (lf 100061598613558) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 1130525563669954602) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 101166211137574) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 125353386082344) (lf 936849888703545382) (lf 872488965)) (node (lf 26940786647049) (lf 1116978477548601372) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 126450683035712) (lf 6375989323) (lf 6375989323)) (node (lf 16577650871) (lf 8781388844198808289288) (lf 16577650871) (lf 16577650871))) (node (node (lf 112711552966797) (lf 1035937874518523976) (lf 972891881070067792) (lf 112711552966797)) (node (lf 35737416572945) (lf 125351037141032) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426882073) (lf 1117010363385856086) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277079) (lf 6272640659568023879692) (lf 3277079) (lf 3277079))) (node (node (lf 10182981044251920580612) (lf 125351036780568) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819284126) (lf 94564040474668) (lf 12819284126) (lf 12819284126)) (node (lf 15504023779) (lf 1130534358420930582) (lf 15504023779) (lf 15504023779)) (node (lf 3457357) (lf 936836693490270230) (lf 3457357) (lf 3457357))) (node (node (lf 14966595743) (lf 1026938369496236056) (lf 14966595743) (lf 14966595743)) (node (lf 57730333745221) (lf 1116992771199942710) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676941) (lf 138001864179780) (lf 15906676941) (lf 15906676941)) (node (lf 3539325) (lf 12752191648) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074183301) (lf 918828891312324652) (lf 7969930279830390702118) (lf 11074183301)) (node (lf 94569476931722) (lf 963864884028997672) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448525) (lf 1035937872303784008) (lf 14027448525) (lf 14027448525)) (node (lf 1711431637323710524) (lf 882806691161735176) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1695889) (lf 9328869460) (lf 972891881472720976) (lf 1695889)) (node (lf 12416606357) (lf 126450951569448) (lf 12416606357) (lf 12416606357)) (node (lf 136354006221000) (lf 137999045009434) (lf 136354006221000) (lf 136354006221000)) (node (lf 3162407) (lf 101164465848332) (lf 3162407) (lf 3162407))) (node (node (lf 963857191810515078) (lf 100059853537304) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14161584323) (lf 9150620983040286703660) (lf 14161584323) (lf 14161584323)) (node (lf 129757741859012) (lf 137999850668070) (lf 129757741859012) (lf 129757741859012)) (node (lf 3440987) (lf 104463671541782) (lf 3440987) (lf 3440987))) (node (node (lf 2885984291) (lf 963856087935942684) (lf 2885984291) (lf 2885984291)) (node (lf 118761216090248) (lf 112156226453562) (lf 118761216090248) (lf 118761216090248)) (node (lf 16040730801) (lf 1130534361910591562) (lf 16040730801) (lf 16040730801)) (node (lf 4295163915) (lf 972885282389688388) (lf 4295163915) (lf 4295163915)))) (node (node (node (lf 79791760533807327459983364) (lf 109960491499578) (lf 7453367404769078444074) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 109955995090984) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632900) (lf 9150620998433449492552) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3219847) (lf 882780300735184904) (lf 3219847) (lf 3219847))) (node (node (lf 5435957257) (lf 126450683035659) (lf 972891874627551302) (lf 5435957257)) (node (lf 101717107957911) (lf 94563637608492) (lf 101717107957911) (lf 101717107957911)) (node (lf 761885) (lf 1130522262853320712) (lf 761885) (lf 761885)) (node (lf 3408183) (lf 104464343269396) (lf 3408183) (lf 3408183))) (node (node (lf 87421711769747) (lf 7114014744) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907840344261) (lf 100062672191542) (lf 125907840344261) (lf 125907840344261)) (node (lf 130857387704486) (lf 1130534359360454692) (lf 130857387704486) (lf 130857387704486)) (node (lf 3539301) (lf 828753601236353050) (lf 3539301) (lf 3539301))) (node (node (lf 10773348921001831055364) (lf 819740899725983772) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388921869) (lf 136347495645242) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 855765302187819016) (lf 811059) (lf 811059)) (node (lf 85765799510027) (lf 828753601907441700) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 1138823) (lf 9060171816) (lf 936838889426518052) (lf 1138823)) (node (lf 127005875364007) (lf 900805693018800156) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898132676) (lf 117653516222528) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147479) (lf 882793497022201864) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 6040322059) (lf 122058542874718) (lf 1155085)) (node (lf 12819243183) (lf 1026930672914726952) (lf 12819243183) (lf 12819243183)) (node (lf 9076798002144061571222) (lf 125351037190228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 765699906978791436) (lf 3162383) (lf 3162383))) (node (node (lf 14161191059) (lf 963856087935844376) (lf 14161191059) (lf 14161191059)) (node (lf 1414163272303001642) (lf 8412616112101741101100) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 122609909481630) (lf 1130496974890811412) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162439) (lf 7969876226739257507860) (lf 3162439) (lf 3162439))) (node (node (lf 720662262378037388) (lf 112156226453528) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933166964805) (lf 1116992771199762486) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355929156955920744490) (lf 138000521019440) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3449251) (lf 936839992696242214) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 9060565032) (lf 1071957877524906022) (lf 1409392645)) (node (lf 10920688686960707141640) (lf 1116978477548650524) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7449862223) (lf 125351439925312) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264583256) (lf 747672309632122888) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046286980976582794) (lf 1117002667811340360) (lf 107764890779716) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 117653784674344) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865737) (lf 9150621006130030886998) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490073) (lf 855777397084340236) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 94561892663320) (lf 1237015) (lf 1237015)) (node (lf 175926223011888) (lf 1116987273641623596) (lf 175926223011888) (lf 175926223011888)) (node (lf 15504007331) (lf 1130496975293464602) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 6494001593950499291158) (lf 3375445) (lf 3375445))) (node (node (lf 12819095703) (lf 125351037190168) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852041) (lf 117653516058682) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960551) (lf 138002669486160) (lf 7449960551) (lf 7449960551)) (node (lf 3441023) (lf 118759605141592) (lf 3441023) (lf 3441023)))) (node (node (node (lf 73735) (lf 1035922479140667403) (lf 972868785957175334) (lf 73735)) (node (lf 26941055131661) (lf 1116987273641295912) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432081) (lf 8412679177889687191624) (lf 14027432081) (lf 14027432081)) (node (lf 2105581) (lf 972878683709308936) (lf 2105581) (lf 2105581))) (node (node (lf 1302663) (lf 126450682986507) (lf 118760007336024) (lf 1302663)) (node (lf 12349489300) (lf 819749694476828716) (lf 12349489300) (lf 12349489300)) (node (lf 12765570287955625001034) (lf 1130485978969063432) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3424553) (lf 104463000731660) (lf 3424553) (lf 3424553))) (node (node (lf 13745439023113) (lf 100061598367768) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 100061195747382) (lf 1613893) (lf 1613893)) (node (lf 129757741613220) (lf 16845832352) (lf 129757741613220) (lf 129757741613220)) (node (lf 3318163) (lf 7969876227838769135638) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 1116978477548240924) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 125351037141050) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753462198448) (lf 1130534362850115672) (lf 140753462198448) (lf 140753462198448)) (node (lf 112159514787864) (lf 118757993939014) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 110510650499205) (lf 117653516009483) (lf 8191327239711350259754) (lf 110510650499205)) (node (lf 130304007577741) (lf 125351036928040) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400518164) (lf 112157300260940) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3293443) (lf 74773770584072) (lf 3293443) (lf 3293443))) (node (node (lf 11879456909) (lf 136348770959450) (lf 118754235842630) (lf 11879456909)) (node (lf 101717107859607) (lf 1035922479140782124) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832738461) (lf 1130488178260787212) (lf 14832738461) (lf 14832738461)) (node (lf 3359035) (lf 972865490375082004) (lf 3359035) (lf 3359035))) (node (node (lf 86871821664394) (lf 5637668888) (lf 86871821664394) (lf 86871821664394)) (node (lf 1026932878649893058) (lf 900819987072614454) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66527500755045) (lf 138001058676774) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539303) (lf 101165405372442) (lf 3539303) (lf 3539303))) (node (node (lf 15369281699) (lf 900805692213379100) (lf 15369281699) (lf 15369281699)) (node (lf 59928820162573) (lf 1117019159478976570) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023651) (lf 7969660047360073564168) (lf 2023651) (lf 2023651)) (node (lf 900805696709787676) (lf 855777398694952996) (lf 900805696709787676) (lf 900805696709787676)))))) (node (node (node (node (node (lf 286725) (lf 1026906486007955484) (lf 7969786163542802956324) (lf 286725)) (node (lf 1026915284114751620) (lf 1026906483658801180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301387) (lf 109957203165248) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056371) (lf 828744803935240200) (lf 2056371) (lf 2056371))) (node (node (lf 109960827576454) (lf 7114014731) (lf 101166881767472) (lf 109960827576454)) (node (lf 1062944631225090188) (lf 5637668904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232641470535) (lf 112157300310092) (lf 52232641470535) (lf 52232641470535)) (node (lf 3547567) (lf 972852293282758664) (lf 3547567) (lf 3547567))) (node (node (lf 11879587985) (lf 126453166194790) (lf 8191327257303536304202) (lf 11879587985)) (node (lf 105015642742935) (lf 94563637657644) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087583) (lf 1130500272888872972) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 7453232284685629177876) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020038606868) (lf 7114063896) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1026932878649892996) (lf 918834385179476022) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273269289) (lf 137999850209318) (lf 57731273269289) (lf 57731273269289)) (node (lf 3441003) (lf 792723705108496420) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1335435) (lf 109960223064104) (lf 855780697364103206) (lf 1335435)) (node (lf 8486322024707295297670) (lf 918820091528314908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898083468) (lf 136347495596096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798647) (lf 87970057879560) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000833945388945089052676) (lf 136348502523968) (lf 107764488405060) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 112156226453544) (lf 12819226791) (lf 12819226791)) (node (lf 5973401685) (lf 125351439925332) (lf 5973401685) (lf 5973401685)) (node (lf 3178773) (lf 909815095054909452) (lf 3178773) (lf 3178773))) (node (node (lf 14161240211) (lf 3892641816) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 7896125292435443646508) (lf 4094124077) (lf 4094124077)) (node (lf 193520355475536) (lf 137999447932950) (lf 193520355475536) (lf 193520355475536)) (node (lf 3342663) (lf 972858890352525332) (lf 3342663) (lf 3342663))) (node (node (lf 1302559) (lf 117653516222488) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 1026920777310224438) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 1130534360165761072) (lf 7315742765) (lf 7315742765)) (node (lf 3219847) (lf 104465014456362) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 819749693805658123) (lf 999903582021730342) (lf 9463472261)) (node (lf 58827831877675) (lf 1116978477548781596) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 8412634141893413404744) (lf 16040714443) (lf 16040714443)) (node (lf 140754200477880) (lf 828755799051681800) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 385055) (lf 1035940073541779532) (lf 114361960628294) (lf 385055)) (node (lf 3691405331) (lf 125351037190184) (lf 3691405331) (lf 3691405331)) (node (lf 8120901657) (lf 126450951569498) (lf 8120901657) (lf 8120901657)) (node (lf 3375389) (lf 765688909446594572) (lf 3375389) (lf 3375389))) (node (node (lf 84023517438318590189256710) (lf 963864884028997656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1597507) (lf 1035922479141044268) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 137999044624410) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3539285) (lf 7969786155846221561878) (lf 3539285) (lf 3539285))) (node (node (lf 88521290514576) (lf 136347495776280) (lf 88521290514576) (lf 88521290514576)) (node (lf 114912455598217) (lf 136347495432250) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911055) (lf 138002265882694) (lf 16040911055) (lf 16040911055)) (node (lf 136348502523915) (lf 111063426400330) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1237127) (lf 900819990092513334) (lf 104465954062378) (lf 1237127)) (node (lf 59926403964941) (lf 100061195714600) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107603027) (lf 1035937872303833160) (lf 6107603027) (lf 6107603027)) (node (lf 210014640652382) (lf 936853185225162760) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1695919) (lf 117657073041494) (lf 972885277557702724) (lf 1695919)) (node (lf 30239992635415) (lf 8412535047308448284716) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 1130496974085505032) (lf 1810525) (lf 1810525)) (node (lf 3391789) (lf 972854492306014220) (lf 3391789) (lf 3391789))) (node (node (lf 1261056275853262856) (lf 109955995090968) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 55531042021381) (lf 900819985864589366) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 138002669240400) (lf 61029808136231) (lf 61029808136231)) (node (lf 3514795) (lf 999881587628425238) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 774704903452196892) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 1026938369496236090) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974965) (lf 7969624018563054534664) (lf 974965) (lf 974965)) (node (lf 126452897726488) (lf 972891879459455056) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 548899) (lf 1116978478555529244) (lf 101166076461092) (lf 548899)) (node (lf 88858040197222780681601030) (lf 918820090991345692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 1117002666804314176) (lf 112713566560397) (lf 112713566560397)) (node (lf 1126035161941164210) (lf 675614717875765256) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 221195) (lf 109960223064128) (lf 936845484885590064) (lf 221195)) (node (lf 3288719399) (lf 126450682822696) (lf 3288719399) (lf 3288719399)) (node (lf 122610110882003) (lf 9150611993433217990732) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227913) (lf 855765302456254476) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 136348770959466) (lf 999917871512141912) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1035922479140831276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087631) (lf 1130517865075179532) (lf 6376087631) (lf 6376087631)) (node (lf 3506497) (lf 792714905257377812) (lf 3506497) (lf 3506497))) (node (node (lf 88521223397517) (lf 963880277192015896) (lf 88521223397517) (lf 88521223397517)) (node (lf 98530627489893313900199942) (lf 8486421108292781178934) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500509225) (lf 138000118366250) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359091) (lf 999889287967916068) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597603) (lf 117656804573224) (lf 882806693175001126) (lf 1597603)) (node (lf 26940786663433) (lf 85767947452444) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 117654858416192) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 855774098280972296) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479126669) (lf 963880280480464968) (lf 130854232637510) (lf 112710479126669)) (node (lf 35737416622121) (lf 1117004865827602472) (lf 35737416622121) (lf 35737416622121)) (node (lf 5973401673) (lf 1026938369496268886) (lf 5973401673) (lf 5973401673)) (node (lf 3162391) (lf 855774098549407756) (lf 3162391) (lf 3162391))) (node (node (lf 46730922074117) (lf 5637472280) (lf 46730922074117) (lf 46730922074117)) (node (lf 4094009373) (lf 918828889097732140) (lf 4094009373) (lf 4094009373)) (node (lf 6913040483) (lf 1130514567211335702) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 101165808402454) (lf 3195211) (lf 3195211))) (node (node (lf 10805829787) (lf 7114227736) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852101) (lf 8486529194683838267446) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941733) (lf 138003608961118) (lf 1941733) (lf 1941733)) (node (lf 3441021) (lf 96767761236016) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000375941) (lf 900814492534374444) (lf 972868784883286054) (lf 10000375941)) (node (lf 783720904639398026) (lf 900814488306286632) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448841) (lf 963880277192114248) (lf 5436448841) (lf 5436448841)) (node (lf 893021) (lf 792708308187611144) (lf 893021) (lf 893021))) (node (node (lf 1187975) (lf 1117004867103031372) (lf 130854635290694) (lf 1187975)) (node (lf 12282388643) (lf 1035953265466703912) (lf 12282388643) (lf 12282388643)) (node (lf 136354006221000) (lf 9150621013826612281444) (lf 136354006221000) (lf 136354006221000)) (node (lf 3178789) (lf 104465953816588) (lf 3178789) (lf 3178789))) (node (node (lf 118209782145171) (lf 94565113888792) (lf 118209782145171) (lf 118209782145171)) (node (lf 5570650179) (lf 1026915280154820652) (lf 5570650179) (lf 5570650179)) (node (lf 107598678076773038304034852) (lf 137999044902938) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3277145) (lf 972878684648833046) (lf 3277145) (lf 3277145))) (node (node (lf 10805805200) (lf 85766202261532) (lf 10805805200) (lf 10805805200)) (node (lf 972891882211803272) (lf 1026930672914726970) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040960177) (lf 1130517869235929162) (lf 16040960177) (lf 16040960177)) (node (lf 100064618266648) (lf 12751994984) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 40134926016521) (lf 1116992772206690358) (lf 104465013719082) (lf 40134926016521)) (node (lf 90673421238057828838834188) (lf 1035927976698888232) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 117661905731730) (lf 1026930673317609544) (lf 117661905731730) (lf 117661905731730)) (node (lf 2105593) (lf 882780298453483528) (lf 2105593) (lf 2105593))) (node (node (lf 3288473613) (lf 1117010364661170262) (lf 936856481612562500) (lf 3288473613)) (node (lf 1396180759362289686) (lf 94562295431212) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6241869853) (lf 137997836664840) (lf 6241869853) (lf 6241869853)) (node (lf 3178801) (lf 765699907515662356) (lf 3178801) (lf 3178801))) (node (node (lf 50031738740763) (lf 6040272920) (lf 50031738740763) (lf 50031738740763)) (node (lf 112713432342723) (lf 100061598449718) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941351) (lf 138004682506350) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424613) (lf 909815095994433562) (lf 3424613) (lf 3424613))) (node (node (lf 55528357437477) (lf 9150359765465805717532) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263322349706) (lf 125351037190202) (lf 113263322349706) (lf 113263322349706)) (node (lf 974931) (lf 6124985639985762959368) (lf 974931) (lf 974931)) (node (lf 85770966990876) (lf 122056528953438) (lf 85770966990876) (lf 85770966990876))))) (node (node (node (node (lf 1204357) (lf 94560953106443) (lf 972867685371658276) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1026906483658850332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323533) (lf 1026932871938015296) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 792721504474628104) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 117656804573248) (lf 1071953475720249392) (lf 1269899)) (node (lf 7449468967) (lf 109956800512040) (lf 7449468967) (lf 7449468967)) (node (lf 135804250415255) (lf 1026938369496236116) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195149) (lf 855768600991186956) (lf 3195149) (lf 3195149))) (node (node (lf 10134659219) (lf 85766202163224) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 900814489111822380) (lf 16644513974) (lf 16644513974)) (node (lf 14967029918) (lf 1130485979774369812) (lf 14967029918) (lf 14967029918)) (node (lf 3195205) (lf 101165002719252) (lf 3195205) (lf 3195205))) (node (node (lf 121506840682645) (lf 109958276907032) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768159698950) (lf 1026920777310175286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164705535475786) (lf 1130534359763107882) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3375481) (lf 104464746020902) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409359877) (lf 126452897726504) (lf 972878685722574886) (lf 1409359877)) (node (lf 57727649128485) (lf 963856088204754972) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731147) (lf 7114276928) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 6494001586253917896712) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 1035937872303685643) (lf 114361558171728) (lf 6346382602072256233604)) (node (lf 11215841098488869093392) (lf 126450682986536) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973385289) (lf 8486529212276024311894) (lf 5973385289) (lf 5973385289)) (node (lf 3293463) (lf 828753600296828940) (lf 3293463) (lf 3293463))) (node (node (lf 10537312403) (lf 126450682626072) (lf 10537312403) (lf 10537312403)) (node (lf 12819218590) (lf 1026915279752036396) (lf 12819218590) (lf 12819218590)) (node (lf 15369789635) (lf 137999447965722) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 972865490509299734) (lf 3178833) (lf 3178833))) (node (node (lf 10671579287) (lf 1035945568885194776) (lf 10671579287) (lf 10671579287)) (node (lf 48933166948361) (lf 109955995140154) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 16845881414) (lf 15906676909) (lf 15906676909)) (node (lf 3359103) (lf 107764488863812) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221666949) (lf 94567328809004) (lf 8191291208715307974694) (lf 13221666949)) (node (lf 95668988559498) (lf 94564040146984) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448521) (lf 109958277005384) (lf 14027448521) (lf 14027448521)) (node (lf 2105595) (lf 101164197134344) (lf 2105595) (lf 2105595))) (node (node (lf 1302667) (lf 125353386082388) (lf 999913479236993104) (lf 1302667)) (node (lf 12013838485) (lf 1117019159478976552) (lf 12013838485) (lf 12013838485)) (node (lf 136354006221000) (lf 16845881461) (lf 136354006221000) (lf 136354006221000)) (node (lf 3227943) (lf 909831587729326092) (lf 3227943) (lf 3227943))) (node (node (lf 963870385950048390) (lf 900819985864507416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15235326147) (lf 1116987273641803820) (lf 15235326147) (lf 15235326147)) (node (lf 129757741858980) (lf 138000119103530) (lf 129757741858980) (lf 129757741858980)) (node (lf 3473755) (lf 936853186164686870) (lf 3473755) (lf 3473755))) (node (node (lf 2886000675) (lf 85767947091996) (lf 2886000675) (lf 2886000675)) (node (lf 972891882211803272) (lf 112157300195386) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906513073) (lf 1130525566220091472) (lf 15906513073) (lf 15906513073)) (node (lf 109960223064088) (lf 999906880153960516) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 79791760605864921497911300) (lf 112159514787898) (lf 7969876238833885413418) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 112155286781992) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632852) (lf 1117002666804592712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227907) (lf 936823494653034504) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 126453166162010) (lf 999913472794427462) (lf 5436219409)) (node (lf 105015777091751) (lf 963864884029112364) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820749) (lf 1130525561388253192) (lf 6241820749) (lf 6241820749)) (node (lf 3424567) (lf 87970862907412) (lf 3424567) (lf 3424567))) (node (node (lf 711654513434574986) (lf 136347495383064) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 112713432342661) (lf 1116992771199598646) (lf 112713432342661) (lf 112713432342661)) (node (lf 135255434215590) (lf 1130496976098770982) (lf 135255434215590) (lf 135255434215590)) (node (lf 3359079) (lf 855775199000576026) (lf 3359079) (lf 3359079))) (node (node (lf 10773348923201055662084) (lf 819740900128636956) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 59928551710789) (lf 1035953265466703930) (lf 59928551710789) (lf 59928551710789)) (node (lf 679987) (lf 666607516339306504) (lf 679987) (lf 679987)) (node (lf 85771235573788) (lf 8191102056431446442020) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 1204359) (lf 3892641803) (lf 972867686445547556) (lf 1204359)) (node (lf 819750800901554310) (lf 7896107269240841109532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8117504253868195217548) (lf 6040485952) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147447) (lf 87970057601032) (lf 8121147447) (lf 8121147447))) (node (node (lf 42333143965709) (lf 125351036977163) (lf 12752191592) (lf 42333143965709)) (node (lf 16040468655) (lf 1035937872303685672) (lf 16040468655) (lf 16040468655)) (node (lf 1108004270019068054) (lf 126450683035732) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211535) (lf 101165808320524) (lf 3211535) (lf 3211535))) (node (node (lf 10403111059) (lf 85767946993688) (lf 10403111059) (lf 10403111059)) (node (lf 1414163272303001626) (lf 8486403088396713525292) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6376104025) (lf 138001461182484) (lf 6376104025) (lf 6376104025)) (node (lf 3211591) (lf 936830091722801172) (lf 3211591) (lf 3211591))) (node (node (lf 990879889489084564) (lf 1026932871938015256) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259987013) (lf 963870381855916086) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355938164155175485482) (lf 1130514568956166192) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473785) (lf 972868789715271718) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483134469) (lf 7113867275) (lf 104464745283622) (lf 2483134469)) (node (lf 10920940892388331929636) (lf 1026906484061798428) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14027448523) (lf 1117018059967332416) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988130267224) (lf 7969741112153366380552) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 7527046286980775231620) (lf 112159514853452) (lf 936856487383924804) (lf 7527046286980775231620)) (node (lf 97318457409680) (lf 1026938369496236072) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972287513) (lf 1117010363385987158) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522841) (lf 765688907164893196) (lf 3522841) (lf 3522841))) (node (node (lf 30238247673875) (lf 94562295316504) (lf 30238247673875) (lf 30238247673875)) (node (lf 175926223011888) (lf 963864884297777196) (lf 175926223011888) (lf 175926223011888)) (node (lf 1035953273856082082) (lf 1130500273828397082) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391829) (lf 828753600967917590) (lf 3391829) (lf 3391829))) (node (node (lf 14966579351) (lf 7114276888) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874249) (lf 6040322106) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960527) (lf 138003609010270) (lf 7449960527) (lf 7449960527)) (node (lf 3473791) (lf 122058140024926) (lf 3473791) (lf 3473791)))) (node (node (node (lf 188423) (lf 94567328989228) (lf 1071947978162110502) (lf 188423)) (node (lf 59926672416811) (lf 100059450884136) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027399313) (lf 8486466154184659615816) (lf 14027399313) (lf 14027399313)) (node (lf 2105565) (lf 999900281473581064) (lf 2105565) (lf 2105565))) (node (node (lf 1433735) (lf 9329000532) (lf 1071975471321563224) (lf 1433735)) (node (lf 101167016476820) (lf 7379517379178834346028) (lf 101167016476820) (lf 101167016476820)) (node (lf 12765570287955625000986) (lf 1130488177992351752) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3457321) (lf 7969876222341210996748) (lf 3457321) (lf 3457321))) (node (node (lf 48929945346069) (lf 1026920777309929496) (lf 48929945346069) (lf 48929945346069)) (node (lf 46734412161093) (lf 963870381587251254) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 12751994997) (lf 1892455) (lf 1892455)) (node (lf 3375457) (lf 936831191234428950) (lf 3375457) (lf 3375457))) (node (node (lf 15235063971) (lf 774704901707366428) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 126450682986554) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857723101360) (lf 1130534363252768862) (lf 130857723101360) (lf 130857723101360)) (node (lf 9060384792) (lf 122056528871494) (lf 9060384792) (lf 9060384792)))) (node (node (node (lf 79174032212100) (lf 6040272907) (lf 972870984980430890) (lf 79174032212100)) (node (lf 130303739076749) (lf 126450682773544) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 1117004865827668044) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 7969903241739952013320) (lf 3318163) (lf 3318163))) (node (node (lf 14026940557) (lf 1035953265466703883) (lf 1071975465952673862) (lf 14026940557)) (node (lf 135802102669479) (lf 94565114003500) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832730268) (lf 87970326421516) (lf 14832730268) (lf 14832730268)) (node (lf 3391803) (lf 87970863185940) (lf 3391803) (lf 3391803))) (node (node (lf 1286173) (lf 117653516058648) (lf 1286173) (lf 1286173)) (node (lf 918844288368394372) (lf 8412616117599299239990) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273498697) (lf 138001461329958) (lf 57731273498697) (lf 57731273498697)) (node (lf 3228009) (lf 909831588668850202) (lf 3228009) (lf 3228009))) (node (node (lf 11611185285) (lf 918820090991296540) (lf 11611185285) (lf 11611185285)) (node (lf 59928551661581) (lf 136347495776314) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023635) (lf 666607518621007880) (lf 2023635) (lf 2023635)) (node (lf 918820095219302428) (lf 7969759141945038684196) (lf 918820095219302428) (lf 918820095219302428)))))) (node (node (node (node (node (lf 548869) (lf 1026906486276390940) (lf 792723701350400036) (lf 548869)) (node (lf 1368103) (lf 85769020981276) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 1026930672914726976) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859795) (lf 855766401699463176) (lf 1859795) (lf 1859795))) (node (node (lf 109960827576452) (lf 9329000506) (lf 936853187909517360) (lf 109960827576452)) (node (lf 1062946280693858444) (lf 117653516058664) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 1117004865827717196) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 999873891047030792) (lf 3383707) (lf 3383707))) (node (node (lf 14027071633) (lf 1117019160485757030) (lf 972888577166475338) (lf 14027071633)) (node (lf 7010591510958326464662) (lf 963864884029161516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 138001461116940) (lf 778327) (lf 778327)) (node (lf 3375425) (lf 7969741118750436147220) (lf 3375425) (lf 3375425))) (node (node (lf 10478164998020038606860) (lf 136347495432216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 56629748359235) (lf 7896125297933001785398) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500738633) (lf 1130534359494672422) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457387) (lf 90170691469348) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 109960491499560) (lf 7969786164642314584102) (lf 1597579)) (node (lf 26940786663461) (lf 918820091930968092) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 117653784674368) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 6125057697579801018376) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017446539126980612) (lf 136347495432203) (lf 114361557975110) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 1026932871938015272) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 1117018059967332436) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195157) (lf 936836692819181580) (lf 3195157) (lf 3195157))) (node (node (lf 7748434236364146507923) (lf 4295295000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124061) (lf 918828888023990316) (lf 4094124061) (lf 4094124061)) (node (lf 193520355442768) (lf 1130496975025029142) (lf 193520355442768) (lf 193520355442768)) (node (lf 3408201) (lf 999880488116797460) (lf 3408201) (lf 3408201))) (node (node (lf 2080595991) (lf 6040485912) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745223) (lf 1035927976699183158) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693645) (lf 16845881528) (lf 7315693645) (lf 7315693645)) (node (lf 3375485) (lf 972870988738527274) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000343173) (lf 94561892663307) (lf 104464745562150) (lf 10000343173)) (node (lf 58827831894059) (lf 819749693805658152) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040845519) (lf 8486421118188385828936) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315055288) (lf 828759097586614280) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 647199) (lf 1035940071326973963) (lf 118760007204934) (lf 647199)) (node (lf 1499315) (lf 126450683035688) (lf 1499315) (lf 1499315)) (node (lf 66526426767385) (lf 1117019159478976602) (lf 66526426767385) (lf 66526426767385)) (node (lf 3391773) (lf 855780695619272716) (lf 3391773) (lf 3391773))) (node (node (lf 84023517546404981246148614) (lf 94564040146968) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4765294659) (lf 94565114265644) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 1130514567479771162) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424599) (lf 792716004769005590) (lf 3424599) (lf 3424599))) (node (node (lf 10805821596) (lf 774704900767809564) (lf 10805821596) (lf 10805821596)) (node (lf 119310502109321) (lf 109956800512058) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911023) (lf 138002668585030) (lf 16040911023) (lf 16040911023)) (node (lf 85771235328024) (lf 114361961283664) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1368199) (lf 100064618512438) (lf 909828291207708714) (lf 1368199)) (node (lf 26941055082509) (lf 963870381587218472) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 109958277054536) (lf 6107619411) (lf 6107619411)) (node (lf 25636552814) (lf 972881982244192264) (lf 25636552814) (lf 25636552814))) (node (node (lf 7600842271574581133446) (lf 1035945571099918422) (lf 107759119417412) (lf 7600842271574581133446)) (node (lf 65424633159703) (lf 8486322023603420708908) (lf 65424633159703) (lf 65424633159703)) (node (lf 761947) (lf 1130500272620437512) (lf 761947) (lf 761947)) (node (lf 3440941) (lf 720658413683654676) (lf 3440941) (lf 3440941))) (node (node (lf 1261056275853246472) (lf 112155286781976) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 97926090784102505085681668) (lf 918834384642506806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 118757994176600) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539297) (lf 765699907918315546) (lf 3539297) (lf 3539297))) (node (node (lf 15235113123) (lf 774704903854850076) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 1035945568885194810) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958547) (lf 5534689829625983565832) (lf 958547) (lf 958547)) (node (lf 126450682494987) (lf 114359947558992) (lf 126450682494987) (lf 126450682494987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978478823964700) (lf 936853187104210980) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 85767544635420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871693) (lf 112155823800384) (lf 130305886871693) (lf 130305886871693)) (node (lf 991349) (lf 828747002958528520) (lf 991349) (lf 991349))) (node (node (lf 352267) (lf 9060384832) (lf 972874282441424944) (lf 352267)) (node (lf 7449485359) (lf 7114063912) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748119) (lf 9150621000632472748108) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260681) (lf 720660612170072076) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 85764591550488) (lf 1071978764487688286) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 94565114052652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087583) (lf 1130522263121756172) (lf 6376087583) (lf 6376087583)) (node (lf 3522881) (lf 101165002440724) (lf 3522881) (lf 3522881))) (node (node (lf 121506840682651) (lf 109957203165208) (lf 121506840682651) (lf 121506840682651)) (node (lf 98531217785703672605851654) (lf 918834386655871030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757233557544) (lf 1130514568553513002) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391859) (lf 90170691747876) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7158066364012550996100) (lf 117657073008680) (lf 101166210400294) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 1026906483659014172) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449747535) (lf 1117010363385823296) (lf 7449747535) (lf 7449747535)) (node (lf 16577781975) (lf 8191093033839028895752) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479093893) (lf 963880280748900424) (lf 972888582535184458) (lf 112710479093893)) (node (lf 35737416605737) (lf 117653516222504) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120901719) (lf 1035945568885227606) (lf 8120901719) (lf 8120901719)) (node (lf 3211543) (lf 7969732107153134878732) (lf 3211543) (lf 3211543))) (node (node (lf 10182728842672787832836) (lf 117653515862040) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015575691422) (lf 9150503889449974857772) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 1130517865746268182) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 104464343285782) (lf 3244363) (lf 3244363))) (node (node (lf 10805829783) (lf 136347495596056) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874309) (lf 1026920777712959542) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941709) (lf 16845832296) (lf 1941709) (lf 1941709)) (node (lf 3473789) (lf 972874287273410608) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074117765) (lf 900814492802809900) (lf 999890383050162214) (lf 11074117765)) (node (lf 783720904639398026) (lf 918828887084204072) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448785) (lf 109957203263560) (lf 5436448785) (lf 5436448785)) (node (lf 892989) (lf 8781442887394336833544) (lf 892989) (lf 892989))) (node (node (lf 1302673) (lf 117656804573268) (lf 972888582937837642) (lf 1302673)) (node (lf 12282388627) (lf 125351439925288) (lf 12282388627) (lf 12282388627)) (node (lf 14564376776) (lf 1117018059967381604) (lf 14564376776) (lf 14564376776)) (node (lf 3195173) (lf 909828289194442764) (lf 3195173) (lf 3195173))) (node (node (lf 118209782210711) (lf 1116987273641295896) (lf 118209782210711) (lf 118209782210711)) (node (lf 6644392003) (lf 9150611975841031946284) (lf 6644392003) (lf 6644392003)) (node (lf 125909316706469) (lf 1130534358689366042) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359067) (lf 999900282413105174) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 900805692213231644) (lf 1335331) (lf 1335331)) (node (lf 114362699776136) (lf 1035937872303685690) (lf 114362699776136) (lf 114362699776136)) (node (lf 17248936145) (lf 1130522267282505802) (lf 17248936145) (lf 17248936145)) (node (lf 3892510731) (lf 107762877513796) (lf 3892510731) (lf 3892510731)))) (node (node (node (lf 40134926082057) (lf 4295442443) (lf 972881984525893674) (lf 40134926082057)) (node (lf 90673421238059478307602444) (lf 100062672109608) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 46734814781461) (lf 9150611991234194735176) (lf 46734814781461) (lf 46734814781461)) (node (lf 3187075) (lf 7674728314962298044424) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 125353654517850) (lf 972885278631592004) (lf 5435957261)) (node (lf 1396180759362191382) (lf 900814488306401324) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 761941) (lf 1130514566271811592) (lf 761941) (lf 761941)) (node (lf 3244337) (lf 792721505279934484) (lf 3244337) (lf 3244337))) (node (node (lf 85232590831888008332066826) (lf 125351036928024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907571876035) (lf 1026920777310011446) (lf 125907571876035) (lf 125907571876035)) (node (lf 135255904018658) (lf 1130500274499485732) (lf 135255904018658) (lf 135255904018658)) (node (lf 3457381) (lf 972865490777735194) (lf 3457381) (lf 3457381))) (node (node (lf 10773096719422698307588) (lf 819740897981153308) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1679437) (lf 126450683035706) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 6493920521460625080328) (lf 974899) (lf 974899)) (node (lf 85771235426332) (lf 130852622024808) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 1335429) (lf 94567328481320) (lf 7969903257133114802212) (lf 1335429)) (node (lf 100617059360931) (lf 85769021030428) (lf 100617059360931) (lf 100617059360931)) (node (lf 121509793800333) (lf 112157300195392) (lf 121509793800333) (lf 121509793800333)) (node (lf 991351) (lf 101165808287752) (lf 991351) (lf 991351))) (node (node (lf 1400971) (lf 117653516058635) (lf 12752191558) (lf 1400971)) (node (lf 11879702699) (lf 963880277192015912) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568621101266) (lf 1035945568885194836) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3244301) (lf 7453178237092054122508) (lf 3244301) (lf 3244301))) (node (node (lf 10403094675) (lf 900805692213133336) (lf 10403094675) (lf 10403094675)) (node (lf 33539064422427) (lf 7896107278036934131756) (lf 33539064422427) (lf 33539064422427)) (node (lf 14966964382) (lf 1130488178797658132) (lf 14966964382) (lf 14966964382)) (node (lf 3227973) (lf 936853186030469140) (lf 3227973) (lf 3227973))) (node (node (lf 121506840682637) (lf 1117002666804314136) (lf 121506840682637) (lf 121506840682637)) (node (lf 1646665) (lf 1035927976699134006) (lf 1646665) (lf 1646665)) (node (lf 13355938164705535475754) (lf 138001058758704) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3408249) (lf 882796797167697958) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483101701) (lf 126450682626059) (lf 999900283486847014) (lf 2483101701)) (node (lf 57727112224777) (lf 8486466129995403804700) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 136347495645248) (lf 6375989319) (lf 6375989319)) (node (lf 13872496543863466164312) (lf 828753600028393480) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7526974222789667537028) (lf 1035937874786959432) (lf 118759604682840) (lf 7526974222789667537028)) (node (lf 11215908654132681310224) (lf 7114227752) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120901717) (lf 1026938369899003990) (lf 8120901717) (lf 8120901717)) (node (lf 3326231) (lf 855775198061051916) (lf 3326231) (lf 3326231))) (node (node (lf 10537312389) (lf 7113867288) (lf 10537312389) (lf 10537312389)) (node (lf 105015575691422) (lf 1035922479140995116) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789603) (lf 1130493676758532122) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 999887088273571862) (lf 3244369) (lf 3244369))) (node (node (lf 12819095707) (lf 117654858416152) (lf 12819095707) (lf 12819095707)) (node (lf 57729259970569) (lf 112155286831162) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 138002266832970) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 12349341766) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 94564040146955) (lf 936839988938145830) (lf 13221798021)) (node (lf 1417261) (lf 1035922479140667432) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 1117002666804412488) (lf 14027432137) (lf 14027432137)) (node (lf 2056429) (lf 909828288926007304) (lf 2056429) (lf 2056429))) (node (node (lf 1433739) (lf 125353654517844) (lf 114361960824912) (lf 1433739)) (node (lf 12416491669) (lf 136347495776296) (lf 12416491669) (lf 12416491669)) (node (lf 16644776136) (lf 1130480481410842632) (lf 16644776136) (lf 16644776136)) (node (lf 3260711) (lf 936853185493598220) (lf 3260711) (lf 3260711))) (node (node (lf 963870386419851398) (lf 100061195714584) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 14161633475) (lf 100059853570102) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 96767761621040) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490139) (lf 972881983183716374) (lf 3490139) (lf 3490139))) (node (node (lf 11208532131) (lf 1035913683047612444) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1117004865827602490) (lf 1663051) (lf 1663051)) (node (lf 17248690353) (lf 1130534362313244752) (lf 17248690353) (lf 17248690353)) (node (lf 109960491499544) (lf 107762877792324) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 79791760605869319544422404) (lf 5637619723) (lf 909820590197129258) (lf 79791760605869319544422404)) (node (lf 130303739125901) (lf 5637619752) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974708232082422267924) (lf 112156226519116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3252619) (lf 972852292208869384) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 7114276875) (lf 114356189265990) (lf 9731940489)) (node (lf 105015777091735) (lf 94564040261676) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820701) (lf 137997836943368) (lf 6241820701) (lf 6241820701)) (node (lf 3473719) (lf 909815095591780372) (lf 3473719) (lf 3473719))) (node (node (lf 86871888846986) (lf 109955995140120) (lf 86871888846986) (lf 86871888846986)) (node (lf 125907571875973) (lf 7527172402059630149686) (lf 125907571875973) (lf 125907571875973)) (node (lf 135255904018598) (lf 1130500274633703462) (lf 135255904018598) (lf 135255904018598)) (node (lf 3424615) (lf 855777398023864346) (lf 3424615) (lf 3424615))) (node (node (lf 11611185315) (lf 8412535038512355262492) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 1117018059967332410) (lf 42336231399437) (lf 42336231399437)) (node (lf 13651122103079349665842) (lf 7453151213295266594824) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 85766202163211) (lf 747687705076613156) (lf 85766202163211) (lf 85766202163211))))) (node (node (node (node (lf 1335431) (lf 9328607272) (lf 1071946878650482724) (lf 1335431)) (node (lf 1035923583015338118) (lf 8486403079600620503068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707800064226900869260) (lf 125351037141056) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974951) (lf 936836692550746120) (lf 974951) (lf 974951))) (node (node (lf 42333143932933) (lf 125353654517824) (lf 107764488126532) (lf 42333143932933)) (node (lf 11745452199) (lf 109958276907048) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568621101206) (lf 7114276948) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3244303) (lf 104464343203852) (lf 3244303) (lf 3244303))) (node (node (lf 12013723795) (lf 1116978477548142616) (lf 12013723795) (lf 12013723795)) (node (lf 1414163272302936090) (lf 900814490588217388) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6376071249) (lf 1130517865612050452) (lf 6376071249) (lf 6376071249)) (node (lf 3227975) (lf 972858889278636052) (lf 3227975) (lf 3227975))) (node (node (lf 990879889489084556) (lf 1035940071326973976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 40136939708425) (lf 8412679167994082541622) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 1130517867491098672) (lf 1941613) (lf 1941613)) (node (lf 3506553) (lf 999890387479543846) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630618117) (lf 9329000488) (lf 909831589474156582) (lf 4630618117)) (node (lf 10920940892388331929608) (lf 9150611967044938924060) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14966989007) (lf 1117019159478976576) (lf 14966989007) (lf 14966989007)) (node (lf 136905775325369) (lf 8191102041038283653128) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 253969) (lf 112156226453515) (lf 972885284402954308) (lf 253969)) (node (lf 1466419) (lf 1035945568885194792) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 1035953265466703962) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162395) (lf 7453250294686092181516) (lf 3162395) (lf 3162395))) (node (node (lf 30238650343447) (lf 900814488306286616) (lf 30238650343447) (lf 30238650343447)) (node (lf 21475369020) (lf 8486466138791496826924) (lf 21475369020) (lf 21475369020)) (node (lf 1876069) (lf 138001058578458) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 855775198732140566) (lf 3424597) (lf 3424597))) (node (node (lf 14966841503) (lf 1035953265466703896) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745161) (lf 125351036977210) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960495) (lf 16845881448) (lf 7449960495) (lf 7449960495)) (node (lf 3506559) (lf 12349341800) (lf 3506559) (lf 3506559)))) (node (node (node (lf 319495) (lf 1116987274916986924) (lf 855780697632538666) (lf 319495)) (node (lf 33538124898341) (lf 100059853537320) (lf 33538124898341) (lf 33538124898341)) (node (lf 941365585509941392) (lf 963880278534307912) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1941725) (lf 101164197412872) (lf 1941725) (lf 1941725))) (node (node (lf 1695879) (lf 136348502523988) (lf 122058542219358) (lf 1695879)) (node (lf 11946721428) (lf 7527091331768779194412) (lf 11946721428) (lf 11946721428)) (node (lf 12765570287955624935450) (lf 137999447818248) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3522857) (lf 972854491232124940) (lf 3522857) (lf 3522857))) (node (node (lf 48929945346057) (lf 1035927976698888216) (lf 48929945346057) (lf 48929945346057)) (node (lf 55530505183301) (lf 100061598400566) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 16845881504) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408225) (lf 972859988790263830) (lf 3408225) (lf 3408225))) (node (node (lf 11476983971) (lf 774704902110019612) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 7114227770) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1153052362329948336) (lf 138004682096744) (lf 1153052362329948336) (lf 1153052362329948336)) (node (lf 117656804573208) (lf 10738270278) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 900799099506311300) (lf 9328869434) (lf 104465954111536) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 7114014760) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775721031) (lf 963882476483821644) (lf 52232775721031) (lf 52232775721031)) (node (lf 3350935) (lf 7969930263337716285448) (lf 3350935) (lf 3350935))) (node (node (lf 10805715081) (lf 125353654567012) (lf 122052770775110) (lf 10805715081)) (node (lf 135802102669463) (lf 1116987273641410604) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 137999447851020) (lf 1826911) (lf 1826911)) (node (lf 3473723) (lf 6494001592850987663380) (lf 3473723) (lf 3473723))) (node (node (lf 15944730714125) (lf 6040322072) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 8486403093894271664182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 137999849930790) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342697) (lf 936853186433122330) (lf 3342697) (lf 3342697))) (node (node (lf 15369347237) (lf 85767544586268) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939109294114947140) (lf 918844280247222336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023603) (lf 720658412878348296) (lf 2023603) (lf 2023603)) (node (lf 85771235786780) (lf 765702103586127908) (lf 85771235786780) (lf 85771235786780)))))))
set_option maxRecDepth 524288 in
private def p31186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47f607a80f119e147ee69d81a71a4d47e63d186aca36b46d434451f7854a019c8fac2f5043947ce302833105ea0b628f8c2450b7629f28f6ca590b76295a8f4c1df04a9479e2ae8394a2b30bd41984d9585420cd267cc0c90d3e19dc36a8d9486670ccc8f38da4866733e4199865705560a0415091c91ad936c6146805f01921a7c33b83310daa0b8c1064cf9a2b233e26cad1c305c60cc26c3c2a5066934ce0d381429a430a941864cf986620b8c8f4833304f236948f68cf901e2016c6b682751b2a0a2c343833503860a940c98d871a4208b48e180350da619bc34480711b62056c17b8d32a3df06348e551eda3d2013c03191eb8d0e01f28f4c33323c6479e8ec8d6ca3cb1e9436051e38cae0a0c143809705424782343c0cf0d0d47860ec8254a3bf110c28b51dd8f461c6a8edc7a50d3947660d891d585360cd2199c3331b61472e04a8176a39306c419a4d73836e46da689c11502a11b5e3c486d686670ccc06e91c886670ccc40a8d950cb20cd406780d5036e06c415e8da504b2096c6b98d1305ae013c0ce80b4a3930cc417a8d8705ee34cc19988151b2a034414d8da504b2096c6b98d1305ae013c690807d19f2056c1168925048a24da8d9c7a50d4d0cce8ac83350666034406e82a50536361c6d2822d044e33e46b9804900f945660d88d6c902b025c8e5481388120fa2408c09922b10ee633e86d88667180c2fc8a5523920ccc0df8ddd0a161284529433394b2292440b91cb1b2a091c12483b90666168429788111026205452a91b306620cd417180d1054a0a6c6c38da5041a1b5433b869f23aa032407680f11a2633e48ebc04500f9475689d83db0cd616548e9c7b923a31eac3c151cf85ee05428e6c6d9019219f435051cb854209428e4cdb1238f0bdc19851c5878e020a8d9c1a523660cd28e0c0952381470e0ea820ca367069406b80e5236606ac0d48d331a9e470608e817aa37b032437691b58f461a6a8d9c5171bb944ee21b8dca87730ee41984ddf819e034419c4ddb83ae0872041c06301050ee61dc86550bf2375e18986448df3019c15281d7043d1a1e068833487730ee425186570caa18042aa85530df2375c2ec844907862c6430b86670f6a1a1c58a875d09d2140c2904dd78cae19542ec80572276377c1d58dca8df3180432b85531bbe17e48da8b2114b616145a991b30ae10ee632b86550c0217e46ed86f9237a15542a986431bbe015c59083b9077e375c89dd13b19f146fe025913aa37b195c32a86010bf2154c32191b586e60dbc5aa8b4910be2cbc1f583d91ba51be637c91b4a37703fc03e51b98892106a8dbc09502f546d68d98ddb0c0618042fc8d331bbe15c424e91b50906372a8dacb3f0b06294a891c617224546ce17a8db08df30bdc6d843339686140c6ee81bf0df2039428b43318666038419851b1855217248bdc0e306691be60df917b06711a1634286f8a35f07840f1860ca35b11d43a1863b0d071a0c3cf51ab89e6148a8bdd17b169e46542628948a34f1c1c19f51958c1e469c8ca51a9815a10928d3c4ff234b1e5434387b52347185c3345179a2f21bea8c1c2c705b545ee8bd91988a4b194c29291830f51191e3168646a33318b433686478626191a8bdc4ff23322d2c163917b23461cec34387b50c3e19a28d1cb3509de184c25184ff08ea466c27f85ed0cd146863b186830e1a0cfa8ccc4ff2331467e28b919d81ca0cd28cccb3509de128c8cc866b23371ed4343875d0a45466631685b90cda191417a8576a32f19b4321517b825245ea8cac6170c75464e3438706a3231c1c8c7c6870f6a462a8c6c1d9009e08128c5c6230cd1462638386f18f6e1bc28c3c521230b1cf48c1c7ab0ebd460622485d8a2ff183c31d50fd895a0e2c87e517d82820bb28bdc31305b51e463c885f68e7f1e6c39f46bb8d061aea3a7c7b70e9d45e63db8794a2ef041415e46818d021bd4176453d8c1a00a4015853c849b0a8412651758a4245ce3cc879b0ec145c631182ea894f184c253846308e545be00a802b06f945b6031810100f945ae8b58e7f074639da8b5d1631d020e9c73a5169856a459e36987a30dd945968ab8648a2c70ee41d08e7a80ff018c07f807e8003001c001800108560e84241838d028a4586390915f8f121aca8aec1b30a2d456e308854d03bb194c3b6879b0f59076e0ed81dd0c19456622183eca2af18ac288515580c6041c1e4807ea2a7111c0735151823611b224dc5fb0c0e126a8a7c1b30a25127e003800107460e3424f8450a29b18a4324514b81fe06bc0e2514981fe451e031807ca28b03fc03183c700fd450e89e913e839b045409c41c7839a033c0e3514181c2072224fc71b0f461cd224cc49f0bfa126289fccef09b233d228ac1b303890f9604c835107c9144628a80e30a2144f60d9843f0a2d44ee0318103078a01fa1f2c403087a0f9289cc653067a1ea43d58708a26f080c0fd802ea26b1874262863aa26713ec330513189d60f642d184db0ca61d3c897c7b70f4d44b630786390a8e44ae3cb876b8f561daa894c26b0dd3194c374878b0f5d143628684e3086a1992893c60b026e0b6a892c4e709b9448e31c91218cce447e3ca911d8f6e1ed288dc6070bfa15d42b782a704394466307858d098218f288bc60f0c3a18ea88ac2c122270c8c18d5111841608f231bc60f0c6d) (ReplayFast.packedGroup 6 0x143430282df066248d468e883d12e5481630282dea34f185c31c450d8a1a469c1988da7246a0b5c68e883d1309469e2868605234e0b7a8f6c60505be030c6a08d71012a045c0bc91b7026e036c067807d19d608dc6df51a78662228c8d38d408ea31eac3a8483d907a056c0248ceaa34f045c1ed81790316357a37dc60523da369a286c6fb0646143237dc3311a82025491a89610df636f40dc817b002a045c68e883d82b6357c8a48cea8df7140c5d440c394fe2a3c19180c314de143635386fb0f6e469a061d245107e483c0d6817b022e29fc5478323248e04ec30285f9018633541858d1d067e1c2438587ab0f361bf43cc831d126e17bc0ae863b2409030e171883f241e49140d6817b021600548f78a7f151e0c8c923813b159220f441d86050bf2476419a80d105120a94154830d067e1c2438787ab0e221bf43a887c1063a01f42fa85ef0a1a19a40d5850b0186495468280eb19cd491690792451a81492e3cd8798a48f483c91a9245a3b247241549244a46b350489f8d2aa42347648f1520f907e19646af8d35227e0f6c0db8d7302ee349468c8015034620ec49b925702b6337a3a4c7490eca1efa902c31315ad47f63d5873ca3db0b6c1ed8d3ea3d7040490651cf84aa362a8c9c33d23261bea8e3c6210a0e19a28e0c1b7067145a60d691eea28715ec896513f836a47026d4c0951b5136c604a8033006a341c68e8da9822e06440bc46a785820c72158c6a70f4a1a2a156c6010bf20ab419991f3056215c48f6450f9a76164c6a342b1a3e60ac46bd822f1b5d05b60b6850f1a950ab615482ad066934a65a4850b16810ace32a8657227a178a156c2b1102a17e430181a5036e06ec0df91ff066212841718db11b5236b41568a550a16294a156c437055a0acc6948d3f090e044492a4db196122c1c2858dac9b1b111c28b4d09a39234d21edc1171ae50ac692c83db05620aa48e482ab23d533e603186550cae01f408185e28ce701940dd91ce87b720541ed8d7323fe0ac415491c9249a19cc6aa8cf9045a337a67cc2a9051a017c0ea8db1084e17242ae9169243d0f6e15882a923924934339828d040e017c40a86050c06008c0158cf901c606ec2e483ed0aba06dc8ff812705ae49746aa8a5514b20ad41ed923499f30ac433bc2a9066919ce15882a9034a0cd2337c0ff038517069238d2485630aac922421580be0a3c67c40c3a4b2017c199828f23e618042fc925b0186493466f822d0af2358421c8565106e2b4c1098d5523e20ad2109c097054209540e78db08187496c8e3828f0362472406880d701ca0a8419881c305c605f4061821323c602cc8f783e9042a0ac407891fd19ca33748a18593186a0acc56442b1a3fe44fa10ad1ff1a8e34b4677811101e219ca061c0c1018610bc21a843b0872484467685c10cde1a4c10a8dcd227a374210ac3e91a120fbc01980a484270cc417191c90542039406b805f051e0ac41f6924f005635cc8ff80c90d3e19dc36a8213045a339467681d50aca0852109c05f2386084c2b28d8c85630cc417191c90542017c14782b119de363c078822d011e032490291c2a3f71e4c36a42b182fa0cc417191c9054203940d891c700be0a3c048926123de47ec2c982b1227f497c1168cdb19ba044433942b181e247f466e914315920ac45a3467380be032492f92550d3a08b423e867319ba146c360913f02dd47ee693920f249647ea930c09102fa06c402f828f24c2032434e869f0ce619dc37086b10daa4994693920f23f6062c93152658122017c14781d52386164c116824b04b6335a931cd271a3633940ad8142a4c303c40768cd6a4bf47fc02f80c90d3e19dc36a91c31a4e483c8fd8d8ea4bb089c1168ce0a4b7018c8f581b101fe070c03e9233002a46da8f5c06323d6196400a80450092011c6b991e319fe067c6a88d191a6a05fc1338227138d1a363c9868c8b83017c147869b0da6032421c8ced045a170490f524180be08b49205259a3e6354c0d891c901a2072a92bc0f700f935fe21c8d7ea4ab017406492070291494e3db86faa4a3041c0e5524f81e203b48fe881319ad342604c83e91a1210246e3524d81e2337a8fdc09123f634ec064869d0d3e19cc33b86c10d6205bc0a484d908fa146c6c9524b902a03a46aa92498362072a923c1a71a69491632b86550bb5490e0be816ea48300d40384dc59b0215946e251bd8f4a1a5215ad1bd056948fe17191c2a25f34e42b28d448f1b17dc329912f0f1948f63da8668a477183c8d187b58ca644bc3da5239a23a1da28a1d14319bd48de02780b4a40b481436a52359b0233bc90f80f122d148ce32c9231808a011c0d04813887a204a900c4350872371233fc725019219fc351467d8da61b64337867d0d121c8c900522f8d3e0322916c0c90d361a7c33786770d121c7c900d20100e948ae064838f0d3e48a63c9871ea44f1b643ad8722a44b110c28d5223839e0952910d1c71b59487e0ea820e9027024c409521d8696121c1ca521b8052095290cc2a104a9485e8f78d58a42b10e46cd52138b260d2c26c83e2a42310bc21d8d91227a364a907c10b022235cc69d520d808e01f28fac43d01cd47ce152806723e6075c8fa8d87241706c46ad52098f261ac2903c6b1240b1e4c34f5203a27a177a698c1a7035234c2900c007071d47fe046808f1a75)) (q (ReplayFast.packedGroup 6 0x71a18bc03122b2482a172c2e51b7a06c46b442e7a2b236b2145c68d0e6d0896018822523e63662125c2390756016c9164225844a00c407180e10b92157490789c323fe069402d82e5049635546af8d6b1ac235a414581bb075610dc69280c9090e469a125c2e5044a00c407180e10b92157490789c323fe069402d81af036234ac3618dbf1b6a36f41d58487086e19fc1c94225a41e00c44e191ff034a016c8f986c305ca357c6a08cd51b82362c6de81af05ce34ac06481110d3a08943d2859309b21b04370872d02e205bc1f083e306320c5c27c8663001a0d3c1a6878f04950b9e173843b087206cc6e4478f84ba1e32112c1a50d42032434f87930e3e08941718db5090e49523add2011b9610c46e946ed9b7a06f469546d98d36032236bc8131b6d1b0e8f38d8a8d6747fc69d81d506751a8621b8db4852b370414a8d7c806300c40d781bb1abd0cee8e6820e806300c40708d2b23923492173c4391ac100c66a982e724220b9c6a980e105ca49cc018833b1b82038c07085c90c0217e42ba433ba41e350404691cf034a038402d829508761acc6cc833b041e1b643ad86a10e4603243c780eb1b6e341c26c8d73186a164c6c546b3852a016c07886ec8cf7459c15b42e781c20b949398d53241e472469a92710d6500c690780e105ca00c46848d4085cb06cc0df8d5e8063354c0708031046236fc8e48d6a8063038409d92731aa6038c06a86590c0a17e432b86b3062200c41468291052a36646c58dc104aa35cc0168d070ba60fb46dd84211b6e0fcc26c8aa48063473c04681a501c6038402d80311b7603cc21680c90d3e1e4c36a867b041d00c636b82e705ca473c088805b0d86083c36c875b0e461e3c6db843309b200c23c7c0e301aa0fb46da8345090e10dc1ca46c381c6038433dc55d0b92370419dc5611b7d00c666a808d034a016c350867b0d8603240b780f102fa0cac018833b001e1c241a6834f0bef1eac3c785f68daf473c08881a500b61b5c10686d90eb61ad428381488daf038c07080d50cb2195c1468291052a36646c58dc104aa35cc0168d070ba60fb46dd84211b6e0fcc53146b38222354c070805b0cb2195c8e4833105c61acc6b184d90dae0a3414882951ab235546b68d7319fe174c6b2842107e62a9236bc05b0222069491186d90eb61ad40a484871ac11ace0d280e301c203541f68d61005a121c12a81491aaa1acc14886d7238549ce6de91c91ad149c61188d6a9aa703846a991c91af900c606780d5006200cc01c8d0724e236ca8e7c0e101aa073c0ea91cea4e3104c05b526f8826117a8f3c28b1b31089607180e101b603546db83ed1b6a00b41a2848723ce0892933c55d043d488e07080d5238608349118d54a27710ec89d5211846236fa376c0c90d361e8c37682b6a41f06b40db8d5ea3b7003c06491db0ce135be6b78d8923c3025c8f051f7853a17223cec1d90f391c5e3c98716a34f1a8c1c987258e0a1c926b9c09304e6094268ac29d0bb13376158812e9387025c92d483da4c60d0a3cec09704e2094a3ccc1d723ed1cf634686968dbb139c233850109b91a0e033883c8a1b06dc8ea40c38a1a334c06192670d061cf466e423d8dfa08f436e879c8e7b44fc04a86050bf2195c0d691b723de0074908831124b60a0c082829901ce18ec10f46fd8c1e469a31dc5c502ef18042fc856e8187334c9078cd3227e0254061850d0c0a180432b92730d06081431d8cdd035a05dc0c582db062627146208bfd19922d5468a832924ee1c243d586fd0e7a0c742f485f50aa60d6c65584e908e51a0e89f86050bf200a40eb8d73062118ee66e80c319a6185c307913f012a143430286010cae06b40bb818b05b6154c341870b0f361e648d3863b047208c48ec82f51aed1a0e341926e8c7718142fc83110c2e183c8d3863b0472160c68a89c31b32086c8bb4d1582c2057c68a468386b6183c9389277186a308c25f846509d218ec3418472a4ef0ca493ac2af068549ce04a8659002a014c027817902f606b40d1527192e62614192833ea4df2bf4587926d86460cfa935c299057949a6191833ca4cf334c907c0950c0a33740d6817703160b7a8f4c657050e0a146d4c29704a935463dc8d198f561bf266eccd3227e143430285f919ba0c2c1868d17836e361a66eccd30a1a030c66e8973130a0c8c19f89bd12e61c2438787ab0e221bf43e0831d0bde140c3344cdda27e337489f80950c0a17e432b8d591a4a056c68c83db1b52045c188817b0532033c8f482bd05ae0a1266ec2331a4a35440ad82d71a31334e69a8cd31a2e483c66e926580c6011c8dd51eb80c647aa92fc7390e0a1a62907d20f1a9948de07d82790579483e6698d17018608dc9078d3e9a6f024c07d8279246d348e8ec8d3c99a734fc92f8d3719a63374031804900fa034406783351a81334e669850d01860c4c6918973130a27141918d4105ea34e41168231067a469c931d24b0e15348e0ad8d231a6a06bc17d8d39045a34f4930c1050395497e094860524bb07a416f525b83be0a7c12a524f85320872926c639248f194c3cb87ab0f511b763c586dca36b03248da8072a48b005402281a302f1483e16b8d36a3db033c06d920ca35b140c26e4ddb8c1e119425f84e923591a0e3418742907b0a646ed46fba2e6148a286c6fb0a1a0b5c19891ec8a1b) (ReplayFast.packedGroup 6 0x1e4c36a805b045a371c90f45bf8b7e1a8c6c545bf85ca36ea1a6c2e5042a05b46cf834d0b7e17066cd91f31aee369430085f90cae15942bc8cc517de2b1c11485c10482164c1228d9d168a204c14145c19b120a846b745bf869a0b9410a8d9f00620aa422085c9067218042fc857505ea365a1a6c2151b310b9e116925885cb112467d821580620aac17382151a120d34172913b0f0637221a6cd09084e0a6421b834d0dda174c3ad434d8a2e375210ac2e7053200c46a982150b8247646b98daa842b0b9c14c8031066a36d46a982e70532270c0b680311b260ce48ac82e3060a0d3447883331a5a16fc28b8214869b364c173803105320ce418282e31aa6270c0b6808d00b60d341998d2d0b7e085421f84431b2237341498da68b7f17e430184ff094216fa696cd9305ce00c414c8339060a354c4e1816d011a016c6978d270dda0a4c6968da781920d3c6e9869c8b7f02340888487196216fc92a434d811a17e430184470882369c2508d911a5e0d3408884871962091c92a4d939aa60b9c14c89c302da0234018805b1b26174c6dd4da7888e11046ea4d938f1e032434e87a50e5a362c6dd8d250dda0d3c6db4d539b4e354c22482e70532019c0b680310cb2195c6af810501ce024c04c8d07084236dc1f988c0869f0d2c1a74215842a364a6e0c5071961354e6a98da785ce00c414c83349aa7369c2248d529b4f369c6da4dab835236f26d3cda7088e0b9c14c806702da17e430185c50446087c17d81d7094236f46958dbf1ae2121c11b8aba85cf00c48ea82e69a13109c21585171ba123c62e98daa8e3f183c89142918522470a173c16d00620b9c6dd81090e3e109c478471f85ce1c7c47acd831b791c7e1738dbb021205b401881a90e3e23c62e98db51a4a35f430085f90aca15e447888f5198a2fbc07382971b160ae41228b448e3f0b9c6dd8d7d011a016c21e84411b6e36d414a8d2506961594064869f0f261c7c1c783ab1b7d0b9e6e087831afa3704018851702da023422384431b6a34946db8565069634241738ddd8e3a374e3d2872c87d302641f44dc19b8236d26e8c42d1b91372e15d80e69b8b04140e242e7869e0f746c583f305ce341a6e0c08d00b610ac1d28dc10a1e0a546de81a901921a7c3c9871f0a0e0e341c98345069635b46e28dd29b830e94215808d00b636f46be81a91b82349414a856501921a7c3c9871f0a0e0e4a6e0c42b02da023402d84451b6e0d2c6e08d091b8f158c6df4dc18e3a1c7c3d287930e5a1a7c1ee80c907e60a446d6cd0705ce362a6d1c0d3039535a60649207028905b60b680311ad2145a6c1cdbb227a357a2e0c1690b82357c18283389a7f0a6c69f4d73a27a47646dd4d6d81320fb26b4c16d088e10fc6a9c6550cae1762698c0670532039a287c6010bf2143a3c1c031084e145a38dc7830f561ee4332450f853a143a36bc0310a2d10d621f851a82db1c6c281816d1b92354c36b8dbd042a488469842159bba08541498439011a016c0ea8d5b0aca10d419d46d781d603cc36b4d6187de11426a9c5031b26354c6de4435845a368a0b6c50302da03c46b48da323b236f2173c2971ae505b638d85031bba374421a8dbd1aa6364c2c9816d042b0b9c6c1416d8e36140c6ee8d531b2602340b48d5b1b4608b410a816d14fd356e01891d49aa700c46ca46c184b61b046884d3f8dda47646b246ed813210f408486ed07d934961998dc09a2300cc0534cd5845a085238dc50319aa1c6a33dc22d0cf53426214805b06960e941c7471b8a061c6a33dc67b2385341607880eb1a0906960d280c899ff1e8c39a845099f7195432b85e299ab0aa46de471b80620cd46de46ed8042039a370c09705460954016844507d91a8e22086010bf2025c92d82a30a1f15d42e441a58d3e1a3403a4031a41e069407880eb01e600c469e8cfb1a92204c2e9850e869b141c5f143179386362a172cd9b0ba6371a018c03105ca1c6a018c71b036606c40d781a501e603ac01889c3062e1a8c6c586030bf212846de8d2b1b8236ec683848710260d3465846a38e3606cc0d881a501e603ac35146d79a22204c6ea46a39b7a36ec68384d90dad0c5e38d81b1034a03cc0788dbb0ba63662112c6a3019106960d2822505cb06c46da42259ac206969078031138647fc0d2805b044a0c5c1728d4f1a761b8414980c8869b164c6db42e58e361bb41128031138617e430181b103660b946c58dc1069a34ac25084871b6e164c26c8cb08f1f362c1498dc08ddb0c5c112920f0062270c8ff81a500b604ec0dd86ed1b16370414980c90d3a1e94396834d242636da1a6d20f0062270c8ff8317034a016c1128dc11b160a4c06480e301c2036c06a83ed069a0d446d9471b9abe00c48ac8d5a8dc30c5c1128031241e038c07080db01aa143c1f6834d06a2350a360c3ef07d119fe0ad81448cc7033c07082bc8a1f00c44e1920f0877030c1f0c50f1a9d0d3e2c983e2869b1a7c3c9871f068a00b402d839f24ce0e3a18cc2e304390c5e1128439086e37740d98d6c844b08942e98317086e10ac6ea81b31ac90c5e018920f062e35048ac8d3e862f0c5c6df81b11ad50c5e11280e301c2174c2e4855d241e00c44e191ff034a035402d83ab05ca0c5c6af8dbb035e34ac088848707261c6c38e87a30f4a1cd4360845107de0fa46db84d92486))) (q (q (ReplayFast.packedGroup 6 0x108c0bf83f713c50c5e1f08317020a49aa1f6c1af01cd0f86033804923750f6e0eb8204869f0e8c9154317a3ae0a12062cd41018a195432b8db71abe0d3c9018316869f0c5c0d98d8c862f35f46de84d91b3200c467582e51ae2089c18b8d991ae2195c6c5828104b229521a6c2a30b910ce6031804901010cce07f81ca862f03fc031809705ca0c5c03e4319835e072a18bc017008a47a412942e7808a018c92b42e580924522159c04922d9084e00b807d010d03160188ceb018a025c14b821304a90856084843f01cd084e080801f002e01f2062cd8b018a08542fc80310c0215e46758db71afa36d46928063020215942c982b305cd03166a080c50c0a17e418886030a1e084c2508db71afa36d46de8d2b090e13645ce8abb0416171465742b397f205ac520923300f908561f08cd2818b357c0648065018903260188cea8187030c0a840c5a29648cc8dd40c3802a46ea043c03119bd01ae02580868063085418c821500620b9404c806b02f600ac8ce83ec80d7085403580310186365469d40c3856601ac69e8d39045a0b946a280c9018e02fc06282150186016c30085f9062e0ccc2bc912f23e2295c90f91e30cfa204c1d28d4885cb085401882e5012a05ec014921905ca00c4159821500d6030c18b83330d3a0ce48f791e3055a0d342c9825b1a150d3604a803102f6042c8e5817d042a0f6c89f82b3019202fc68d843b1a4e00d40ad8cdc867301ac0618d550b26358a18bc31704290b9610a80311b2a085401886770699084e223850e8193085406482e504260c660188d8685cb085401880f305ca34fc33d421381920264018821302f600ac1f680e50631084e06482b3042a01ac02d86010bf234e46a28d3d045a0a342e083330af210e42b286b3106e084a064c2150062361c10a80c905ca143433d42e581e208540358d231a69032610a803101920a2419a40c98192085403580c305ca16f419942e58192109c1728095006205ec00e91cb042a0f6c15982a90cfd032610a83190542032404780911b1d032603580c305660854172831905420aa434e833300b6032434d87a30d1210ec2c98cd51b010c66018833504290b96159806b1a7a351c69c82e5084e10cc36b8d4a85cb08b40358d4701220854018805b0192084c34f834d1a761e4c15486d5247e0ce2159cd5b042b01ac018805b05ca350491a8095227e05ec33d80290056042c08b82b31b6e0fb41f58db501ca109c222843d08860fbc10a82550f1e36f404781ab069e0322159c06b246a350404a803102f6045c68e815b0216007401482e50cf6030c04886951afa270c6c586c30b26349415386a1063206ac6de82b31abd0c6602d831901911a862188db48633016c34f87930d620c640a14695812201ac91a8d41012a00c40bd81171a3a056c8e5817d05ca19ec6d88d9924821a2c3d286950d4206ac6de8d5f1b0647bc68383f301491a861728d9900d648d46a08095006205ec08b8d1d02b619ec92086890f461ab434d828d0122042c02d80c9028a109c219847d0a3636f21a7c05b0d361a7c3d187930e6a1ac43508d2f069e3752350c3a508a11706035803100b611143708d6d00560d448db8d431a7a351469c8d3b00720e7c078822d00ea1a243d186d30b82487a34ecd9d1b12164c6d2467f8caa195c07385e30cb2041c07e81a28cf700c407892171a0910ee04a803102f6045c89f8d891a36349c21d8d748b7f0f6454c443b82b64902172c06b018600c402d82e51a8248d4692809502f636c401581171a3a056c21d808f0526164c6db83ed1b6a109c21e84430b7e36ec6de83a5035646d221dc215052e362a1a6c06b08750b9603580310cb20a742e985bf1a8236ec04a91cb02f6007408b834d00d648d46a08095006205ec08b8d1d02b636c402d8427088a111c6db8dbd1b6a0d2c17245c18ac635321a6c34d01cd16fe035803101d603cc6b28d0d23de35221a7c4870cfe347a1a6c0fb020a068a172c3a5090e01cc1c6824ba3ba1a2210ac06b006235046c58095243605ea0b6c0c919fe1a6a035c16d042a03c4079806b049635646cf85c105524722125cd5b00d708540788d9905ca00c40b6821501e6092c6dd834d05321bb46928db70b262b240b6821505ca092c69280f300620d3414c8dbb0dda36dc2c9806b13790d36172816d042a03ac079824b1b76341c6928d7d102636dc2c9921115910b9e6be8d250c0217e42bc8db50aca3312172c21501e2366410a80eb1b59092e12585d3042a03c46cc424b842a03cc6dd421582da085412582e5069a0ccc8f982e71afe08b42df434d862e0b9612582e50d4223d2173d2151b49092e0b6834d04960d3c19991f305ce16fe30085f9159216ec2bc8ac6869f092c18bc0310ced0a5602d867a849736d418b824b05ca1a8c046805b069a085414a89c30d86032434e87a50e5a1a6c3d1869302da36ec692834f1b6e0264409843d0d82341a19dc47d0a350c5e18b829484970b94351808d069a085414a89c30d860a9c6dd84410b9215746da824b1b7d0a566da82e50d46023402d85bf052a032434f87930daa0d3419d8d7d1a4a08b42b2921e867716fc14a82e50d460d34046805b1afa362c692822d012e159419d81cf04a6095c15a45bf85ca1a8c2df8db48d47360c6d545bf8b7e08548f3834d011a016c0648d7d0d3e) (ReplayFast.packedGroup 6 0x1cfc25a84e50cba197c26f890908ca11cc1ad836111fa36ee2a985fb0c8536de28184e70a4536d62d08d529b6747f43b585450be211ca6d8c5ad0cc136b60ff82de8e471c8c4794dab83fe15526d4c6330941369e319830a9b4b1eb43c0859a9b3f181c2aa855300ae0d4c1be4d9d8f2e362226fc4df09de236a6cdc5350aa51cc63bf87309b3347f428387e78ebe148226fc4df098a1f9a26fc4df11e5365e29b802e9b271bec8bf44df8c2e023404885031ab6137a6c8c50309bd363e3a98d8b8e7e11d26c4c61722fd361e3af876123fa360e92584750bda45fa6c0c5370a6a00ba6afc4f31abd35fe3bf87a69afb11242904d77896e11cc1ad84251aeb11242944d738572372a391c4e90e4535c6931833e9aab167c6aa4d6fa48e18da6b2c1d9049d354e048808f1aa520de0f688369ac7492c3c24d5f811a022c19581869ab71d4c6acd24b22fd3556048808f0b5a23f44818d538a5e166a391c46509c10a8615091c08013017c3919229077248bc004820e9a9b024c07c80e69a97014405b4d49a37a1c726a1c2391a830d2c1d58d3f871e34f612580749a6b0174243879122c20522699d1f90d2534be01c80f104720edc03a4d2d80720e7c1c7824b00e534ae02280b69a4f06d408e81749a4b16dc2114d23836a054268fc117035a062c0ba4d1d840a0b2416d4d1b81de00fc1fc80a68b9b17343304d1387920212688c0930341343607081ca99c71e941be4415832e338a13dc27b0829335e66b82109a130b1c16c4d0785360af2682c03307620fe40398cff8e7a029267bc1bd02a133d62d785d10cc133ce8c4833c99e3004c8a34cef853a0af21f6c06507d917562eb85d50cc133b6149922e99d7042415e8ce981ca117a673c2bd19cb16c41424ce38bae198210ac29b037e085266cc1bf19b1338609c811905b1337e1a3838c99bb1e941c04cdb89ea194a66cc2a922a5335e913839299ab043c0974cd387f20292007c14522be003a112c6d9044a1a243928cd283b7076c1024cd380ea001c1c64bf988e204c2520c68d00e9278e024914691eb0d1c1c74415882a02e2478c70f0ca5204e0d881c28f6f115c2f147b383ba152a3d8c0fd082602e23d5c6530f531c3c19f47a586aa0d4c30647a3808e451a3cdc7af0ec61482187c30f02a51e4e083845e861f18cc1844307860e17fc1874295851a0a5233ec0610cf9127e215849e8f2310cc90e478b811634423c4c3bb22c501d602d807480e3016c038407780b601da039c05b00e501e602d80788a9318442a4454b8c22152a106c05f0419029e04580a68153022c054416f811a05ba0b8c08d02e10e460308390871f01841c740a38116028a1efc09107bd0e36030838c872b01841ca439380c20e4a108c05f0421083e02f820e829301740a4414580ba05120a3c05d028d050e02e814287bb02441ee40a58116029223bc61308ed11ee309847a88f3184c23c44758c2611d21f1c09107c518e630786388c7b183c31e44738c2611ca2a6c6110a99151630885448a8f18442a3478780ca48323bec79b0f211dde3cd87768e8f1e6c3a346f58f361bd236dc79b0db51ae63cd86b88edb1e6c3b647658f561ea2372c7ab0dc91b1e3d586c68ceb1e4c33a472b8f261df2368c7930da11aa63c986a88db31e8c36c47118f461caa387c7110e1d1c0e38887028dd71c4437546df8e221b7a365c7110d951af638886bc8ec71d943b147578eca1d5a3a1c7650e851ca63b287288d931d9436447818f161e1a3bcc78b0ef11cce3c587328edf1e2c3b7477f8f6e1e023bac7b70ee91c16382877e8e731c1439c47198e0a1c623a6c7890e9919c63d286708e2b1e9438a46cf8f4a1b3a329c7b30ca51ebe3d886528f531ea432947a78f4e194a3d6c7af0ca519e63d68652801f19e400746758cea003a338c671001d0a4602f82908f1f044402e8d328f07019c927424d812e093205ec093017902e604980b8843b019c10e43e781320f9a1f5c09907d508860338220843f019c10f422380ce088a12ac09704a9093e04b824e84a3025c1284253812e094a0a8c06502a1055e032815682b301940ac408580c6021205bc093016d02d604980b48177024c05d415580ca05520a9c06502a50206031808082eb02540ba4179812a05e20bdc3d702f51d6e31491968e6b012c8a2472d806233d2376c03119e51b5e0188cf08dab00c467746d3806233b2361c03119cd1b060188ce48d7f00c467146b380623382358c03119b51ab60188cd88d4700c466b46a1806233da2dec0650b791a7e16b90668d3b06bc0328d128d3703c4920469581f2072a33fc065035e054233dc4cb0c56190a2e0cea502fe3bda061c065035e030a2dec0452375143e2db841a8877064c0e343e18a0e2cf2109c07d23b2021a0bdc07d05360cd406780db01aa47640bd82131b510c5e3d186be82f701f414d8335019e476404382bd01b6475c32b82b30509031604580ed04ce00f4051407d818a0254018807d035a05ec00e8015237633aa03ec0c5010e10ec1f080630cb201f492b80cf062d10ee08b91ed236d109e0188ce887c3011c04a865924890c5e0d191ca818b35040628d5f062e36640188ceb01fe270c6c58db700ce196432b82e500fa35c41408047008a48cc02582591a3a341c1f08db2862f00c467580ff1386019c32b831687c3)) (q (ReplayFast.packedGroup 6 0x18c39680db019a01940e28661032a39747a7815b1e2521ae06d80df0a320194435924111cd440606d80cd03964aa418992a49f3f036c066806703963e7a87ad0f521fe158488050f58ac61594887505580ce442c87a856320a9240e481875ca54f18a43aa47d98fb24ae43e684a323161efc3b192a70fb94ae606e80db00ce019419a83068fb3128c32087d906261f323ecc0dd01b6018c1718337231603243df87630a42139427886610b5e1f6295bd18b256b0cf4959c70f0f814ac61138e4ca55f104433052ad9c2608bc70a52ab846208e47c852a980ce018c7cf8e2304623fb2953c4ef0a4148460338063242137be7868def04623bfa1c5c7e50faa0e2c3ef52a58f9220b40a08818a54708b411490009b8f16d40ff8dc705b14a860338065058e0c3294fc067253b14cc2ba508180c639541169080a4b320b406f80dd01b6191431683370a32496294dd147002e0872347c68f0e420e941c6800700e500261468008841f19f41075299a3120cfa94bc34707360e32520ca410e6d4a160229284a38b012c8e252959f6208b47d04da381c6368a949c0d301a21722948c40d251f0d441f3528d851e03b4917528ba35e08720b8c4d902e14a260d3811102914a1e1ac860c8bc301541c145dd8bba196c2f0528581ee0202941cd710c794a0639f870a91ab1eb43c08594900b23540958804a4ff019c10f802501cd49f63cb876b0a8949ee319860ca4f3011c041471b8a5e15122a5c71b0b2911be2f8846f0a9549ce29985529b9b15542a980571b9949c63198496a4d7139c28184daa4cf16dc0598282a4b70dbc1bb802ea4b3141c84d52579c6e40b41cf902ea49f16ec2b35247a04240c42c9903aa48b183c26084f31ab11e3631285310f19467627786132339490e2aa860905b149060a08f4ea47f009410e52139baa148a6decdbd24254676160919ca46b4474333522d8b4a202a915c4fb0841485e2d59216a44f1d94911c7970c7948862d1885ca43f024c04b92018b6a480290ec62f093933c60658cf09ab3356433c4ec784c209647634ead9d5a096c80152078a5e151a776c097240e48740bf8eeca43b024c04b8e9a9b0713bc6c1521b8cf248669258d889b07183c25b87af0cf21d0c6c152178b4a232a90ac3d909b5484e25c917d88ca11d2313c62722f948467758deb04623bf2907c65f033d48363c086fea4171eb43b78544a40f025c04a8f66a4071e042cb4d4188623502900c1ff050947fe6bf85968f6b1ed4333519d864a46728f9c60905bd47c604980951d3f3da4779817f1d3d47be68c86f28d031a043dd51e98e861e7c88b51e7804603540a8477d8efa1eea6c5cd8b0cf1475e6de84729adf183c6b751cf82fe3aa28e6c29f03be087a8e1c3b7046e150454d51c18532459a8ddc051017146d65598aa306be2a528d3c5a50b761d943dc914aa33b169412287a724a60c6a0f2c1e503ce18328b3c1d7043d0f8e218834b072a37741f15163847240e26f0c0ed1bc107be11481d103dd454e07d82730171452e30f8666a28b041489fc1b101cd44ee082912f8366039a891c02b027143a68958638a0f30ca419f507580ca1262833c52f0a9534f602b8cdc8bdf14b42988bae856304bc158807285df10ac1d28d3d07250ba617485ef05dd405e01983f301493b8614d833685170a2c2284edd8e7a028a6eac7630f5d2fe60218bf88247048c8db4d6980ba35a26e7c057005d372e29c8dc38c6218326aac4390abe0e3a6a9c0fb017109f613e819305bd343e88b911f0cd1242627d80b30345240e88e866491fb27fc1958bb891e714b42a348e988c6129423a48db8ca21294463c5072336471a42dc7630f7d20de39f87ba8eab19b432244df8c2e376a13bc83711e6137c484808d0122139c6c887530eaa1cfc3c088db08ca355442d88fd0cda137c48482770cf6190c47485fb094a154c45ac35b08e5216e42d8091011a23cc2738d910eaa1e046a9890290b71684481483791e6128c046809109ce140c6c887510e471d7c291441986460c7a207c5b10cc1102e3b68784880336f423d43858b5a178a13bc40104ee102c2d685b706f70dec00c8384881709dc45a88db096a1c8c26f89090116102c6e88d0e881722d446d84b50e46448a13bc8b511b612d439184df1212024413b836111fa16b46e788b511b61c8c25a840104ee0d8447e85ad081e0d7446384df1212022c68784090815103e26f8909075e19b46ec86608817023c83c82750ab509de45a88db080212d439184df1212022c0478dc31dba41d413b9102880322d446d84b509de1c8c26f89090122022c42d8dcb11fa0d842d4840b1b8643a476e91030122022c20788c71206113420087311aa5102e6e588b511b612d4048808b106e419c02b83850816106477048379b9623f445a88db10b612d441b809101163abc80b8051081a0e126e5c8b511b612d439185ad1b9644bc6ea90670aa544be26f89090c02440a833c8b511b612d439184df1212022c02b906722461034687cd0f2205448e26f89090122373e6e791038cda1982833c8b511b612d4048808b118e0df422683511dc2440c77bc0fd01713756048808b1d5e405c2ad8dd180a210346e6c35106f9372e26f890903d219b46e4c6430bf615526e3c6090ab136f63a187ae9b7716b46dd4723811a024439188f30ea6) (q (ReplayFast.packedGroup 6 0x4b7a004c8cf072e35a403185771bca37c4031802100220df42018e5708260fbc72f834b00c6019470281ab00ce38dc21b842701b6016400e85630f221c746e983dd09b2383c0ba85d50316391c6f0822f001137961cb802100220df40318427056a4b0496d866d09ad233e0318de51bea233c72c4df59bca0e944324de580c6395485383bd215535a60318427072e19746f28d6925ae3c3a6f2c063084e197496b8df09ad30e5c010801106fa10441d288cf875642d230dc61b1caa0ed484f461b87520e6c72944338c3645fa15ac433056a15dc27f9075072e037c066845f0822233c7cf80631bf63c7c1cf8f1a919f0ad432c865f072e10cc06f80cd08be19749654433856a15dc27f9075216637d42198d6925ce3f6c1cb80651fba0eec7ae8481119d35a627f843320ea0e5c6b48fdd08fe233a6b4c4ff20ea019c03292e9074a414c7b082d7090e4064114882c8867036c066819503890ad62bb904b056a10cc96c806325c910ce27f907500ca442471d843307763d7484684811e9510ce4358fda856b15dc8258de5056a3822001c0f1045a0a3436c8d690d12000c03842b589fe41d4791806700ca0ad41d5909320b642047b142b589fe41d4791839701be033422f806700ca016478f908f1ebe41341df80f1035608b41468403082643c476f809108660ad413390149c133794825857709fe41d403380651c1242a47a69035210642062438f4b845a20b2704c57709fe41d4033806507523d2c8179081090220b26f2d04b0aee13fc83a83971f3e0e5c06f80cd08be019c032806300b2392c73b8e091c7a10dc0d58e85073a158c1178e710806104c73e8de50f2203b400443b3874e0ecc736511981be03740108d6d239201f2791c3971f3d37d66fa8f231e3e0eec78e4f2387520e947914df580c644646fa50b3a5c24bac1d483a521654bae85483bb214d412e031904b25b24b4c972d16b1cf54b66031910922d64b941d08e80a0974b642ea43bfa09643941df90e6a0970ed482550ef873e0eac1d490eea2130ea488452e980c63882973c0631c394b96031916b1d0944261d283ab2211405616b9014a5c7469437e52d78042004496b52e180c6395472d83a11cb14b7e2c08834a5bb39ec1cd8e72a5b70dfc96552d981be018c0108d6d042545f6274917ca5af0e041be85b325954b5672f839d1ca5412e1db90fa9c77019c8268e3b20954b4e96983bb077a43ea969d0f3077e43da8c7d1fd08f53c866fa83bd1e4144666fd83a11bf1443e29785a10a8d15de2bb910f08ee463c293876124961ae40b387c922321faa968c5330aa94b3e30385fb09394ac69588e40a59b0cd418852cb803a00448998138a59314b42a252af8b9e4aba2bbc39701b603342bb92c5077e4b240e58fdaa59311dc26b52c790d63f3a962c86b1fbd4b0e4358fd68aef0ea41d5839708ee036c06684d703963faa2b9c5770bf615ca960c3ab1e29429685283b7073e42aa852d09f07564292850c39f21414afe033902f046242aa104c08b0066029434b86930d1a482436c80710412050a7b5cf6b02fe3a8a95ec0651e624ae60ad8ef4a5531b3c0f952418c2e19928c7c4c109861faa7a7c0db019a072c70e4e798b6e02cc212437f804200442d785ad06fd219e1a583dc8fb3036c06681cb1de11c8e8278e5488ef3d3c25187d908ee132c87a87230a3222ac95d918f0eb9146606d80cd03961462432c0631caa0e8c72f472381b603340e588650a334aa492044778a321c8c73c81412572056c7a784a30fb2112403184cf079e0d6c23b90f510cd11de231847723fa1d7c95dc4ef0a4539e695c87230a32056c73c8f4f09461f642248063115a0f3c467835b09de3cde291918508f534fe00680051a7d146606d80cd0396037c03285191e6d4ae606d80cd0396037c03185191c4539e606d87d901be146473c52a9877a49661d28fdea483018c71283a31c391c8e3ec8723221f239c73c47239e9e128c3ec844900c61f5426583cf0fbe1f741ad846309de11cc8fe8722a20316b42a950ff807201cc82ac3690e2a1a2a09fc4e7247904f609f813d23b5413e1d283b1213d3a1e34491dd071939e60318e8721fe0ef473c4e87874a0e8c7434f4fa21e1f6422480632202239c827905500ce3d3c82c510fa0aa1f6447380631d060e9487c510b88c611ca880c3d31049415682787d907761124031905502be0f4c3ea50f58c5a0c4c950505581b603340e5806511ce3cda827c0db019a018c0e588e71c4534b61a38d2c9c77019c03183a1077638ea7eec4a5096a22b2705ce0b1fb91f6647387d89fbb1f5425a87dc9f3b019c7ce4f9f9f3e12c426188ac9f3f1f5425687de9c1712e426188aa8fb31f6470580db019a072c7f44f4f84624432705cf9f1e9e120c3ec8e0b02be1f24033904f046243fa705c06500c63a0c70584831cf13d3e7a780db019a018c0e58e229e9f3d3c7cfc0db019a01940e58f369e9f01943ec849901b603340e587df02be3fa2789c5191cb91f6647387d89de3019477880631c2d3bc6778815b1e592026899880891cf037c06d85168fb31f6443588e725523fb47ee83ab1049239e0318e2290d7036c06681ca8fb3037c06d80cd099614643ec81cb00ca440479b47d98cda1f6406d80df099614647cf92b9254e21ac82a90f50b96239c954925891cf) (ReplayFast.packedGroup 6 0x45ac23284b71b1d488629991c8a3bf089c2b351cf8c56132c24b51c98c5215ba649c5030a0e324a825c4b92095469625784c1189945ae232926aa28b11ac3064e0589ae125a3c4ce050f113f7662b8ca91fba326289ac46b029a36a288cd147079d426e2818cc88a17142c84d416d81ea05b2884c12b1bb543f625b847aa1e345cc29450efa34a45fa859c5310b761672852d1c710b64aea84fc7810f7a199a847cd71222d423622b8373079d42061bc8424a0d71d943cb86fca0cf12d425b8c6ea0a7185c89648ab801222aa7cfc6111f3d413625a84b7094a3182825c4b5094a263280cc4af134940560d681c89fbb16ec87e4fad9aa2199a7cfc5a10a5e3692790c4c52505343e3118d0e9a8710c46a14133808604ca368c57b0da11a3e079868e9d8f03fc0424eada5564a5273ccec71d593976045928c85df03cc1774d35835634d214ac0f1052937962d08e5c856b043c15a4de1807a37920eac05f03a9364614c929a877f43bc1df4171835205c20f7c03703dd334e0778cd285370a6c8a24d4f89ce36423dbc5af0f6d34160778d048f2301843c841e183c23c826a3c1b923bd351627d8e789a7706bc0a94d398b42419a691c0f11bc123a627788e88f170474691427b81fa09ea370c0eb0f1515e604680911a8e35140478d3b138634e43708d4f0c0217e42bc4f6182f200ac8e580e31ada06dc03e4f5f8c1e44d27aec5ab244115e62b2857904ed3d3e0eb821c9e9715fc0f685a911e53c8e14c8222826711c40994f2185e2088278fc1d704413c4e07580a50e7a01d2787c6090ae9083e078820e9dbf182c1864391868e0e42107cd3f041d3b7622381bf0a2d23f647e8323064e283a751c323064e2842513c4e9144d164e85890b90b2641aa72ec36320cd289e27b84f5144d395e8e78f6e9c8b269c27689189c1f18c4299856e9c0b38148b547899c0a3a043c48e849c0b44249694df986c60d845494071806601c2695c0f71a5537de30687a51bd314ec017407181d63b740384de7824a46da339c11d0ce5378e2d882bc9bab0a6410f4d698b4e1512368c6190a5a49f431c400980ca018c0048df70da221ac6ff46d1875601944358f388a3313ec0d141f18d2e1b440f8438b858e0b7a004c86b071637dc1d5839f00123f5a1c5cdf7001237a21bfc18d016d01660a286af236604ca00fc4e908ca11ca004c39700b2007c6fb80090716056c404802100220e041be837f1ad21464299929f119e18fc269480980c64464043451980ce018c28c88090ac621ac709480991b204ac404451980c6379a1c5c01f00b2375431f8519072e0d6c2518df700ca008400883810fba4a7c1c5847709de13fc250846108e647f43af85289bab0e5c26b805890cb118425047d98cca447c8bf45279baa14a2104d1fd08e5029e236860c80b30024053815b1bee016427f84871bf1016602c80a70012056c23b87ea80b30e5c06f80cd0fb2117c1f78df7014e0ea4004815b07560e94086806700b218f43cf876321de416c1f28e0f220e3b9421880eb0a4e14a40d584f304111f6696c8df6814f00240538df702ba120c03287df093213fc23b84c10fd51a6e3b1870c84e316cc89940a780c621ac710401f803e002409487d8803f018c34d801f10ca396200fcdf700c6007c34d92d4803f002403180650d3638140868df7072e383c6f1803b1d460fbc2018e570696007c3578edf0356239c72e401f8116019c0318e3701ba016400f91bd0ce207540e88e451c56093c12b8271014e03b47234edf8d36018c00480651c0a37dc08680df01b6051423e84871e253a8e1cb80df019a117a707c0df019a49ba34dc69b00da1f2234dcdf707560e9485a8df707563a8c004806720721a6c8428063084e0e5c7df80df019a117c70785d49d4737dc1d583a5001200d41cb80df01ba0334033806500b2007c34591bd214a40e47a890b5021a117c1f78403082642c4769834b014e075412b824f20d538ee0d58487028937de4358df69c1f036c06684fb039137de6fb80091c1e3eb47518e3b1fbe0e5c06f80cd077a117c7ec4e3b9c763f7a751c0351d4603ac7878edf0d2e028c12b8f1d81ba033415e4edf9d4603ac0338f9902524af401a8ede9e1f036c00e817d02ea3daa76fc68d00e208c47ef4e0f801237dc09480671f3208b47074e3b877a0edc7ec84131f9d383e95e87c89c1346f405141d5811e07543384dfb8c660c426fcd0750fbd0ad601d817f0261002600482b51bd237de0318f4e9bd3018c6f4886b1c3537a6031839d1bcf21ac71248cf80ce18bc2ba42b5919e0edc15a92c49bcb099c05348cf80120ad496345778b5a49ca15ac3ab073e4b0c004c397004200441be8009056a15dc27f839700420044467837f07020b5c2aa86011be24b6c32084d2919f37942bb88cf1bce0eac4358efc9bcf018c1f7843701b6019c0328059003a37e46f38ded0822100c2098df7069637f42b187910e3a374c1ee84d91bd205d443581a29bcb233c03183a5074637f2467c0631bca233c7908f1c919f018c3698009056a0e5c0108011119e0df26fac245222937c603286070bf612826f2c39700c61b4c00482b501be033422f88cf10d63bd23f0c5030fc135a632084d6919f135c32092da80130e5c0338063084e35a4467837f0012395495f86610cda173c85588410ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc659884a9097e2512598cb310966250a203c4070cc14fd61b08c4e89bb119427484dca7e718bc2b853f1893a33dc24b484d801221329f6c24127d94fbe30f8cbaa7db0f5c2cd45958a5e1652895c61722554fae3188570a7d311942318c26a7c70d8c9f144dd89ba1e9a9f3c621091619929f2c31505b14f8e1b08c4a98870d8c1b08c42a7c314c42cb53df895e32522f3c5030c46462c3dc923d0ea2179c89253dd8c5e18346f4c5391bd14f6e01682048e9318840a0918b09171d242454df78c5e37da895c5a103da44aa896c52f0b4244b2877c61721dd4f662778ab0a433471c90c87baa72b0ca49ca41db80ae076a896c58922594f5e2d78424a7ab1b9438452ed86c64bb46f253d388d2372a9e8c5a90b422d529e7d29f003d4e168fe93cea3731624532512b8b1244aa36ec50109de1b748dc9384a5ef184497b52078b52168459c512b8c6e44ac9034f359c42056c79a475586261d52057c0af0a314f3e1b1801ea79b466c33448f1865223c483c53cb8c56132c8cb4dd78cda18b46eb53c9a30a007a9e3c4fb27814f161ad84229e8b056c7a249039206148a9e1c6210c462e7a99dc4ef26750f8628183e09363140c28389b0a6c7140c9b1509fa13e4efa9e0c5af22054efe2978596989f077438d476789de139c62746bd8d7a1d9a9dec0ff0345480e3d6852f2405159e1058566a77711149dcd2871ad94e163a99384a5f31ae438543ff87b20ffa97bd2f90cf11ca63b887290781322e97b8c8aa76f2c240f68a88a76b178c15983cea5af184496b53b38252128c23a53b186b64402626c2a7251512b62568c4d0962262a940d28108f54486890917ea75f130c62b51b986b646e29d6c0e308bd4eae2349136a69b184c25c934ca6671d7c3dc9332a46b48d439d474189ce1d029d4c32925f94e9e22183e8a74b11a430653a3887a0fa29d0d1b30e394e7e189918289bb1d3c26e44ad895a130c4d24d99826e080c16f44a7896a3664253539d8c8a192c31584cea30f0d7422684b5230e007a3a9c7530e7e007a999c6210a0e4cca9cdd38300a206829b3c44d26cd4e6630f8c5ca72f0ddc2ab5395855e4ada9c9c7650f7219aa9c8c44307cd4e3e29992e0a71b0a9c10e538b8cb6156a9c4c5ad25a14dfe2d6855a8fcf13bc9bf47418fce49aa399c46507b212d41ae844d08e60ffc3998740a2eb45d48bf5387a70e16ac2d18b38a70f31ec2d28b22a70b11948925383833a068407c80b8a703005c016837ca6ff13c42738c769b8714cc6e14d5b87b2356a8d6c46523594dee9bd85810b062a529bec4b923494dee629858d15694de630e8619172d420627d85b3015e42029bac4c1180146964cb84b5135d3f762668fdd19551f5600487d4a09b41348d29374a1fb13bc87e537789ce32829bacc99095a315a36ec6dd0a021f9a9b9c60f1ab1263626284af098226329b8c0d30a254dbe7e5851f1f8d344604a8d10a6db072c0cf4695833a1a540d0536b852e093a9b4c0d50a2d4d9e2618526a6cb4d942d185a5165d4d965aa85ab19214d8e2838c26a6c316b488152b5a56a199a93ec5b324f94d7e95a92bca6bb05a4270535b89de139c64f53598a0e46aa9abc35107d54d562dc85da8da316a436849eb947a16a44f5423d855e08f2963c503258d4d4e27384f1190d4d4627384f314754d3e0378166a69b0ca4293534b8b0e2a0a9a4c35b21d1298e2c48a62a437183c90d53478c5e18324f4c5a10b4a27a2993c5a1264d4d1622285dca68714748c8d191067d4d0627884f314514cfe27884f314194bf61579138a3a716ec97e91d322954c062d69300a67b139c5c9533b89ce2cca99cc4e709e628b299bd2c1092d43a62d090e90e354cd697e91d3265946a627d91a8a66719949848520a663169c1b191d6a65f015c1c0532d8b76187c332532b88ca475a6d9c3631b6544b60f6912ca653115c6a253278b4a2c2a6c8c1011b214bb69768770a64b17742b9853b0f054c8e2838664a6430af42ee51438c32450a922c5a52489365e2ad855506f2365a98fc5b92609345668a85e2a3ef47dc2f1531d8a0e48f298dc63106194c663879276a62f133c32153158c56465a989c70b0d72059a852c5072149475e30991d6a623026c0c4530f8e8a1af40b3530d8c5e125a985c4570bb14c2622493078b721762982c2ab0bb94c0e2dc92bca50f0d5c94353018cda176297fd2d10ae617747078682a5ef168497b52fd8a6216ec2ca52fb82120af297cc76d1bc9322e64585a90b4e2cb2645cb4d0b56322a97bc5a50b462ca2374c6e904d94bd627784f309e22892979c2ab05014bc62d185a119194bbe07e80b6a5db1d0c23d52eb9b66488a974c43d088a177a973c43d07cd4b9604d8286a5c318bc2b752df8a0e484a96dc3cb00960f4a96cc46508c632b296bc52f0b424b560ee854691ab14bc2d088d4a5a716342c08acca597216c29051738a4645cc31b52c78a0e32b245dc00911752236004888c9173002445c52c5805200ac12a80e51ad94a5607080e325294b0e34d83428fcf1d443f34d77896e35dc31e52c18c0e15ba95fc469005d20f641e917ea57b188c33352ab86b235b26bbc4fb0f2e1e7c8fe87631aed4a7e3a18770a5370d641a8855283cf079c0ec8554a52b0954946c02d1ad9356e30b84b71ab645aa93ec37324e549be3cb86389b1f) (ReplayFast.packedGroup 6 0x1ccc56b4fdd9ada01f20ddc30d061206ec0a94e058cd2471c2818cb29b3741646a1d447275532f68c38b2096332134a17927711191376067937086a718849f74295854a087a137c2a90b9102b66cd941306a615dc2d6927b287a13ec05685530c02182495586610bae173c204845304de128c82692271c0909be304860703f6094c94280931a860cc48cf82e309ae49c4137888d226e04d416d879926c60a52137d19f0662135c93881e90126026c1379137026a4c8434a81cb02d23fac8448fdd09de184c58c83292896471c6598cbd0a06169426e50898c2e36243ca87a1223a1c3c83c86669a871824303928501264a8c4469137026a4c8428b8e05099a436c84490dd218e399c85f855f007203c46a190cea64305cc990819ca547182430381e9250a024c04d826f226e04d4a1d818d023a05cc28b8e05099a4a8c7f4543b826a50ec093426f909a0024a1782af04dd50ee18c943aa64306bc09352ab8bf6180420d92ab27760394990544b8f721f043b2870f0b4a49d456b543da4f6013ca0983530aee3bdca2780b8a4f70d4c9bf4e058bf6181c7025079a4da41e4a1e519f837e467a913d2cf212306f428b507b8c1e489a6cdc3530b5a366a82cc2c724f50a56741907b21220a5482c430f861e0c1aa1dc19d05ae50e626b8fbaa847135c938541386a64ebe2d68dd183fe156a67bc39d1ced33d632e88cfa5d20fa2399cacb15421ccc55648b98fb22932456c58316391d9e2f194390bb51b762ff82c7251615d21a9cdd119ea095c3d886dd00a20d6c049835306fa13ec467904d19ee22ac45c8009115a1694a2884630ece475a67bc4d7250a024c02886dd19ea095c3d88dd106a60df427d88cf209a1bb429985ad25a244dca20813505b633dc2fe81210aea1e6428890d9254726c478cd4131e3133de09a82db1b860c52467c5330b5a4b44467862f226e510409a846b0c1a1954a1185e286a7374426b8cf504ae1ec436e85ad25a20144049802100560dc41a991bb019e03e407d86870bc601f432e8cf7209a46dc9c182d71f7533de317849d1bee125c1638cf69ab344dca2092a299eb374426b93af0dba16b496887b100a24a14049884d1ab20df489b8135287613eca118cf525fd50ee26b93af109a16b436e92d101264a143d88d59226e04d4028944105b60d6c2ee85e30b72195426383151b8611843c4943b164135661b8878916022c5458f8b1316422bbc30984b709de168c30b83231ab150ee30b917f00be1e5c8fe943aa85718c4a1b860ca84f16b40ff92d0a54704d416d46dd8dba095c04980510f62512c2a781fb1ba2135c0f492850136509c15580fb057a02e406e821306e2510401781350f120b6c137904d1c160c52137d45104de3624951426fa8a21e5c3d086e50e1e09bc2d2833d1815509e36e8257012601443d8944b0a9e374426b92850bba16e4949942b01720dc43c49427209a382ca298b8318ae31d48ce8bd0a8a7185c33387bb24961bf49bdc4b726f5382e16394471c1644daa13d42728a30c941948bb4a89f03eca26d2930bb9512e2d69445019a037406f85c926412fae2838beaa89300d40395427a2424a8e63a8c5718e613bc30991a69c8f391c71592a31fe52f1e2608bc6a823048430646dd80a24a1404985ad275e1ec436e80fb01720af427d840d06e203740708213288251142a79137026a0b6ca0883148fb31f642c69426a82304d4a2384d703961a543c4811d282224fa72ac3a3077a3952a23c63322891b769d787b10bba1b742229290a84f160452b46dd8b5a4ebc3d885e30cba1774028928501262134a22929301720dc489b9441026a509c16d86dd06292c6659087d996a6161452d46dd826a44d426a84c70fb21e240b48b17162a1b7458c54458aaa182429a853705be510e09a802ea8830b24165802ea86f0b34a1b47b180a21ec2a1fc2f30c1950f657d85bb15f950ee99d850308e62cca263c4c72349507e2818b489c8f507c72354398882117aa1bc2cf005d50d621f845ea75f07fc9d754338b921772a18d08b1cd608b482347d9833a1a546d187d8a85f0024412542d854e087aa15d1b100f950a625b84c51315448630b9120a84f111c28b87d981c2172202fc6170fb1000e02f8002a84b13c42268528a75f014405985ad06fa14d42aa537d8a0e32ca8d2d37d275e4692a11c07d23b214340ce5421864619a46a8831e8e67168c399541f8466089c71b541d8646423aa0dc1e704a94fe625993f8a8333b4484190af206a42a472d80ed0ac600cc6a154179cbe42141169038a82b18cc23582cf0c19502e2818a68a7ff1f9c9ff4dfb9dba145c28881bd1bf54dd617082df058e0c52915c0b3245501c672d80711da13eb61918fad063d12d69ba8c0d096a30929bac4b726e94ffea0593fea8273d5c0ad8e66a82312b4825cf351df512b682584ac9577141c2818aba9c8f408c9518e46a81f065c330540d829e36a2a05c503186d502637a87ba8233046408d860ca80f18a42ba53fda7fa408c1188e469a4b13ec6925405a36e066aa01c1cb033550061609171841645c29ffcc19186e30948c38c0c8e83140c3a053fd845e08e471b53f9a7f23092259c4b3095212cc25f897ca7f70e0c1e844b3983612cc4bd53f9985e12ac4c344c7898e12ec25f893e898f2c542638942a7ef12dc62a84c71359)) (q (ReplayFast.packedGroup 6 0xe32a0cc347073611c41b3541381fa10f42049407816e00641f347178e2e0da2340c6210d02471aa01cd1927ff1c2493648958a0e22529fbc4f10ec9044e089810d08e912262318488a7df16e402f48e38a0e140c47153bf8a0e1f7a0eec1dd1ad1364e27784b71b254eb68178487206d4eae0ad8e24a74b019c03286090bf60c329bec0f106814db62659074a6cf0b0417548f38b421dac8e888f323ee07a41208280a68b1e5c99cd1fd22154cae2998067280d489e0f282548d1f10ac3474d25816634922cac5a10b2947de2d093bea2d713bc99c4de18cda1eda38dc5a10e35107e0768de083f316d40fc413d80ba04f220ec41f0cbe1072766c3b1007201ca42dc25b1d991486290885b0cd145162758678a1f301548b78138a1bb011c040509180aa0df2841c29d227541e68fb85d8a0df140c8c54ffd812a024c7fe4cf7877e39c467b8e84a0d305349675061829a1272802c14d06193a0e88690f907563a0a7fdd437288d3b4604a809301960354a014ec18b8a4b82705c5fd0bfe049a07bc0f701713816274932a9bef130426287d68adb15b430641e7837e0cd2056c6310ae901c6056807103fe079a0cfcd95036206dc0cf4dcb87d601f20fcc53703f215526d0c9c30ae235662e382549a1b03446864d118a064df20f3c5ad050a079c3a94cbd8a6e49c25f5c63327491f6680e8e850452416a3e5d2930bbd1d4e14282870572095236ec2031ab11b0e3a9916a80e301c48d285ad0d864b4405686dd00e215dc29981fb00ae128c82684b50f96185c5f583710fb2094c5e3842108b646fc399926d0e0e447433385b927e641340fd84c727ee072c12280d501c208743608e0a8e67068c0cf81350e652fae31785ad0a66367c24b92e1093a17148484815858e372a361c071234a01c425a937b0dfa1e8438786c28f9712dc45546c3a4da2f1a351c2ff0c191466122826a88a71b0c40a86a2855b185c8bf87a10e1e1e5c8fe8453067a0aac15688cf00f9129e2d584f525f9114e582801f1611108e2d585a517a90d4e2d585a5182d01c603888bb0dba02b42d683530aee4b44299835b233e108c1b887d90842112422991bf094e135c37686610baa173c3e5857305a20b5c3cc8d110342146489b8125035a183428b862f21b241bc84d824517d5129e101853310be2cec5909441226e13bc25384d716821bb4427c62f2289108e8b78da126a632f21a9c6dd015a16b442783530846109421e8df686a7213c03886dd015a16b42a98d9f0bf60d4a399c095005d0d4e26b8ec126a64ffc6d08329026a1ccc0d082af023a0d0c24e870706a64474702484f80e222ec36e80ad0b5a3b0476883791ff6467c3ec8421237e135c22d86ed0baa1f2c16b81a1109e14623ecc5ad0fb21d9c6fb4ffba88a025c9908ffa9da302b40388ec10dba45bc6d0d35326ca4ffc7688733055e135c6d093a89ff7135c7574ed18cc646dc9134ec195fe2c445aa8b530c3e16ec67ac66716331f04456c70f24d91f2e834908304b63b42038c0ad0dba33d43e58d890f421c3c58c87d90b5a01c4211842106e2116c4568135226e025476048ad8342068c427c1ad039501c605684d719ea1f2c3ec919f0c1e05f442782d724f242dc857906921063b4472d825b047229645278a4900e2292c526859109e20c8c9b3484f815a1b7467a81a1034606b4426916f0aee368c0e58793289921360d691b68fb316b43ec8ec91bed1f666e6853507d51f2e2d692d10aaa182429a85371b32135c16f88ad026a49e442687d9005e3a143e5881700de213a73cce7920be3aec1338ffa9ffb032c760c0d526d922e604c90dc915b3b042aa47d98fb222b445c4ec988a64d12760c53704a63abe75790611d9209848024eaf9d5e09641338ec09d5f3abc12d8ffc9e3b13bc2944cf58dba02b42d692a30ece33d403e85d50cc6489c99084211e3a41e401591b6a44f49840cf5079a44e41e2990c0cb01ae0af2913d137026a49840d150798aaa156c3048d9906f933d62d68cf51bef35b429a83710aa533d61f385351b990a5e14b82508ecf039491346dd8dba13ec32e85ad19ea1d9c08385e299eb1b740828663039533ae02580828dbb33ac27d86590cba33d482684b50dba46949bd90788dbb16b4299862f1b3e1d9c30680d10db933d69d585ad19d613ec67a93210406196432e80ad1b3e1d9c2f185db219e032c06680d1019e040c2bb85330dba45bc1be87a51bee46dc2b684cd03360b5ca0c53aba642080c67584fb0cb2197405685ad275615dc299916f06fa367c3b380270042034406786dd236e37dc0cd84cd05ae42da9d5c5ad0cba13ec67590cea6e30b5c17f904aa64333ac27d865d0b5a4b4486750798dfa1e8438790790e3d44a606793aca19f1d9c94985da836b06d40a94ceb89f613948678ceb225250e2955c2cb280933ae33190cf09f633ac32e80ad0b5a0b5c0cd91b722de15dc67785d8a19f197405685ad25a233bc86752a38d0e341a677d29319dd49ee02b8552a4e316b42aa522781a60af240ac815055a096c3604cd3807e334a8cfc1d904a544a626391a5096e2f1c192860f03d20aac9fb9387048a44a28c3d04b136143761a8802e978f12dc5e350cf89f616b42aa855b0bb2176c29a916f0212117c1be80e300aa5012844c10d028932f65978b491676507c65e47339572) (q (ReplayFast.packedGroup 6 0x46aca2a816b048e15ec282813d1d1d21c6195832710e11ffe2dc809d0ffe007c39d911d24811fee009802302720d6c44f809d0c6a024c01380951bee135c1c088e5243e200c3fa87f10ffe0c949168e048fdf227c04e863508ae37dc3fd87ef11611fee04e84571bee227c31a809512021fec439816b09ae3dba480c09d08ae37dc44f86350fdf163404980230026025409c84d70fde239672b8efa9187006c04980270026009427284f30e66139c40145c18132024c04a85c11ed9201e40385890fdd1f1e3e384bf0ffd20a604e88c30b1220a246ac093012e3392466d2171eba0ab244fc0d50196072a411c89f0b12208a417c09901260dcc20e47058b5e4c2a285c23104723bfa1f1c0d701aa0cd48f842498c2223520e4c5b7226505662ff86090add027e019858f28de1c14348409d849207246eb809f013a0f8c3f780d701aa0cbc0ac850b05ae47c2285c0d50196070a0acc0d701aa0cbc04f80cb0126025c0ac43e381ae03540658093012e3b4416b832f02b3339c1f18816813f027c00d80d501b2032c06b923f0462056404a83371eea479c06b80d5066e08c400d80d9019648fc04c903f1e7e40f426c8487075622c49e588e482b3035c06a83372089027600d80d501b2032c06b923f0132024c0448023012e0254953866d0c8a18ac0ac851b0b92142c1189021206e3cf48188eb51ee640bc81d855f0139142e06a80d90a36035c19b88310a1620ba445c231047208dc7f8480f848a222a0e4c1c910862434124823901ae032c04b81711116203c15e885f048a417a407c8a911160c8c421890d046e487c48085a11ffa139427d88e125ee23320e4c88b101e210c12482391ed6243406b80d50196025c0e4921f057a217c1228fa29ed7210c48682490472240430885a1115213cc19391389e1f21fc12288f899e33dac77a479189e6149a1f1c093012e39e21a7c5ff1e1d0926678949f02e3035c06a8334827b0184077834e813f03649b4409d834e04441a58431090e136469a879107c61c7439091e51ba6457c0b8816f07ba05141238249013a027c09e549f81aa032c0e58e189b2f16cc6cb549d8bfe0b62a4dc5b30aa552662d89102a92f168c27c8764941f13cc507549589e613bc5175493850a03ec05b5491865a13cc3b2548f86c61c6a698cd310ae1523608681468ef71a143bd474ba3ba1d2a125c24b283d522e1258076a913477438954878826352aa42c52d24153b360798ecc989f16846275067a0ce3142a41c4c51355520622e85e2a833010ca0c45678c4a159aa3fcb251e46176a94dd29b07cd51f61919115067a0904979547b864644e2a3cc05700aa4dd2a3bc1ed221d14661928518a8eb0b2416c52b18b6a15527fdcffb005d420e22390829fef082c9b34e319fee4ac47184ff79fee08b411490069fef3fdc11990289c8308d41138e40a483140c920448b8c42122c33440f7808a03da77bc04f1ded51ce7ee835100f948562339214a8e316cc2ad5055a12e158c815434980720d241fb905528df03ac03a519385460952842d19322294006800900d210a089c81c5001a00208d41159022a00340041178ff283e30d7c6b4403d807a099c0f8841ea47f48fc073546d8446087c17e91aea8d700cc0515469806600f4718546782220512a32c11102dd093e0f2824ea8970d2c218838ea60f00cc03952df837a055a797c08f011a3a4234cc7190d31344e0818d129a2b03fc18c429fa6de3f220efc1df053e0872595cf4f00921a560689146833b1a540d7819c836b04740da4b2986a24e42592c2a704452c8e25f84f726e52b7e2148450949f12bc90c48518e1e0d023aac4f7025611ea156c755149e0ab4314862f165e519459242ad8eaa293c1568adf10a22cbc2c48b290aee0d6c5918941097e3d7c3cb91fd003e2c9a428c755149e0ab43ad8b030946214459486110b162c4c9e58b25164613bc595859f25be0c8c5784b2b92822b7c9e58b25028219b459585e31a2a198c8bb833702ae3cba595d3cb164a1d6c251844910a714a43ae911d238d21463368533271216b442885db0b8e3d3c2ba48518d0615d23aaca4f055a2b7c42888531656160c2c2857f0c4a082c5978b1316524f2c2d6866d164a1d544a08141260e465c59184a30c26118c27794670c0e14ac300944b28d21124294875f0bee0b0457854698bc63454331917702ae3ca2a33c5ad0aaa440478f81fb05a2496c8e283c30d7e178c68a860d22ee04847945307a7962c944a081410bf217ec880835b26c22c8c17484e509564ce43794755a7962c9433685ad0c8a192c2fd84a322022c8c4a085070786118c0a0930727cd0ab61568dd7165d0ab65278583165618c452782ad164a1d5459794658b122ca42bb835b164613bc9a242ad8c620ab43aa8b2e855b2504163885110a62c0c52785830b122cac59485330aee16b49c48d9b06b619545918af1097e0c8c15654638a7215d23bec77d0cd14c3e987847aa8c30cac19f545f898a12dc4a1545d967612e44a747bd8ef21ef2a2dc46b093951661938764a8af015c45c52038c22480aa2ac3270a4d4d1625493451b11514e2b285612155083e146820e9923333c2d38c90a3eb06b404a810723e9514607a8450834b016c0d2544ba35e088240bc097012609fc40b543d83561204844543b886e4a5aa0fc4310696) (ReplayFast.packedGroup 6 0x2a9a803c017005204e27ffc0d122813fe6014802d2702365c1c04ff7a36a37e41ae8a9a9feb04dc09a8de89fe3015466e4df99bf246d27d1c0f901753e160288cdc9d0f35b420e479b8e3a1a2c1c680c100e50fd61f883f50f352406480842b1d0d1dee08d92be8b2f3fdc3bd85668637165c906831a9eeb01349774f6f81f23db602680b69207140c4814f6b8b56169c5a14f67990e16ac5a44e119c223d9c70a82291f213d9e11982271c2538467c28e11045a3e0a7aec029002a081279fc0490105390e7c585411fa51ff62d092028ff71fec82e901f04523a223fdc7fd1c8608dc7fc47f58fea1fea717cff5046238ba3fdc7fb1f1d3c3ea2082de9dff47cc2ab4efb86c635a2776c533272d3b2e32e84249d7f07f4756c13705bd3a6e16382d91b4e07f40a6802e9d230cfc38784f90ca53a3e2f684f71b153a362c481ed0b52151c745d3190ee539fe29c856e9cef0bc410c879928e6511c45e4e57858e14cc6cd93889c6b2ef41938a129c630cac1918a029c5313147144e2b896e520a130c099088644ba12cc2611d963ac412c8ec49c5312c425c8c989c4f141c657466f835a19ba4dccdef135e12944dc4dfd837248926f7c4b7203137b64cc84b71345373e2fe860b06153736070821e9b7b222c1d88e769b4b019c0d246a9859604d46d641318d5204c26c7c2ed0902462a6bfc24505820c9418d4d558b724c1419e4d41a4fa01c2678c46306c613d42394ce78566178a672c015026a4e0a65dc4ef26ed2b7e2db922a94830aa489f48b1881a4d5a130c8b120c6098480348b184ce096c7ff42258cba068a106ce8d148203444588334834b075c45e407980b61b6491781a5044a1a248fd800500f205041064abd85a222f2520c8b103963a2a418c039076220c24fdc1df0d060a12480c3a500e923fe8d7821e91f3012c8a348f588560e6447a449582a605442478495287d23be1d58d5491bb110c8a748d782924584a0f456d8ad615b2351c2cf02421a8a46ac1030109234e1cc8cde919b0c8c84248cb8cbe178a458c8b11d15232624383929187150455e48c1820a0fb2236c3030c1a1e94090846c871f0d2c1c7411f823e504245ec7a51b9d22de00a807e80eb03cc03a48b183623a3244fc63526e919fe085867e9117222c73883a521d5222e1cc839f1cfd13068d284c12851220e16c918310ff014c09c4879896e307a43acfbb1c2e057c796487382be05847734871960a12dc588485da8be517242cd4371b4d215627d841a906303cc520883090930d1c6aa483f80ae0e0a418c3f115bd20be25b8a94905332ec2c48abe9047497c228479186561e4240fc00b0719202e403900d207208a472f4807900e08c41158e2a900f3fcc11b8e3690074ff4a0b47ff9d5a4ab471247fd845608c471947fb9f4208a471247f58fea3e0c1188e108feb08dc1158e128fc713bc27989d08a1737bc2858dfd045a3c22285c50b045e37b23edce310fc6222c3ed8e310fc6222c71447f1820643723f7c4710736262a3f1ce31046a08dc1158e348fb708bc71347c786560c8c4fd469f8c424e622e0d2c30a451646194832b13c1141641b801e87c70404042425f9b9a0dea123c8b7048e232209ec60f2271027638792688037097c47c809d027a004c44f8093004a006c013873304be13ec04a819b0252230c30783e3243e221c46e87e9119a21741928dbc87c7097c04e88ff0b1220fa12fc505027a004c44f8093004a006c013873309f6230c04e83e31052168c0498095033604a400980250036009c39984fb04be0c8c30787aa84bf004c01383830132025c43c87d110fe21d444184bf08ca0d8c2d392ed07b241cc8eb81e904be23544244505827a004c44f8093004a006c013873309f602540cd812911860274282887910fe164443a4505827a004c44f8093004a006c013873309f6487c04a819b0252230c04e850510b20ab442a859187b2363a282c13d0026227c04980250036009c39984fb243e233404a819b0252230c04e860f064a164428287db1b7a22f22c8cd8311a514161228325027a004c44f8093004a006c013873309f6487c46688c3013a183c6bf889f0132025c1ec8093027a004c012801b004e1ccc27d921f119a02540cd920f0b3614ac34f8554893f445c8bc911487c7208c04e413d827a0f8c04e8829100e227c04e8099012a127c2c48831107e141440f449f8132025447788830a0a23fa1f1c13d113e230c04e860f243e23341f1849f0fea1ff440587f1048a0f6419287a71b4a1d3c2f8926a893f227c04c8095093e0ab442e88490a0b0f640b58f6c893f227c04c8093093e14140508591110e0f647524591913e024c04a816b1d1d141643a82451195127e04b8095093e21d40b58f66893f02640498097012a028475f8e9107b205ac44343e38126025c40188c110b202847878e9a848f115c417413d813a008c0098139027a1f1c44f83e2827b026404987ef083a1fec1b98013004604e41f7889f013a18d404a813d0fc6200c46988ef025623942e085890af63be474583c709a203bc6788deb08fa127c6a0413d8132024c20e8373072e004c01185af084204e432e85d906b60fbc44f88c3013a18d404a87ff11ca3bb42e084d119e211f4218834b283e1c746e983df0b2221c444f809d0c1e024c04480950eca38143af887911ae)))) (q (q (ReplayFast.packedGroup 6 0x425c7a484832131226687a889581ba036c066833703963eca447c2d51ead22364468503113122364468895114a185c6c9888e912b4f2c44a847693db0c9419389ec9d2f3a5c7558ccd0b1631ca755c5850afe31ba74bcaa115a215f456a4c4d8c1217fc302860b0aea31340ac4e298afe44426b5d38b0c8617ec2ab4cf98a6e075c2aa4beb87e61b82375c1ed0dd61462595c38106fa16cc96849b9828e3cfa46bc3f9007e0e641a388f529120da240ac08b01223a5a34ac633093a4b3c301860b080d144e24388d688cf18443098ca6880f2fac7fd438f9c5226e216ac2d5090e120486342d5a192120c86c429f880a101a0d2c4671839051e0a38b2b060650a4024914701a2459c06582b303ae018c16d81151ad600bc67c93d2828f2cac6eb81470092451c081806305662cac06580d122ce0a7c17882d503ae33e41e581a5024a0e3a1abc35710290b56595829f05e201248a380d122ce040c06582b3028e075c0318cf907960b541c7c02f27a6134216ac1470092451c08180d122ce0f2c0658063056633e4595829f05e20b5c16a941509a10b563039376853f2cac024914701a2459c08180cb0566051c0eb8063053e33e41e582c70ada0b6c3bd84d0853f01248a38103056617720d2c56d0bb9051e024914701a2459c15991bf05aa0f1c0a382e505662cac024914701a2033c069806300360b1c8b3863119f206941c79415237e0b6c3cc8513053d0e3e5958049228e03448b386310566006c8df8063034a046416ac56b0bb90a9e19587aa828f051c16a838f054e3d3c172869523053826704871c871f01240eb838f05aa051c78f8eab02b20b6a755c2e50d2b50a479c438f9d560e3a0a3cb2b237e051c1728fe6828f075c0248147071f1a5410f4147878e0e5c031855d04363dc421581470d6e1c941c788c90726120c7f5910d01fe09820a3c2e305aa0f1c1728efd1fd604340ae8483028d3dc61728fde871f10ac1c74eab8c620124707943d0ade0f6c2db853907050e3e1c9838f0906441a6b5c11523da054a16ad2651fbe46fc7f3842b078e3fac6b5804903ae018c1598b2b228e0b9c7d882e3019603440748eab22ce022c31882d502160b3c08a811702363ce47b8856d0906069c7f7828f24a90b5616a88bca87b383c0eb804907b6086c15982e728770954141542985f62caa926c60f249935264698d491a35505e24d93f2988f311c63c83611911447e88b911f25795046025838282db10bc0b653fd873e337c01c948a9d7b023c0458ebc9bbb219c6ee941e840316d410081f924b53d4e23f84811ea54fd62ff86090ae14f469e88b4f0b4a333a875d0eb067d33ce6799400a3df1a9c8f79400a24b05e469381250941313e3088c4e863b34643a8831d0bea44929f8c1b923954d3e261934ea7c312dc8be53b18c32160c31c4ee9943e160c4e74df39be6057c7745399867e4e5e93186fca697087c8e6829904fd08061008552824f05340934d219a4216242c68c069a434d2c54542019b0208042ad485981ae50dc3198d2110b14e0e27987aaa6ef049c6f44d5d9aba1eaa9b4cefd266f4eac79c4a0f89de283a991c9a90b4226b2985cc210b76308a983cbf5249e30e2982c3fd031136861e192ce83cb18242ff86050c1607946d04db38b4e36ca8f9c61f23e537be2628dee919310dc46452ff8c424c8a28cc5a50a31485627592149c8308cc72052f78366072a977c42f28a1458e116916290cf10c44334dbd877a36f2469c42b11a539fe3178e7ea31b09d48c651e3835e4942229d1e308a54bb60759306a5bf00cca3752d38c5e518a961c15d28794afe23f943aa4d716bc9354f6f83263dba3f8c3c90fe13cbe0458f2e81fb03f4a434d43858e350a2f3c4e70bcd4aee2d88752a13f168484f4dfb888e37ea956c5a725ed46b627491aca4d719b4985525f8b0e4b4a62cc50718b1497607c8d4a86ff03e41bf50e5834e519a76fc25b28d536f601b823700e90a8e1518d6490930e7442445fd8bfa3b7a445c4550b5a171497f43bb8776222c1d483a1073639ba1ddcdbd07760ed41d68e748777438c1dd8e6c9b7b36f487247238e46429a26dd25d0a990fd63d78e050eae0fd426d524fa4da49069319062a47f118430393b108e548b630c917ea4571bd417552258a0e43ca8e0c21f238214dc2aa52178b5a5202394c12b261d07c622681f08df7050490b44338df610ca290c5030a4107c60f8835f0e5148863149221253a4b441538f4ea42f0b0434051818b3e4602745ce8b1e95483e25c92baa41b17cc17546278582189a6c5c6131b15480e3179336813b02743d04db389ea36ca835c60f20d5159e29685669e370dec78d50f3a3164acca304dbd9b7a43ca8fdc5a10b522c3a8f9c531249d47c6308861318a146d60ff9374a35f0dcc88051a580aa0e028bcc533268d450624e811527e10a96185830d054a23fa89fc6a10d6608ac35f512f8662426288ac3131a11366e1638d9aa1d7462417550dd858217da852c7770acd11462158450a10b12948524699807e0d9c34c80a4a0e719ec4b248ad9b1222b43d05063898a362281fc5bb27c117462528cf08b9b17442e6501989264b7a166c609059e0b3492d9100a01b16849fa49f986e651c24eec9f913be0c8c4ee49f986520c944fc4ff7865a0c9c57f44018c2610026fccdf91fee) (ReplayFast.packedGroup 6 0x350a399c0030e651b7600186dc9033000c6cd480d80065102404c003286d20160018d968fff000c92d47f9800644ea14dc00305351fb60018d728fd7000c6a647e58006336210ac00304291f86001913681cf000c073402f800600ba3eac00322351f3619583428b7f16fc54f47c986c626223e2c32b1d2116462c88a0b065a2c023e1c323064e282a368c5a70b423122366c003016624246a28d2523ea068225fc4bf057919f65e38bd0893b02cc69281a107ae4d7223bc5a90b422c7a219c64727664e7a1c8c5b701660a12177c5890af62a7215ecdb324450a3619283231601084662b93e318dd083e77d929f19e107be8d0852883bb21340d141d1890e35220ccc003026e510a08fc21927d5037e08a815281bb047c0a940db83fe16d492140cd82524f82033c22d1e8501968af868e80c7188c9e6401da0563944118909c80130b5c825400789fa1982002cf451e15000e06e80cd00060af406f4003800e037c00280db24c2019c001921100c600740ff8009100a1624406812b11bd018e0328063266d002623b80df000a036c93080670006007490880092796238a00ec00501ba037c06d926100ce000c91b801d2809000e16b800280cf019c03187f48013001c00487f9025622aa06fc00501b6033403380630043072c3ff40118622182c24e40078faa001c3f5828d11ce1f5400387eb20ea128c3f090ee800f11dc27f936d277d00163e480110cfa083c3e180210946036c06681cb000a11240038129103614a43b08d87249648b446c400780c60664003852909de23642b180de800f1d8492580070c79066603192b91c3900161078005004218d426840dfa7563bf2002c0db019a072c00887c300c6001470e8e25000f158c41a400588fa066406d80cd039619f400480df02b6001436686cf23ba1a2c96f80071fb23f44753941f25223f82003c47d0006002403a8007006e074477a82d71f0d0746215838c800b19f40ad847d01b603340e58011000600241c881dd001a00140e889011df20b5c7c441dd8022036c06681cb033219f40ad8391000607bc17782d71df210ac10881dc85df3e2421581dd0ac63e3a0eec47d041e1f0c0048cd703ba23620f7c01101b603340e5888d033219f40ad839108fa083c3e1803703de07cc2d486d105de2364277934c8723083c3e18003111a3bd416b8fdf1f0e074401b81ef03e60ca42d4857b1b0623620ccd42f00c60d6c1e740118cfa036c066806700c6072c709815b1dd600447cd80db019a072c03380631c263e6410786350042000c0048fa109a20b5c23e8f83006e36f417789010d1615ec00692a88023036c06681cb00ce018c7098f99041e50bc3e180210946002422483c31f423e5c01c834700221a2434591dd0e2a115c0cc86190af645fc3e68368833300244628391119213c4219401181b603340e58067285e00841e18f971f42018c70980110012202496f8d2f1d323e440cc85d48cfb019c032867d01b603340e58f288cfb1f0c41a80db019a019433e81cb1e6119f606d80cd0ac6072c0328f38841f1f0c41a8841285e008426580db019a072c010800300ce01942688313254a3ca479885631e71070e2d488f0802350bc3e1802101b60334033801d0022070c3e284cb02721fb410789070fd6237c0958eeb1dea08462b18efc841f00843f6888d06561f0c251820f042218646b8917e84231f9409588d8841f00843f684f3111a0cac00e80110272036c06681c30946002403380631bd63bac77a882b1b0e46ac294843701e62064107867d1a7e20f430e821090330cac2b192828f8b1fb400e80110272036c06681c30042000c03284d106264a943e4882b02563b9a3e1c83b0f8a1f0c99588328f8b019c00185730b721f143dc87c306264af440c47c38f8621023e2c5a10c221f143b2881b89de20aa3e2c88d0646206a3e1c0670ae616e401084a3224100863e187c50f860024033802111761f5445984c50ae61f7e2dc912080431f0c06f806700c600841e9844908ae1f7c2b983e70ba61f2406d80cd03961f0c0048825098a12e446f482580c63e747108fdb1fc63ebc218820e8fbf1f9448388c5098a418c3e6c4f121e11f16004875b0f9a22ca3e1c7c30cda190c31587c48f871f0c42047dd90e637fc0ae8dea8f9b4f2c3e2c4770a0e20b23e1c6190f861e5c8bf84b7098a1f723e1c00923fa1f0c412806307a11f0e3e4882b06b612fc06d80cd00ca018c0e58f3521f90b5616a8f588d3702cc2db8286825f04bc9d088f48bfb1a6c1a04491817e01ca0eec4b723d243f203cc5a70a5a0772001c0790fba01e444c87eb00f2000c0328067274a17f44049059051b293c3ef4003851a12dc446807901b60334033806500c61f0c0e587cd1e5a3edc7c98e170c3a445c6c987a1086e06ac387800306810a3644c80dd01b611f4268832f114901e6435806300ca0a3403c8875066f128c877428d80ca018c4358875051a2264268428d89fe225403380650bfa36a203cc86b1de204a4032806310ea128c7db80671f263aac1cb8899111a202406e80db11be13442778f2d1c2e124427f8437035637c403c9059066d01e63e2846108ea1d14387834126fa0a3411680788923019403188751f7a483c248875d254244748c5886c9d57226443587d500ca018c26b8874866f0cdc7d948a580ca)) (q (ReplayFast.packedGroup 6 0x3cfc675855a926b24d42c1858d132524d649485811269097e2fd825e94370c0c31a8007098216b400d8a1b029a11b479f86ed0fc214d440c4a1b8b5a006c96791010aaa33ac37688188a27286c2c689d088db006c2ad837110090c0e31a84d684bf0c3412f830a85e30a64a36425f99f20a520bbca9b0c6a001c2d680710aee4e240bb898d09aa015c299863105c6097c6cf916f010604e4376929d1c1e370c2dc82f1060642a48578e5b1e223d3402f83ab0a2505de54d8635000e15dc9c480570a6618c4038801b06e213348268575101226e437685111b8611b40e381771fd12a6e31a80070c6214cc1a785772712135c2608a4128e61bb43438338948314cc00d8818940310446d849dd93720f4245ecb0b064a2efa452c4ef09e231e244ccb0d064a2f0228bc5171b1a10fc2ec4895896e26a23bdc5a727ed001e003848d8ef6123444a8583260d225653d924f15151dee2bd858914fa24d49278a8c8ad730e42c18a8a895f277455e8327065a2bb2254c02d00320812247c57b0b12169c554448d9266160c4df44699912160c55344539c56160c2bd84c512650bbe92f82ef24be22f454d4421979629ca1a7c5c50add0cde1958a008427084c2294147828e0f3a19ac45508ba039a0e0d3390f7106e632e841a82f312dc03d858927bd01ee2578aae800f12a4318807b09fe001c22a85c5148215bc19b81c0800f001c288807a800f0b1c2548179043201ec318801b000e06e42b78edd0a2e033c19a86630156101c8a39473079d0cd6318856f0432006c67d8cf1080e123496d41b98952001c0bc81c10946465403d4007895205e410c821b00f618c400d845708ba4bdc073814f037206fc1f4807d066a101c2b785cf0b96001c3bd8d4d009e066a19ac4a908ae01ec22484ff259e128c3f3861722e905e603d8573069e37ea03dc4a90c6218d403d84d102f211542e28a41038215ba0bcc63500f61344254863102f20b1c19a81c108420f4c1e592db1372451c343810128e633c43d2915126e91086318856e8157005c05543358c6a01ec25484d102f202b429c83d307964b6c1739411228e16bc08085e30cba35b421041c18ad60f4c96d916d0bb905e62548457089201ec30b8635071e45fc3cf87630fce14a20bbd151230d02ae0fe82df009a4aea03dc4a90c62006c03d80e501c6115476085c514820cd42ee853b0a72311444c876680f712a489a86310036225410d82191a1e01ec2b581770c06101c62c84a9112a18c4687807b0ad6006c10c821b02ee180c20393bb1a5e352466b848f08d211842518d59226a0bd44528d4d038e05e40e080e70156183c00d8d3f1b3935363bd82de9a930dd420e8d4385ce0f3a69fd1fd0fce322c3b282df0252066423a88fc914b18c400d8147114a0f3a697c895043612a43188d0f00f615ac22b87e70432335c22484a3110743c46c441779a1e44d4a0684a120b20cd407382fb0cae51cc03e845d110646a41f4407b8c62343c10c821b226a006c0bb8e7f25c200bc3038c45281a0bec073845d00f60f3c6d28d089a1f182c18184a099e333ec2b64cd780364c3424c8603029e101c66b80e6912b12a489a8635003615cc05685c70c0e2254a0680e708ba01eca3c83ce91330bec44c4cd788ba4b6a5e3c019224520be5438589185112a641784a919ae43ba368cbc70da231b266cc9cb0b12281266bc67d0b0e4b1a628c41b1f0a1082254c4bb19ae162462d84a918a1335e54b84a915292f2e2c38a7a957b0cac4ee482f905e2af427f93ef105e15cc10c8631258239fc31a801b09ae487417d8c6b0332460a55ec82f0c6a006c1638bcb157a08642b594230c06101c31a942309ae126417d912718d7071c7dd4abd8c6a2af4a114bcb905e18d45e58c6b0c6a135c0e38fbb05ea3f22635c2191cfe006c0cc84d723060bec24c4bcb8c6a4fcc30384d7179531668938882815716c405581fd0509315ea4b91451459311630384a0979718c424b4bc78da2168c622482f8c6a12ec8338589105d12ee2c6858709762aca5c1c61709ce140c8ba4aef8cbe19742ed4abd8c0e02b2520c5c50ae5287e15792688ef70b1c00d813710e61dec484c2190159241e08a830c8ef71dec9a3488d88d2223208bc1170271240627784f3143523d650f832d16391b3627d86cc91c70c9c837850302d60c743dc48df896a30345e8832311bd19f62818c58896b238c33e84b5098222b225ac4b51a1e140c602467d8cfa43bc473c5031795238e5ac8b65249e2552340c1410d0104fe281813e91bf31a46068b830a06464224ec4fb09390bb63118765247a1bcc3dc84ff05d60bb43338207027616e4a0b48d98c22482a464c5a927512316279924c917b160c63547c7848a47da3e1c7c70f862ed245dc1af02ad1dce26c8ddc83bb07740d04627a532189a146c28d176a0ca457745138356043428946dfa00e0b7a05dc0fb01751a560f68f4b055e1dcc36f8e288007000c34a44078006101a100c003040121660018858859b000c16648b98006395a459c0031e1d098600182609157000c7fc48a5800639da44cc0031d351dee001877a912b000c6f4488d80064f72439c0031fe921b600188bc90d7000c55e484d8006515a420c003148120ee001942a906b000c6c04833800647d2416c003210520ae0019444904b000c45c481b8006) (q (ReplayFast.packedGroup 6 0x2da24e4c9c915ca168457449c98b4a16a45d742ed977235fc6114151800e18d418a8150852f27ac90d923b0b72128c0bc84ff240509768fd9327187505460a889e904ba272430e80070c1e12bc66c833126e61d9483f82c109461bcc3dc82eb05da363c11789d284bb001c0a889e9055612bc66c8297066204f48328a17048a277a0a8c151095e079412e49eb8c1e185c3da41e5a33e079416c425d800e0cc40a5825d03360b044f58c8b0cee115c2ee84b70fbd27ae30b860f26e6128c176817884bb183c4eb89e120fe419412e938293c329c42c48bbe82a3198c00389e105920b2c3c1815127ea24043ef49e185b2278416d419b8336144c16985a511c527a64f489ea9393001c4e4858913ed27867ae887e93af29242c48af88dbf0b2436f4901894605e431792cf0ae923d60038a5d0b122d82471c4b72435222e0038a6317150cd619a85dc8cef481c59a85a519491646317929c8b1b305427c8a148b0f2c2c2c0c5891495144e0038ae50b12291a25dd2db189a0f2c3d2838285a7001c8dc8b948337001c5d7858914dd052e16986350976001c16985810a26052c30c858312022934774858726f60cb40cd414b92022dfc0a588f518a6187425b93728a270b4c2c085130c6a12ea2c0c0070c6a0bbc06dc31501b5155e2d585a316a1144e2c0858d05a6144c52b832d13ad144e289861d05a6155a289c5810b1a0b4c289458785a62a7c2c18c7088b72b4c5368a5714fa116c54645578b0216345698a57248a275a289c00714d912ee03882ee88ef11dc58d85a518d912d672a8e590756429a24fd0a90756396a210cb0b187635fc5df43fb862a1b72169c3fb284e0fec31a800705a60d3c82642d387f60b4c31a80710a26185c8bf87a10e1e10842c8858d0969108600384210b1a300493a8b1488432a148478a6485a70fec0038635069e413400383fb069e15dc1ad863500e2108432885910b1a12d41694421800e0fec1a786170aee0d6c31a8071093e45fc2c68797120210848fe910b162e169462f434fa71207ec2bb801b0a6618bc626834f066251cc306846b10d9127e003849f281643ba25ac32d0656292a24fc3fb0aee0d6c31a807122d6127c53f89d911c62b2224fc61d093e12d49b985a5138e238c52a44b5864e0c944e3449f9492272c53c85a5065a3812236c32306522be222dc245093d1086480937287f734840038635096a163425d8421283a001c530858714d50b361b8949a82ef47340bb42ad823204e2132c2af0279098e1a982ad0b462c3a109d1af06e614d422d41b5a23a4bfa0cdc5a526e505de10f8299050101ee25b807a828f051c2ab414b98e2169458e40dd8eca525c2d282ac817b084c03e405f9b421772003c05f000e05dc31a8a4108da16b400d8263040607fc0fd88a500560b3426880bd03321b7413281b505fe06740a5865901ba153c1e882e705ca066a132c5ad07f619dc13282e707a519de17283d284cb0894673826487f7115422e914707a209940e580e1035a198c2e48aef27350996288904b13623fa205ec00704c6080c0ff863502ee11b405e805f038e0b34268861714821fb4257919f26e6220c7d38ea904ca0fea166c0070b5a017c319801b02ee0b34131820303f622940a681ff148211b43f68883089219dc071888a914b006c45242638036001c2d681770ab60ddc415836f08da32f402f826311664aec7ba89e084c718d4003817700be282c2688617003616b42ad83771056071c2368cbd14821fb405e84af04a64dcc7d38ea91f16220c13183fb87f60ab2505c00702ee017c00d85ad0ab60ddc415855508da2bb465e814d1b4227842d685550ab636842fd801b059a19dc07080e328360a1444548a58ffe20d42a947ed914a13bc2788583154519de33b80e5043e4b3233bc01b0cee17743f68a0a8cef50b433b831095db16b400d855b197a1ffa520ce2b0b06286e25b84c51259282e9518dd506212786a278d4a91170384331943280bf18d4003817708da006c16685ad24e618c49c4888b06b60dbc4c687e10fce2784268838f0dda370c2308e0f0b72017a4f0ca411c1e44d476e9472931b26e494e4935896e4e1a104cd8924361e5c104938680bf362402f87970412324a236d1af0a6a0dcc22b89f903fe116c173908c88b7107474387671d910c0e05a8d3728990bce84091a9228d0936319906082ef05dc30b824d0c6a001c03885ad0036367c9bd82f322fe1e8438789351536071c26b82c7060614d422d904b1b5a0b7c3f082030a9e047405e88e519ee278222dc2d72122156a181c2c70dda15549b8860c85e705dc9bd8635000e01c40e3943884bf182412f424d9436263418181770c6a001c03885ad038e2a6c376824d036a36243d0870f18d60bcc17f846d05ae07fc0fd8203157a0484306854f19ee278447280b51a6e116ca2649e19416278493b89ce957b006c41a886d220111b650d824d0c6a001c2d680710606263463582f308da2a9e08a82de85a74d144e9424d800e16b454d8177126a18d403881c70606286c4c6887520963cd480382d31b120b5c3cb87a10ab615548fe870f06b60de430385fb154e0a54877824d157a104c95d4abd8f1219f2126d2a3095e1a1c12687db016a3abc19f8a4a954f1bb4188946d239a034414c8281016a3abc8088e6722d608dc23d8a509537) (ReplayFast.packedGroup 6 0x42d41d290aa8d7b1af485149e994ca050455749e1a09e0e6472949df8c2240324ebc2d905b6014c0e64935a15a40ec2b190b88d7b396c1cf90a889f3371c0ff84f905c10dc635e816682a319441b881511449220e26289348ad7220c2b545458ed647f42a285f108f1084e8be801f0252084a4e9c09701260a12445c52f21d2222c88743718b46315a100c20100e10b2630482cb059215641b88379005d27262d18af0834b4fa40d248b383ee22ca402c2cd0fc220123f6c0b30fd925062d285a3128124461958329122124d625b897a922b493c5ea4913810a4a1493c93bc9207082c8f9490186460ca452448259a8a209456f48f58c6a0c5406e83312139238e790894c917b168c58148ab86460ca4578489996060c945db4895a43e16d42aa86091055222e0f4835b0b8d20ae6cc882a91070cac19189ee90e31694a48485b88462bf241ec33101911b7630186dc8c4f0c8c313482f864647ba15ec4b705790bbe1778e96903703ac76f462f804a18ba402c2cd1009047e29d811e859b14d41664815811a2052233c60f08cd077691980151ec21964022804703b91fb62778d768b2f18942cb47df89e651523eac5e51d1d1e0e273890282db0a3c0b646dd8c0e206a33bc299238118be00b88aa8c3b13d495646198dba09922e3c39127da349227cc05519c10cde751833709f1161e19483231275160e2c18b05064a2ee22c1c32906462bca2abc55706560c8c4894581922a0cb449e456b96ae0c9c4f84557922a0c9c4b144f99d462eea25dc4bb161e0c945e144bb86520c8c57e449d893a2edc1938a0c896712cc5e18327142d12ce1958323140d1276195832313f9125e8658e6b073e430a247c38f216d12361b0835f133111b626a90b688d3056c7b1445b88b613dc27489f488b72e4c27689f288a7139c5ec43fb89de4cf20d2c1a518350dd606e906a84270d6c24e41e583ca28141958bbe83cb0c8c1938a14828f14cc9d183e9028e11142b941d18b224e349c741bd84f2354a0bcd17f107a1e5c15586c726220a1a0acc2031dd905462768c768297052c51884f51455052e27b84f918f504f67de8fb91d3a3ed47db81d11e59037609e814b08b6037422b8d4506ea0db40038635003620349f281f7037904f60ac87ed01ba11b4229815104260c8c09e848f08d2168c5678583199505660a580070c6a05e422a85c50b0e05649f2417988b60374a1384bb03fa07dc0038635003605e43c183fb25a606f618a819a82f303740bc814b284e16c42f185dd0caa16e4246912082f3037422d814b08ba12ec0fb81fd284e006c0de80e70b8e12cc0f284a30aae05e20f2c45d0036039c2e3857303ca066c73f84968aaf39fc9fd4497840e43bc003861722fe1e54378879723fa125c2c492c6892f1f9c30b90ef1926502c17585f5058211cc53a836314f506f606e9427097607dc00383310aae001c070821d094605e4480862f037a1f5424b4557800e03740fb80e1043a07f422d8635003607940cd909925a6134225dc0070c6a31349f244b3937215ca246c4a3000e05e431784ba88db001c31a80da88b70374003863501b6116c1fdc0070c6a0c540bc84d107f5116e06e80070c6a036c24680dd000e18d43178c4d062a0b6c16c900703fa1f5409c9141022a128c8ca84a087f7001c89743cb91320ca41918afa869f11b445e413d800e4dcc2f6861d0c324de444593311759037606e813d0b5a001c0a586350036098c6cc882b03f6229401583fa85db140c71342638c120b24165825d8ffe440206ec0dd0919084e1098a7b0af629f2109c5890b062fd20a8c56b0af61624546413d895e001c06e814b0c1e0544229825d04264bd449a8653027a1c0c47184b705d909760a880dd095e185c0a5860f08ae4bd449a87650f72199c3d584b72615054625780dd029605441a7821325ea0374003921b04c6216c12e85830aae2e32109c213060627e21a7c14b0892115c97a888284bb183c22d8a6f234e291a0a8c4af000e185c1a7815104b90d3e257814b08ae4bd4645921a8607013c18142d3898a22520f2c635000e0c5206ec1e5029649f43f380dc83cb03743f3814b069e05e425180dd09ca001c31a845707a60f2c16983310b8a51cc2e6885d05ce0c540f2907e884313c42778b84869f03740a5834f08ae1f9a1a7c0dd0ca20d3c8908d890f421c3c6aa8a4f105d0d3e00387df05a74c949704297864a24f2132c2d905c204dc406420983320b7a0cdc199101a0b6a06ec209000e037449a819b069e12cc03d8b31065209920cdc635052e0b4c4f0832510e1037610480dd0296001c31a801b033615dc9c4836f07f5066e645819b0c3a45fc9b9879705a634644f08421064a16022c3c5dd0d0615ca289c51306520c8c56c451396ae0c9456d425da6e6272412e413d8c1e1e9c88e8617027a4c7c3334209829649f410482d313c20c942c342d386520c8c4eb4209800e052c93e8457052e097433b84b71391066e28988f5064a066a06ec0dd0296082493e92f48413082406e41518ca2283c42d815084131f8c2c4949482a313bc16940dd895e0544003834f029649f42bb835b01ba01ec59884b3126a099206ec60f243608246c4938708ca118c3cb8cb101ba28d24e4c85b1392486a176c2ed1609216e88b87a10e1e355488f41e583ca216c83248e391c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2024152802e98a7314c6db4c63835a4982629d18522f92c0e3198b02824f0b3c0934bf58a6247fa591c50318c51dee308877a826f351456f835b07ae1b0a06fc2c7026e460c06f81f71a11241e27393d8880323a48c28cca852b36cc3af9424837718442004153950a0d845414137858e04dc14a82dd1eba06ec37c9167061603840a94137858e34248c18137026a0f6c0dd4295a00e037e06f8295120e06ea06fc30b0612373406f4b0f92560d8c4964b0ba82a133a51ec4c109ae28f2581c2cf2009053e0a781b31b9e36a251ec2111e350fae94383ea80f3184427a80788383070497f47c98a7e311c1b187c8939313bc4e4412788d6049a515c1030849209609a88249453038407185c8815f0e048d280ae93cb0f0c85b49c989ce3072004c00910e9116622c91a8917b18d42628dec916716a4488489582d646b243cd0cb0aca411a25fc5b90e0911ee2838a3482f3046c0bc847b182a28a419584bf171616360039398897f0cac84784c5133912762cf864f0f2a1e8488e870f0cce2fd419e447b88f6046c0bc934101ba127223dc8f5058e037423d81790236193c2cf864d0b46322c51e86fd05be1e5c3d081290d8e1c3c3e68b03031112760f2906a88f705e408d81e5023605e42c68617183e28544c0887902562c8c8bf87970d8e47f4982847a82f305e425f849c84ab09543a944bf82f223d40038557097e23f223cc36308f105e60bc88f5000e41ac9cc933e82f323d416388950236167c32685a11916305c51589a10c2e131416f812902f1227e6999288912b13c447a85a710b7001c83547c986be314a246c48d0f91151609485448acf15fc2b347c5802e22ca31bc2c7189913e60ff88948937188498e43798ca24d0a1a9c3630a990a960a682a484ab013412a425f86a622f4587425d81ca45ea12cc25f0aa9052e08082868237052c90f82090c6a046c16384f9029509362d187c48237052c16f863504ba27e405588f50272046c12c814b05be02ac12e81390b6a27e406e855b0dfa1e5c8fe811b11ea04a431a835b09ae45ac126847b192643ba12ec14b05be16d405581f9257609565858f6d01a2095212cc4a3049a4132104c20924e1052e9c4814a8413182429a85370411052e0a5863511ea0b1c6cc82df026a01c49388cbd04ba4c8412c883482974dfc1bc863501ba0ddc0a584a324e20e3c44f8139022a126c27f92e282970de406e837306b612bc30b86370f2e47f40a54379a6fe272447a863510b60de444f81390236135c126414b829627949c3801f164e168c5a349c98c6a0d6c06e84d3209a227c09481c70c7a1e5c8fe851122d611ec6498fe890b718d487c93748847216c21189c8999712c49ac4ca59c5e08dc1158e3e99230abc82f4c8d826a0b1c0fb819910da0d5c6924c7b8462409a12cc0d5012e032c06b80d924fe451c12c48179496169454741e383c620d406b821e84b3006c049825887a749941e9425984b21f6c40b4c7988ae0f32141c2e705660a0a41fc7a5107d2b0e2b6942c80f701ec49c84b1158531b610890a298d70cac9c1426b865209ac9ea9276837b22cc017404f809e06f2634cb8d03d2187262cd2f1192120fe2f0883f05bd272e191832b1395089e11382ea922307b448844f9862a13e262bc2211e3e51d203cc36300f1312e0fd825c988b416c80e87d9044e47ac8494b358212117a12ec83504b927969c385ab0b4a007c642480d93ca28641938bc48ab316cc304880d06f21562581c2ab25c9084658182108f6718443d94a33966a333a513cb3b18fa028451949e586560c8c50441519dde38540ad8f2a8297183c6b786370296289c3cb924b02a1029e3d280a6891f134424747758eea1e9a276c9e509ee13b459949e593ca13a44f34bf585564d525eac5a70ca523ce99685bb11e61ee25e5cf6b19052f063089484976f31d462583d918d12e3619187650ca61c24381947c91572c7445549918cfa3f2a24bc497132239841d590ba93230edc1ce8e628f93262c3e4899096a32f1c8d24af3971a2d445794b8da17639841d490be96a30ed41cd8e62966b2fdc1228b4e95e30cc45784b3189ae130486d4af99c2e2be47da4b1d864a0ca45e24b1b930e0c8c4ba48ab95fe0c8c5884561995616ec654446f8ac2157c81e44018f5a10048eb876f08dd22664558898961b188c333922b0f752c2ea49828096072c0c653835d06c23232581c35f06c231f2407c80f10bd2bee308861313512be61cf8fb69223184496a458192221602579ce67073e431a578c51113624362576ce4509ee13a448e49dd8f4a27742ba4ae98c0a2b9679f927905bd2b66913827e95a709940fb81fd033527ae32c865700fa51cc4f549ed93da3fdc50444699e4a11a47424a639b5a07fc30492b093ef07b459049e180ae27da1dfd2591fcd0ece67b83bf07662782527c65d219d2236427888d005d01660868058948300ac1c04a3189f60dea506ca0d1c6d1af681a815f1e79186e30d86bc944b28942b0856321592896817855f2075283681783a520650ab602a82ac800b28341168004941b3c1c0ad8f409417104467149fd88220dea202c40525cd27de9ed838093d710941f4484d909a0d440fd8380841b00d4019820c85c3015402b82e093c30efc96e44b5896a27aa391c72313c2428472c49efa4f23cfc17049eb9cbe) (ReplayFast.packedGroup 6 0x40cc074828b16a503fe81780cf01a2034c81b8f930fd63ad41ee9031187e033c06880d3020e40cc7c987eb1d6a022c07f8e3700b604148118ad50a02095c133825b1fe64084151903b0a1205b2280c0cf01a2034c08390331f261fac75a80ff1c6e10b456a80e910461b821eec10720663e4c0829023019e034406987eb1d6a03fc71b842d15aa0d2c1f98c8f17d61a5c34992290e22507c28083dc991f034412b826704b63fcc6b29020987f041c81980d307de0fe4947902c97f71a345a9d16325bd2b56083903320720ef471b8a4381fe3e4a483c9071c6d272615190209217351c7b94907a05e23361d59038820f041c7c9445389263cf21fdccf927190c264e4830908a60fec9ad8245119a0abc4834825855637821fdc3fb1bae241c4128cbb0dfa1e8438789c90612287c2294825800e375c65d47e788ae2092184c30919760c243f38651273227223f3c0dd19751b9617188f48d5306cc930430986124cea229c4ef08a50c268b584e529321f9c30280ab06120cc40648cf1228e0aec6f043098c0a17e418991150612109a28cc62d262d0c76314864284034a548db416b97f630fc9ff816b199a2b543088c3f06461d942778ca882d705ac521820103d2242c10442018402290c0b5cc3f064649b43848cc70a0605ac18e42018a32242c37286a904011b9666686e515ab168466846e599a232a4666852f0c22146461f83230c3a13bc647913925ae1ecc05982ab05de0d6c3db84570cb5146656a8c3f16a6287c15787090dca1464668452189ce1482630c623027d317e6e28cfc8a0b14148374c5da4fa4a6a447c97519ea261a16ac2d5111d316e28392cb25fd315e279852898a7023c67643bf877e314c1d583a31c3d314e7ec83bd1c39300e8cf92709793006441e8b79a50a020406981031bbe27aa58cc62305d650248c54b178972314a54bc15f05d246241a0469f9632471a11ec1ff0235037e11e8c5d18be2a5c11e8c5d16f20cc458b8c5b0afe1a7c38f80df18c12de654b823d18ba2c5c62d857f0d3e427258bc69f152e08f462e8b17197a315c5bc820b066240aa58bcc03152e08f462e8b1706520abc6a48b7919e62f226a4cc03152e08f462e92770e16375c9258d488d3f08f434f81550626318400386390f2a447462e914b047a317462fc5bb18bd354e18981549a934ec4630423d847a16e44578c61143b037438f48af8c52375c6a4457181ba414a11ec23d1a9a23d4630423d98be0b1c3188c03152e375c63080dd0dfa185c3cb87a10ed61c3c11e8c5b225a443c58b81e90b620b7c0a58a1d115d08f63188c03152e14cca13811b0ae22c5c0f48207047935363148d498cda05543224a1d9792270c9799268915f22bc2b88e4110e61f3450e420d841a01ca1dfc3bf1c4934fe54190f3139d34cea188d33047208c48124d339c9208bc71c4c7398e616ec63a4d2fa20214d497383ce9a4301840488431245d004631980108cb7196c7654d03846a421a678cf3f19e133ee7d5822f1f2933660af8e248e8311943a04385870a0e741db8e1c999f16843088c4f25ae1eb41ad81e90f02171a652c37300e132466ab8fa31a052bce0f4937495e3129428384ef15cb466c97f4a53866201f2324c62b0c91291e40f8aa101ba3efa40fc66d273911461cc8450886f47e48ee8487086e207c71d42d59ea60b524c8c85f2026422c1198e6a90bf217c7248237200509ae157826a90bf08d411c8e2c82ab133c0aa43859f9e0eac70d4155862a1d6c0aa81e18c0a2b9441e4155899e078418a8155278e0e141bd8f3f0766078479f8f1f066212b442f8e67208608c486d463f9fa63f6c1cf8e2082ab07841688385062a055431f8d3d1e7e333c4c8415583c20b5c79f8385148e29040aa81c7095a1f745784a4783c23cfc57989908c4f294c5238a4b0c4e29220f0c1e1062a0e1465293c719e20dec6484ca599b20c5426785fe9923133c1d941e1992233ec16f833103c2052c42f85111949052e2d8814a9a1f343c78c4cd9a4f20e145a88cd899230e1418a8c9119d633ec4c893c714620b7c9cd81e110be1f6c3318122994b19f46524d0f9be605840ae8e0699f732441c2831519f64f1c1bd4cfb99220e145a84c91899e32424c8c331038e14444c84c91992233c41c28cd89923324418a85ff8cda0b7c2ff864299230e1493c85110cfa071c6484c638346318c0d040058a1633dc002815d02c2380c1178e00800b001471e822f1c9533de234815d02c2383266cc4ad099e336213fc1df1e4609fa678d27905ce021416f80cf01fe4aaa520c015148133a648784f71259054e0a98a8a994b329486f4ce7a08a39a411890de82970b9c0a5808499b30cc486d90bf2022470c7334c919faa3e3471191c31fd90e1618a8c910b5a19b466c93c709f2133c6e482d722de19b41c287b122525014670cda30f2533662678315192216b4881866d1b9207fc1c2841109f932462678c9099af03446744385a60233bc1c24ccf8662125a648c3150cda36ea579c33115e5217e42f89288fbb1f7482548a99df2387c0ad8f3290bf29845418a730c4e2a5a29ec2cf0a79210e8178437206d203e9908097108622a442f8c91101e2432184d14713721a1c18442a5a306014c0fd82a5103132f60ff8d0881bf18b406f42a58c0e180429a82a488f7140c23d42a58c66)) (q (ReplayFast.packedGroup 6 0x1a5c005813083eb01ac81a9033001a3c0401d902f074210ac0b683ef07e640c45949033085240d2099c42b026501ae8179033001a3c0401d842b00d640b4099c3f9073205b2035c13301a60f1c0354133a0660034780803b002638dc682902d141a4bb408b868907de0fcc81880e9205e04cc59490368267004c21b8f931e7a34ec08e813283e7034c2068d4b01320d4456991ba81d311f404c801301a603a41cb83c7078640bc71b903320724bb4215868923ba0e4c512844507ba3e4a074c0e9206610f40e6c4030f263e4a074c0e9039a38da074cf9308fa0d4481780e901de004c0068f01007601cc348873908561a248ee838d001607cc79e8493206e026406981f5088a0f720fad02f0856018481d902b00260034780803b01de01cc34691d92046142472e41f380261a3c8af842b1c7640dc6b09390839b034c03540e9889240bc1d080e91419062e0068f011ee605fc71b8013205a3414819902f24ae0d1c97690390d124774477903b0b96174c2e788ce82670fe481680ef001a3c047b9817f021e00ec00980d3089a23e41588e368183034ca1a93ac80a74afc9d08bf8807338dc766868b236604ca019c1a7002647e436c878f05120b8c197902a801b004c06984a9072e00cc0e6902d007200340be805307de102475a803f022e38dc3f88787206a40bc79e84830182029434b8693241210dc872890b206d0306254803300260e5c006817d00a60fbc01c84091d6a0734816803f022e38dc81787f1206a034c3c38f3d0906030494b8f930e42062c8af824a822f4bb40758cfe80a700cc01c800d039a40b425480131af63e4c0ca805324ca0f42029c5d50fe234bc4018052801b00e401980d3001a10247b6400d81a6003420f404d985615fc614400d809a0032029cb0f12650136254802b006600e421e845707cd0036034800d10fe202a006d0391d6a12a41cb801325da1a2c36780eb039a40b401f813900a63fcc487854103ea07cc050800d21fd00e60e6902d09520e5c0699031022e04543c38e37207200e409c804d00a60d2475a4039839a40b406981170f0e38dc01c903109520e5c009817d06763ad497680eb07ee33fa08bcf3d2062073481684a9072e40e418c9035022e013402380531d6a38dc1a4cff3101615041a44319839a40b401984a9072e004c3f88e37205e10c421f819d283e4ff475a87211006202c8af83191a6d10fe019902f08fa121c81b83d3887e453c7c941179e7a045c23e8481206e128c8b2838e822f3cf481884a9072e004c817941f0e42457c8728f73022e062c7c94117802612a41cb902f283e1c848af90e5022e3dca19dc1931f25073601984a9072e004c1e183c5206a38dc81781cd1e7a120c1f29031033a507c75a872101fa457c18cc1910495073606983191f25071621f833a806700cc25483d31f2505168ee91f9071a002c0a240c5a06a019628f903280673e4c81984a9072e004c06980c5205a01541e38e37205e00cc28a8139039a40dc0858f3d090e019471d4033a072006c8198e3701e6004c0be81931d6a00cc976868b237a029480b83ef20620d4430c85e0818b03149328e36818b034c28080c503891406009817d03261402254c81f095114066828eb48953135c81a84c10c9212b481a443b919a0672214c51f206d107e3d18e36807b004c288803c85471d2c264424ba1ca3dca0ecc3a90906067612592ec807b26c481b40139f26076471b801301a60c6435e40139f26071c0ec8e372072004c1d5902e80270a8c0be8013207207647c98573144a2a7401e88028027067475a81d91c6e00cc075801320663e4c2e9844120461e4c5a983ef19fd0a8e00990331f26034c1e190390036115415183dd908240aa151c0132066115c816902f20720e5c0be819d1d6a076471b803301d640ec424871d0e4a46f434880a501464b7c1fb8257100e40c469784a925cd076600990331a263e4c0ec92651e01076681a8f9302ba345479e419d9f2607640c98f01033a38dc0ad8f3d0026478c819419d9f2607640c681931e02065c0099033250a0f2481a815d033a3cf20eccf9301a607141738e371f2606bc79e815b08763c02009cf93038e004c7c980d303263c040ec8e3702b60c6479e41d985ce004e7c98013018b06c48154075832a1732009c01324c23e4a009c0d3002640b447c8e3700ea0ef481c407584b605f475a80d3002640b447c8e370066408c0ec8ff31c8e031439e807483b3096c0be8eb501a6004c81688f91c6e408c02b82a3206202641a88b530d1646f440d81d920410a8e12d817d1d6a034c009902d11f238dc01983f3085205b20ecc1d90335096e0e38f9282db03bc41180a48027034c00983970762021471b40139f26004c01ed1d92055004e0098e3720463ad45fd83f90d2e1cdc370841f25de095c12d8ff3139240ea009ceb507f200fc0b68013002a01247f990390a820a8c8119001083e00f434b800d0e2d0a8e151902e86d305f40bf866f1ee50a8e1fc803f1f260d1c46b8369144a1c4c41691dd206e234c243847d04cf34ec79e416d81a6451a083c3f90d3103fe1738eb481f34774469902e81d3471481a40d3948603e475a8107206640bc21580ff01a603440658e371f261fe481180e907de03fc07c8eb5020e40cc1f9903107f22ca481640f981f23e4a074cad5020e) (ReplayFast.packedGroup 6 0x3e4c0488045283e01043578dd3237a219c1ef8043206e13647b9805102fa063475a803b014a03b405486712046095c0e7824326d64082028cf93035a0e5c45b81748087010c76e902a808740bc01c9031069610c479e8001008a0e5402086af1ba60f7c2dd903a808300e4818902f1e7a0004022941f072e0d2c2188033001a3c0408680610122004c069948d1c76439417190371ee640ac19c8ff30082010c1ef872f0cea074c15090208087034c04a87e50072010a022c00d1e02043401c9031069610c400980d30e3a1c846e9915f07be523471d90e505c640dc7b9902b012a1f94021c2a1248d00ce79e902f007240c40068f01002638dc01a8033120e0144a0f40339c6e000479e902f1f2611f42439037036600cc21a8a0c806700347808035007240c4817843100260f4c81980f3051601ca000c00d1e023cf40868039206240bc2188f9300260fbc0009033006640b41fb8eb5008a38dc92b8081206e06cc0e2804319be0146390872522be1a442489088808b0034780810d007240c42188f9300260114695837f22aa05f47b99035034e0e6c2418bf9028a1a92019cf3d000240cc1f7902f01a600cc75a80511c6e0f14a1a903703563e4c0288e370e6a40d4241800d1e0200e4818801321121adc392941f074e40e2028c0392062004c02881d92069014601c903100260f0c060843a80673cf4000903307de00e4818902f08623e4c0068f01002635ec07e87b1031a065c7b981a70066408c8df8e37006a03c4028903507861e4c22094990ae640e403882ee80a30ea42418073028a1a22019c0fd00a209ec20a400187de0034780810d007240c4817834b00c23e4c048801301a60fcc1f88eb5205a014492e91bb06fe05f47b981a7006603cc07a8e3720461cd41398279206a40847f984830002074c0074033834e0034780810d205e3e4c01c903100661abc90491e51a4205bc14484d9206e06cc3f5844720760a3c149902304e64082019c1a708920034780810d007240c4817843100c23e4c0488013211238ec2419037206a06cc39a8e37141a00d403980330d11012e330866d099900e67c9800d1e02012c81680430072004c0698d7b016a3ad4029843d08121e4c81783970792018471b903900b20a24032903b0ae62894424843904ee34b405f805a80cb102421e85cf0b96503ca03405b9c6e004c9148725245e1a4407880772046013c403405980a610f405a8eb508121e4c1cb902f009640b404c800d1e02004c069826110660fb481b88431ee63cf4243810f00ca38ea029d033205e004c025902d016e38dc76686910e721a34079805b018a02d475a80c71e7a34ec02981af002a3dcc04680e703520162073c42b009640b404c80d3245e0a2407384452076314c147902108a2408c1f79152818f10ac06280c70026012c81680b71c6e3b3434491f90d1a03cc02d80d31c7640dc6fe82611ee60a2404681a7245d031e0068f010216043413340c5809640b400980c50d123b3405b8e36818b11f402580f9205902de07f80b58072003478080b51a260da400540b5816a026c71b80eb1c6e11f4025902d007200347808013205e495c106868923ba47e466f80c71086422422940b5809600e40068f01016a3dcc0bf800b1a26495c006803900963c0405a8f7302fe002c6898e37205a010c009811707de062a05ac04b205a0034780801300a63cf408688dd206e40bc4218e3b090e1adc3928cdf073a40e2040ce3b090e019635b872519bd012e01c800d1e02004c0f98eb501d240bc0259033001603bc0bf8f931ee61cd471b8a0d041a1a240298f3d086e016646e903680a7047469d404b807210f41e181cc8073012c75a8065008a00e481b9035001a3c04069902f08fe014c05b83ef08121034819902d11a65224a0c4053807240dc81a902f001a3c0402c8f73021e012c75a801302fa014c0f9902c80cb00e481b804b1d6a40d41eb8d7b1c6e019408380f12066408c7c98409009e40bc1d48081032e1752040c47f001a3c0400980fd02f240b423882a3257d00e60258eb5274e00e405980d31f263ffc1304039801a3c0481a804b1d6a4e9c206902d08e2010c2049033075a0fbc02c8f73021e004c0698039016a05f45fc86ab0e320dac29f8d1d001a012c75a93a7081a40b40698f0100b23dcc08783ef081240cc01c80b502fa004c81a8bf900860eb423886ab0e320d9c1a2809904c900e60068f01206a004c022803880b3012c75a8081206e01649f8408181020312083ce3701e60192040c04b1d6a504c02cc18d1f25012e7c983d70096041c0989036809740bc02c9035001a3c0400980d30102012c3f7902c80b340bc81a800d1e02004c1cb81f508920f94816903908e2016479e913d206e11fc95f871d0e4246cc3a682b509923dcc003878a80b340bc1a3800d1e0211c401d80131af20434241824b03024a5c0638058830311c401d871d0e2a46cc1b38bf909e20ff40c0852484974b0c8b092be83eb40d481984290263110c8ae41079c6e03ac032d0352062019481a800d1e0238dc01a801301a610f4083845f072e01cc34491dd07ca40d481692bf205d041e0068f01006a004c06983ef0812100c75a902d076a045c0be817f1f2640547b9406b99aa3dca005d03301de0034780803b002601ac81a81f5205a0eb42388cd3020e))) (q (q (ReplayFast.packedGroup 6 0x19b40d985b9001616c40e680ed0c2216842dd89930eb6176425189770892073c3008791122e07244c780b70e82262a0e7c1b30b7203142dd91c91325073600581b30b76509c4c9400b836616e4062866d0fae073407685ad0015073649f801303da25dc4b280818b4a0202005d3010bb616ec4c992fb0cc61d9c3148533001506ce0d9897712ca0c8c07685a10c22263c2738503272506ce0628013036624fc4bb80451bae25520d9d4271326187c4bb8cf512c90316062899701ba004c37e879700e21dac8e880ed0e3651dc2d0852f0ae20d6c49f81e90b8e1232062c917132e037406289770dfa185c3d0870f036649a44b241b392ee0cac06e82af127e08f407685a1118901ee30b91728027249c009893911ea001c03d9398802701ec00989330c2224dc49885a118c2375c49140c5802624cc308890f19d2249c49b85a1054d01ee49383231249004e0e981cd002619b42d681cf00f606cc497867b0aa6180454d80f509460c24496847306ba24ac13880c4839f0d6c0e741d3925a119449841cf80f6128c49681cd003e24c20e6c7450e1e07344879461124d07363a1892d0c260c2427c892512420c943d785a5126d01ee184892d002616b498a866d125e190c23184a50bf64ccc2a991fd1169004e49c801314360c2449c892b00f608f4490407b927216ac90d83251249004e0e68939143636243cb860f002601c4487823d124221c449b401380f60dcc22b892f00260f520e6c4d109ae07161b9845700260f3a03dc93908fa01ec90c40c5838e0e1406241b38c42141c18484a3279906be15285331031051e93e8146835316cc16440458c4601120cec12b162d065e4c692d083173c7c13f414f8362053a0c0c4f508f10476275811c82ff14ec484416f834e51920a5c0250f89048e0db8122828b14e44ee41338b660bca098d3f1224904762d183fe822f080c625410f80ae213201fc03f026501061928040820f12e477d8363279d03d65398a83064603fc07680f51526041c0f48a950c3a2a7a07ccbc91b9503d607a810701f24f1c79f842701920c4c198410781f203d488a8107278e0cc490292790191041e07f80ed1526169c54f80f5222a298454c85bf23a62a743ad84a3152a37e428240ff81f2209c10480ff103e03d207fca8303fe293419480f5152a041c1898a6101e22a741848a9908ca2a7c2d280ff0f19041e3098a9481f3041c53080f9222a03d2083cd3f0a062a6207fc2c114e503e64e780f5152a03e418982d71252071c09583311de503e60e38a4681eb24a45508a83249e29ca079c5a1111503c62d6922081df001c37e40ed979a301c19180ed18de163446f40ed980e0c8c6eb8b7d16464642074cf3f0295014e8fe875100a5039e93584570b8a2b7c6a2836d1ad9016e02d89f881b33d1c726815b1e19034e942808519d628aa065c3130c5a0b1c67580c7884e0b8466e405b8cda0dcc22b805a818b3f7c7eb839f1c49030629787b2817f16ec48187bd257902de4c7899507b2262205ac6011b6102a693d8554814b4bec2ec4081848a09aa03fc5a520d501de30f92b480e7187c447406b900a0e02032c0fb0f95018616587e10ab1017e06e86a080b716b49da405982e2203a029c465042501460038048808314c42dd804080930c24835404586520abc95a40438b5a375c91040418b4a0914160831a807301042c8803d0026109c1528397002601042c88043000200e406c80d7008216442e440438132006c85880931da6025c41c89051006164c2e9824707e642d2020c03d08fa0e5c0eb80410aba07441718043012a026400d90b121563deca25872122be4a247a883052139010e0208533007a075c0e88013084e2062020c03d00263c7c8b380d7084e0a9201ec01326fe49c49c485ad06ee00f40208043101609640a681e28087010401e92710a6e4e249bf801300861f6ca1682fb00bd010e01e93cb02364e240b592710c02181c00982f10086035c06c890d0b9216ec3fd4043a71249c4303860105e20104009937f06ee00f42fd8609106a0534188804305361fd2021d3cb00264dfc9c492710c0e18041788041023605ac30f8309007a0d6c3b3913520d246d427f8447094604a433487fb0f72463c2b04041802600f493885372712088440593cb062900f608d93cb15ae4e240b5861f0b762a4467a8a80806700cc01e8e890466407a01ec239046a38ca019d0951c9e08dc804401380664dfc9388377078e18249678013154e20d2009c0330b5a008c0094039a8a624d201ad055213900ce4dc85910092451c15981032899004e2ad855506ee23e40658834801b33ec7e6400b81a20a7469840019f2600e4818800d1e02004c8178431000200cc12d817d001600d48df902d1a2640d42389297134a1c7481c8649236626bc5fc80070cfd00d68178e37119a0034780803504b605f40198039206240bc1a58f93002606743cd8eb523660634035400b807a096c7c9817d00163ad40cb818d072e2834918807e807b096c7c9817d00163ad48198001008203cc01e4041807240c4019902f283e1c94348825b1f2605f40058eb5000200347808013289200f62de8e36806711f401e4001a05e3e4c0698f3d006600042438483206e40d428a817d05ce3ad4689800a800300cc000800d1e023cf40868039206240bc1a5843100c2) (ReplayFast.packedGroup 6 0x6de04484c51ebe18f40038862831b169445040898112023404881b71002353c3ac8703031906de0db8327065621ba0dbc4f3011a024404581b71136353c3ac86cb030d06de6af82650d8906463088bd4831f1064442418d8112023404787f308321fda091c4a52665022604488a7011a023c13388888113048c189812301120234048808b1d9e06447bc412381120cc4046809101163df476a818d1f890226091808d036e13fc044818f109621bc43183250d4e35448c5418f811206dc27f8123011a0244047818f04961064a1087010bda188c3ab84e310d1063e046808f04b6211a044c18f036e351c316857901120234045939f026a0c4c16391151d264a1c3f0918c831f06dc6a3818e836f023c10081b704a2022c761818d1f5106de091808d011e06dc425884704cf500c20c41b7836e21bc442830910ee1694129c61311e106de0db8277011a023c192831f1a321c2437f87810122023c12985a50b36166429585b92391094e93688a0832306449cf41b784a206dc0c88201031a023c9cf83311f4906de128820104a6022c0478ebb066206dc6f38eb90ce636a2129c253011a023c283861f10f63eb444b42538402094c047906d0abe41c2129c20104a2094c0c8939f0661094e045808f1d7a15947598d171d75080610082518246063c128825301ca4a320c7c08f011a3ddc6eb83308247099c0918091011620546859499031e3a92091c27104ce3cbc045808f1a0209ac28683310246499c31683ea84d7099c1354271a52a36541008267011a022c74a426b8116023c75d4267861202cc132873b0eba099c45f889b10fa234419186130f4e168c47b42678cda02340488d4f0a061d5c3df82671122462c232843310c5099e04680911a9e1d643818503011e106443b920f0f9d0996046808f24a6099444d841910f909963a7808d0122353a12dc8450c465082125c86f10c24e5440e4201a58a0802123cdef216d079e6eb816a83cb22b428e91a2837f23d40df8329110623d40df8325065229c447a81bf04ae44ac25d41bf800e0c242d4906a829b0bbc79f86a0824f05c41254023829a008c093863308d64fc42504023829a18cca2d825b0c6611ac0a684a104ca132c01e83090786128c27f8129059e00ac014835b037e0c4401180e31fba2b0c0f282470bb9008e12d846b029a18cc16784a1078609940df8311007a079c26584a309fe04a41ad8d8d03ca0c240118335048f0aac79b864f0612148c2e08761184a492c12341e588ce0c24909880d03ca23f400392ea83cf00ac072821b1fba14f20dfc1bf03ce475415485dc84cb096c1e383c30c6611ac0a684a1059e00ac00a82d710b22c0c6d3842722ce15b40df91d50bb9096e015825b234909867f58cd91e71096e00a808308d60534167802b0c66096c42c8b03084e45e447f425b829a18cca2d82598626135a01dc01b09ae130401d424b80364272123c0070c79090e1bb836f101214cc0bf888c842714b42bf88b283bf077c791828083033bec2f88180841b196448986ec83bb1afc0ee8b7883ab12c4429409997923f7204bc1ff05b1025619187aa807742dc23e803b1ec60bdc86d403ba16e0b8c01d8f25012a0bd486d4095812a3e0494486b50772025c83e905b05220b5c622403b85c602547c092890d5e044404c910701263b9404b907d216e00ec86d82f520b607541a590fa83c705c486d406183c60314030896f041a155c6eb896d12a20cc48378dbf12e61ee49e3852f0ed625a477d8966841b01844b789730b4218440628dd712a2188c09f896c839b0c2489c406180c2259c4b981cd12d90186106927d03ea133c0f187d10b664b4429982cd24fa3cfc350880500c2213a106c971041a187c4b681f509461e0a106c9710b7625ca0fac1f51276004c0f180c52332258c19882af2116198c9308fcc83eb078c06281f50cba191c4b685030c860cc48ab90de83eb03140f19199066236fca4c41f381a61a820f1c1f312d2078c4b784a5061225cc062801303ea002c02d89670b4608344b885070b764cd40e083f118b5083602180c483eb031433681f308fa0e5c2c285191a9a25c20f9c1e312de03144b580132796002c2c285ad1bae48844b841e38026031433689690b1615fc005907312e225ac18480c50a0e1d6c25185230c420314283866d0ebe1d748fe911d0ba2199425f8966818b25d4062897283b3169c3b584f506c6151426d41d3800e18e20e6c0c512ea168c28183d9266a25c43ad857709460d6c3618968818b073406e81d3018a4b8a0e9c1d90b42037411e896f0dfa1e84387926d130107360ec85a10c9e03740e684f903a507360e781cd03b216840f18635129235044a585bb1439078e2d185a1128208f44ce41d98612073c8e881d90ed6185c06e81e303e6222c307876503ea0af44b4832312f507d64b3832312f107ce06e81cf0c2e183c2ab8765118a139c48e41e3839e073431a893b127a217445641d9839e073430781d906121d942c3893c83b308f44b7823d039e037430781d90eca0c8c4c041d9847a19440e9d3991301073e30b80dd24dd07362d2860f039a25b427387650652258a0e6c5a50c1e0c940d9c3090ec90316281860f0b0224744a380c512da13cc2d287970f4e03bc9298d7f12b5031648e8871128d002e0058994816f0c8c9cc400b818a)) (q (ReplayFast.packedGroup 6 0x960128007005100ee00180f5058e0b7c93c87db222a002c67787fb18e6001c08d802901d9009e16382df24f24454684800301ea0bd401d8c0d16420abc013802501da16b49c486768077000c08d80ed000e002c014c28d037e3c84580402790be422a012c9f7181a31d4590808117a10046001800b01ea135c2608e85216e0b5c76884691fd60bec6868da311820802004c2c705b2445416f800301ea135c2608c4505ea2cc2001c0110006002467883b28013002418984c10022071c001863f1fa63f6c46a83991fc9004612c80098006002421387230c36460c57c92511b46071c3c9814f0b5e065402540099e7e3422001c00319d600443188009004a0bec94e40258a6618c42139183058e1e9415681270c310026008863119d60b1c0638011019618c400182c705f602b430080091a7a0092004c01100060bec0568355234a18043038631058e0022008c01100aa33ac00182c71bae009c17786a119ba18cc17f848e804f045402a8071027100466758003058e375c0088071004e0b6c6eb91b505fe07ec2a780571bae01c40e38ceb058e021c351886d157a035402c8df7092a3faa013c1c7058e0b7408d82f705f6349c1df87f501fa3a7c4ed40119bae33ac00182c705de1a848c182ff0f4a4cbc16f400983b60b7a001c00919d60b1c001863100221a843d282df00aa2caa012d4271fe24dd2008c01b000618c4004806b06260b1c0088ead26ea2cac43983510f4a02b48ac807c8023009c001800927122d42001c00304b201aa001c00900d60c4c67582c70f1200440b882f905ea18bc001904d004a046c047402599d61bb417787d900263fc423440038932000c10a913d00aa096a008c00900d60c4c1638025062200442fd904d24e20bbc86d40258076087c012802d005100ee8e6806b004e0bf402a8ceb0f12002418982c701ae03840728299042e51cc00187a5033203f48d2904d2696046c757851b1a523a0a013c38b001301ac18982d7001218cc318802709aa0bbc675808d0f1244f4826846913623a0a013c06b0626002431982d719d601c426a81c70fba0234003807280130b1c013803b0a9e15440ff80bd0012183432a91b12546176a004c03b03f602f40b88ceb00d60c4c2a882d706b6180c36e8d9f10d6134c82681250f12104420981a1038e2394004891b00e62bb49a28918817b33ac0358027062600ec0fd854f00ae0b5c163831122ce035c07294730c1a21ac40c8ce3024a134c826878921b610442098007034201cc7ff87dc807701ac1898027058e053469e402780ae01ac16b8ceb058e0b8c2ae803b14820e041bd89e119ba043c01385b70caa1b4c35886ad00fa02f436a8687021a09e420985df0fca34d4396403b8a9e015c03583130336009c00d837d026e00ec26a81e2833701ac2a780ad05ea15bc0fd82c7033621b4087807c833701ac2a780ad05ea00ac0cd807d088a3f720cdd16f0a9e01ac2a8831319d6206426992af0f1101ae67582c7084e01ac318931b061605c416c8da5033629042a78b0b2299066e3188ceb084e0b1c6d28a41035e4134269849f216d01ae67582c704ce0c2c6d383070c5a527402b916703ae12d406b80d101ca09941ed806b0056066c7ff84d510ea01cc003824684cf0b1c133862d061a1be488a4267858e0b6416386f9061a18cc02b8ceb096a05c4343825d04ca4a8c401801313c207ec035802b0336204c269887484cb33ac04b82ef2156397c1d4846c80d7201422f40298052005c0359380840b2234299820484b71f6c3ee801283bf3c7c0ef42518c22184c5ca424b83f216b4a0d91930572176a0f9c5af09f607cc8994201840208b411c905a840331ec84941d384623cea0dbca6d157e063e0a086810a0e17d42454137a35e1302039c9af138a184c0c7898700e627042d0813718d6247a039c18f03fe4e240b585bb00e5063e4c38b1b0026253c15789af0c2627142d281cc831b184c66d41878652084a0a3c32d042504de4c38309026e13e44e089af028e184c0098b1b138a16842978c4f227208d43d9413789f227044d780130016162c1848b1b13be2712029c053026e1d7c6be414786b60d8c99489a2812319f4288910d220a03745db408f9a221444741408d84c23fac7ef800b07523892045c5a5207d0226048808911ea051c046808f011602240c388f48123022404588f501220234047818781de1e5c68c818e8123022447a80910f0a492c0774091811223d40c38277011a024404781b70bd617c42f981d30f2e34643a88201031a0c242dc84e10b321694044823d10ad0806045808f222622020dbc08911ea061c13b8091011e16742dc818d036e1e5c07741b7811602340478d19083222020c6c0891c1e23d20c3c091011e42ca0c1c63102320d5c017414781de358c6da408b811607a404488a1031a1e5c8e88db502362272045c1830fee022431a80910116023c45080dd030e22740c6879723a2046c11e8071233e3b1483b90b31162051c13b418d836e1f4a0c3d10f081636d20c1c0890306227408d823d03d2212c19684f3031a0224307808b011e1ba20c1c089011a022c47a82c701de1e5c3638187040207a416f812909e6060a0c3c08911ea03bc3cb86c7011a022c327864d030d080604488f501de1e5c68c876b10421624046808f0a8e17cc43783270641) (q (ReplayFast.packedGroup 6 0xe6048802100aa198c770876728e619b401c804194022cd201cc66d0042015499080910126198c77080f1237e498433d81170786055c32187dd03ea382c009816905aa013c01c894500822562049c2d70c960f0c9ce409181e2008402a8cef2601023e7e287731ed102366d183ec81134334864804305d901f633685ad0ab60f0c83c40659db239a404f90de804316b433685e30bb611040108dc90eb64c54321864b0bf618b42a983fb05ae05548df921704de28a40ab81cb0fba34cc00940218b5a19b42f1802100ca01ac1e184ce80d719b42d680b50aa501962d6866d0042176c6eb85e30882132c19880991b6100862d6866d0bb6375c1fd85e31a260194265862b273a008491084410b5a01ac2088a4e80d703fc137849680431f6c168820300d615dc010406b8cb2282a010ca2925260082032c5ad0cda176c6eb83fb0bc6344c07880651006055490b8a290041019602a866d0b5a176c6eb80f109ca178c68984a30892110431a853f0026133c1cb92170f6e0f0c2ad85531dee17ec51485c90c8a055c0e582890c4e0b5c9b481510b1e348c39586ef056e0ca40f740558b6a36ac33685b50a66092c032921f03fe08246e8805524010196336824b0c0216d46e8840f082e480202bc29f0bbd015607e80651a95013e64b86131856015465a804f00ae320427c8a37049a32e202bc055196a013c47581ff047a06a40b5809713f2354a02ac0550b4232e202acc2b0c22015c6eb805502d62f9c3ca924b064644740f2867880af2e84615861117ce32bc1918c6080ab03bc0f3404f809e2cfc02a8cb50b52184461583291bae2afc5d082af24ee011489c87090b72015c2c580df24d613c464040578ed62cfc02a8cb528ee32e2027c16b00aa32d459f804f10524e5a02acb3f136a01540b59241009d01564da8c2b167e0ca455f82af0cda16b41a1870b0e1e1ae402a80df1536130c037934f02ca04a409d84cf0a320cc4687405598560ca402d8c97190216ac0c6404f957e30ac50f8be6808711bc43c403b80762c140278c250612308c2d2858306e900ee0278c25007607a4021403b809e309402a803b2616013c6128c210af61c7a021c043047a307a02ac11b183d013e02785031839013e01d8c21150a375c5b4820b17720b0458c404b8eca4cca021c03b1842010c2bf8a848087308c88787690de2010c01d8c2116d22ee4a008a84808700ec610852d184616846eb9143184900ee542803b0cda1d6c2518c2312f6012c600806f0086307c297858b03e2303c2d781f3038e38941f188d50bc5012e01d897b1bae2da49e58c1b0df62ee201dc893184a00ec60f85ad009618c40048007032e1a8445c404b91ea309201dcc2511ea0b1c025803b05bd012e47a80ef0f2e1dac542858903d2443c611403b984a00ec54285890b721c7a01dcc25110600ec2248b83183900ee61285dd23d623d40028a850b12185c6119349079d00e65f48ba3185a20bc65c4029814a176a013c04f01f646ec2ad40098a6618c400386350236001416381fb02b2002416b84d1071e3c940f18dd9028a1444017910d0d4626c467b82e51fd500961219272803716845c0400f8112003a008c08923b50026299910106de004400d8377101218c4299817f1a122634213855100122292008cd090a6602b401c90ab1c1e009c93e83970aba26e472f8025088215dc1e189e5251e4534858944b0e4a1a44008809311da238476984ab25d9004685583970aba383c012844124fa15dc94790b128961c848af837706de14cc05689b91cbe05fc6d786310ffe004441d40258a6602b44dc90ab1c1e00941e740279c1e14cc08d80ad21564404012c9b91cbe154401290b1088a3172012c039072e1574a25872122be0094180909c804b36bc29986311b86029c008cdaf05c6042c090812502323d447bd8f15034e056c0a1400982320b6a002c003001200440ff80ed0c2200146eb8f3f0016071c26b8025000e30345118c75065613cc2d087aa804b3efc7128feb05ae058477e4011800600140e38dd701ea00440038c0d164231d426b84c1061216946b393a88023071c26b84c11fd500166eb80091e7e00440138dd7004a002400180f51e7e200c16b800b09ae001417b8d32804f00246eb807105de18c40128007000603d4013800b058e012c014823100020b5c01d8bb71e0a058426b9050807718c40048dd700e2009401382c70075012e9dd85728053375c03882ef0c6200240128027058e00a401dc5af226613ec2eb8c508053375c0038003176e002479f84d7098239f2013c5f90c0215d40a6402580123cfc012803b084d00960018dd700e203b401280091e7e0044177821b0c62001c00d84d70006002c1638d3d0982009c16d86cd147a0bec1088e7102b63d6a013c631058e34f416b8c8d18d9002688a8029004e01c41778008804f009c2d88029058e0b7c93c800301ea012c80381768097071c3fa403ba2b20322014c0270006509c07682c705be49e488a8d09001603d401d81c70fea2f1c17d91a509ae1304014403b858e0b7c93c9115000603d426b84c1041a00ec10c811f0fb617340ca87f48077009ca138631058e0b7c88a84c109ae08347f885b113a621cc7568003080e060c69280908053390c13040258006002c01280f4804f009c00180f5222a002c01d938901da) (ReplayFast.packedGroup 6 0x2fb206ccc3128c248948798707195a13fc88e84cb2606480a06ac0ad00a613f4055c5b11bae19b4881860514a602ac9d19357119e0aec88c40ad815a30dc056803d198628ec66485a10c2231aa029c0ad000a0354565831500a5035e30885a7032244e446c915b0d0a17cc11340d5801600f406b80d5147230c44dd8c9b00de12f4095816725f2518206ac0d9017e269c06b80d515da002c4ef89bc81b3035c005806f01b2284c50780df0075036600580d700de001406c89f508b62e4c06fc361097a1ca206cc00b01ae01bc05f9191067e13fc384870b23fa1ae406c8a2d06c212f40b2813b028228d4184862b10ca11ca06cc00b09860c2400580d700de02fc19f870b0d72059c09580d500b62ccc07481c71c49035e005803d13aa2b145448ab10fc6004c1b084bd02564a04a3040d5801600f405f858b147230c44dd8c9b097a04ac0379313067d00f606a803d000a008406d403d804203540ff80ad1476328401e807300d632ca06ac0ad00422d2451d8acb186e49dc3848ca10c2621c466440cb8b5a27e422b80d6815b032c06a85af11ea001422b80ad0236035e93e83730606196c9da40ad91ea03bc3d0870f019602b40df8af724da2c22056cac517da02b45a140d5a5ea035405f837481ab032c06a8bd30b562bda06ac0d511e9017e02f8db081ab03bc3d0870f019649b412f40cb91ea032c05f858c819703bc3cf87630d761e5c8fe86c705c6095c05f8309142600ec25b897f18ae332c0958755030a06240b1889f1a35031e9068568817f38c471a40bd80de07c203fc0dd064a01fa05ac049249e30c2056ca1f1861029e22b837302664232024c5a1014e02b405a8049249e284a024c0dd0c2e18e43cb876b221e16848e880f3276e0c8c02440b581ba185c05690e9016a0d8c9278c12816b493c01d40ad91ea185c06e86390f2e1dac88781e9058e16848fe80ad05be04a45e9818117b102b630b80dd0c721e5c3b5910f0a5e474405680f315ee4edc7468a78815b280c053c61701ba18e43cb876b221e07a4874835b00aa183c0be8179014a1394835945906562ef2052c4571a864f5a04ec2ab014a029c04e8e9f142d027674f8a45013a03ba053cbfd140e2f0c07792630f9902962d080a51d3e2812052c5a10556029474f8a14814b49a43858e9f249603bc51f409f97963dac2d48b268127056c009409186c606ea044c42f02d9006e25c801a80d704ac200405380e6002c00289ef00de0cc4728400b800a002a00dc50300a5002e00d803b00362d94311800b176a0b04035942701da302c2978c050c26140c049406b976a2c048ce8c0a8087294c5e4863b1ad9006e035833f00361c24021802123e206ca035c3230ca201ac311804300161d6c25188e7279901ae0218021061203b4308801b0f560c8c5ac401b808601ac010801b01d901ae0358043004211da035c00b284e193c07685a10149002e0058b7f1812022407686110c4602440358323179d024600585a118e101ae005813f18c9016e30888c8801701ac02d870900162884a308c0a80d7016c3dc85bb2295016e00587c3008600840768611000a01ac3b285a1014e2e02005c005015a2dec281804300b602440568b7b001616ec07a802101da15fc296809f0c9e187c2a588f307b205ec9e38b76815b002c02180f5004203b42bf80be8017010c2ae809101ea0084076857f0a5a016c0ef8b8118ce082c0ee93c718923154083800a813f03d404f8b810b7614c4048806b008600840768b7b0afe09241ec8ccf16ed027e04f80a7981602968c8850318cd027e02d855d0122077c07a820b03ba01ac02185bb00424f1c07686d123e21dd42b340978b4e1ed2049c4650ef90246021802101ea01ac0768091030e001456e857f017e2c7a048c08901da2c0403580f5051a084a044c021008501ae272804300d602240028add011f0cc4336840f0c0a03240558b7881130b8c272805b008619b40f0866080fb14b4160861f041615fca008b190de61bdc86e8779090a15a2035c06b01ea010c01080ed1d1600145b2406b81ea010c035802101d901ae7a586950ed21bc4a008bb480cf190c325862b1aa5016e02d80430cae197ca4c406583da020202dc65f0cae010c9e080f500ca03b4308828d0b3e0c243d680670ede016c03582af16262c7ca4782351bc901ae5808bff181607b46f2406780ca03b4308828d0b3e44e43298b0118161bac5da40658cbe195c9b0804280b72c54157803a80ab001447a4043800a237a020c0070fd900e6285815b00ce0362014c0290c264e24a1381fb05c6074455c8b3b272a141c64c40298aee0d6c01c8309005100e6a13936524fa00e42d284c7167614145a44039a84e2d5456b909b272900a601c83290052194c98c8ad680734e240fd942705c60744455849b168100a619487a70ca6494c3878df524ee2a02010c66d1bae03c402a85ad0042038451480288043008433685ad0a2d00866eb802100aa198c770866d0c6a16b429f80390ab615dc34182b319de01041cb867b00b6009c044804305da339c0324043808641242b190e0808316b401c85530a6a008402a87670cda15dc83c85fb0c8a01ac202855b0cc63b841599261166a354c1f784fb08fa04c424b8fcb011e3f0a01cc02100aa198c77087670cda16b4a3980f1012200e46e4807d0081))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc12b93d0809330f42f48a33222501060fb86de807b0eec1e6800a803f00f46eb80211852007c608808f066214449b190de803f007c327803d17760cdc19284fb160e4f046eb8a53009230b41eb91d3009d007e01e80a9003e0c240208c290c2200f4311804d009e22bc616926b0b4216e43da404d950e0c240208c290a5a15fc0268b070b520142026ca8704160104614857f0aba0b8c00f85af007a19b400181df12fa361401d9133033a284200fc041185230442d383090c2200f46eb8a8716d61eb433c87790e7e30b4026875b0156128c00f803a809b013c026890281570d8c01d40a99bae2daa028c911150d0106010803c803f007c001403d985e25f431a804111ea03bc00387970ed647440288c2900764fe430b8db318222a1c01e8b0701e630b201ec1ed0079014647a863527f208f45838007061202a4028907a815308f458383251775023e06e8c2f1bae000c06e8c2f0a7e00ec1b1808f009a2a1a047cb6b0cda0c742518504807b1dac01e91d10ed618442c58589001630bc01d8309185a168469c8de50eca0d6c608845724d616bc2dc859507ae215419b40518b4a30b2020ca110076185c8848002807b443c61640258c9e0622001c0250042023c0018041001600f42268c12807b0094336804100a200f42d7833109f644cc06980c8811f000c6188a8912fe0104005806f0b16000c01d8361097a0f04393876b0e3630d2020c0252796000c4bf8003184e00946eb800316da1bec5de4003800601440208ba51936023c65692d9258e12943a489ba811f00949e580030082326c3098ac5011e2d0c18493a90b4a3302047c00b000601440208ac5004a00f464d808f19e213ec51889bb190601bc226835d1cde338470d404180420092001c003008201445af4003804a375c020800314d22b8c0f680811751000e0128dd7000501466eb80248007000c005804100a20c2405485a1175102a60128611104a51ea028c0250006002c0208b93064618445c484210b4e1d9433685b12796048c5ce400380820e5c001895b00820e5c0018025066229a4191803d00de130c93687090ef62e2427d85b701a6014472886411ccd014627d80510391012e8e388370ba10106025802514f20c8c01e80410cda02a40e48aa50b4e526427286110b622ac46348ac8815300941718a5307ae19640258041007a2b2402485a123a62b1a028c9130191012e02085b105c6012c2ae81df0afe082c198904680970c240258cc50b42184404a8bee8097010401282e3007a1d6c25183090096012464f84fb190a421465893cb0016162c14a404b8a5e00943ad84a300820b8c29f803d009213ec02593cb001628c42c58051134e02f463b405198860cc4861404b804a1d6c25180a9008218442d085b1009607a45c6908517c5012e2d080410b620094336804b1a721da43b8911d0ec64af49848528809700f427d80410b620094336861101520d8c028804b18fd02a63118c932799014601e84fb06c6236c63f4049a932010c07380aa80830c2401282e3007a01049e5800b0092016c2c5894709862ccc14a8b2709f616bc069883d2781012652a861103850106311861100820ca42d4805b157648f2020c947167a0f8425893cc804b009447a804100920094028830900fd014602080490b4a00945de832900a101260548041004a03bc3cb91d10ed6001c30b803d047a02b407980491336523c4d340ad804a2fb405a89ba81532bdc0568b088083010401280ef0f421c3c61a8bf1168e287c5644041816e02a405f8bed0b6200f401280ef0f2e47f43b58007000a115c5ec8d4500820d6c2f890fd0a9204a457940bf816e02a45f68025000e02dc16380ef0f2e2f4c0ec8bd8816f30d4056c025000e02da054c23d004901ae0028154804b2fcc0358c87004a330c2d38611186e4d4c04a4025807a13e4012409f894a214a012c06b26a616b45a48f6711f600f45f98325013e05ac29985772712300c054807106de32846648613048a46743d78bab0e8618c44c686c1004a20ec1c7923e813f2fcc5a4832500d64d4c6508613234e3322035c03d17e601ac66184f91a8233245a48ca1061205ac2d282450b762c743098bf480fb168404a406b97e630dc3088309012a1684664405386c2002a01ec03d00a602b406a80e100fa027c308806b01be01ac06a80e1015a014c03e803d013e03a4184805b166642149e58b3c813f03645d2407d81c201ac0568053007a02fc03e8ac5168630c4a4a8ba519360abc0228613227216e4935809e80fb035403580e500fa30cc5078147161101f607280e101aa01ac03e8ae3174e116c0a3407d81ca0354035807d09ee13b434a8c9c80fb0394308806b015a014c02d8b4527962cf403e8af681cb184406a806b01bf2a2452a85a918d5035650989d500d6279c157803d147216a430880bf039901ae0568053017e035406f80e101ca19b49e58de10e0a1d6c15585b9094601ac50989f508f64ada035c0ed01e200ec4bf806b184d03c61a192b70e0e06d45ce40ed8612370464989b10b4204ac6c587d5256a0692072c0ad00a6039450980e992fe4f2c613806b0075039607080d5015a014c05f8de124d60aac2dc80e526be2e9a072c61f017e4ad2070cdd70159037e0568053007a02fc5628a391bae2e9431180d9197e082c61890eb0582) (ReplayFast.packedGroup 6 0x2fc01d800306c601cc25c86c307b20062098c073097204c209bd131003104d625c80728267082c0774131a792483a095c4b1031d049e533857f173d04960928009020629aa092ca6d01fe2eb2091c3970725002e1c3800a82430e24005411f8732002a08dc3a3001504661cf800a822b0e94005410f8762002a036c06d001504361de800a82170eac005406f80de002a081c585001503fe2c5800a81fb0ebc00540fb873a002a07bc3b7001503d625e800a811b343404640f3864633ca031c45500c502f625280bc81cb00840384059a43e016206fc3790f55003e02e800e815f02bc1bd40bd89de070205cc4a518b502de0958072816b184c5a58c3919120ca425340478206451c68989e3008e17fa054c35f0015027617391c51a26107201ec3d10079018e2e285d88093140c0314019800602dc30980b909d2006404a809c803302dc274801901ca03b402480a7803601ca024c049016d006600c80b709f2012605e819d00e5006606f80dd015202e400c9395016a001405380ca800f001c0244029800e00a2078c007144d01ce003807280b3001c02c40ef800e05aa076c00718b103a6003880c81cf001c2b040e5800e4f42071c0071155038600389ec81bf001c84d40dd800e4d9206cc00726a1035600388e081a7001c5e240cd800e31f2062c007165d02fe0038c18817b001c52240b9800e310205bc007195502d60038bb28167001c5ba40b1800e2e6a056c007167502ae0038b108153001c5aa409d800e2ff2048c00717ad02260038afe810f001c5f0407f800e2baa03dc0071431017e0038a0880af001c5404055800e2ab2020c007168100be0038a5a8057001c5484027800e2ae2011c4f10972024200cc00715ad00262be800a800f001c2d688f5000e08f4004865d09ca0064011885b047a12ec44c802f0b05008e47a80ef04be185c24e4019847a015427d80ca8013001c11e80550012032c0048007047a008c18484af047a23d407787a10e1e216c12f84230082493c4a0400991ea0b1c003811b03f6006411e8057001203dc17289b913c61ccc0d180cf0d0e00ac16b830e8013017c7fe805711ea0b1c003811b03f6006411e805501ba045c22e86a1026a002494985dd004e318a02fcffd00ae001c11e811b0032015405c811700be339409a822502e6072a02bc007023601541b9845913c6423402a4041808249dc57e404181ba287c471403d8766002a012cdb70005001e47a800301de1e7c3b18db7000e0b4a011c007004629ec00380251515008e184823d004629dc52484b7007a486c2d28a7e807b008c11e8a49065229c2011c23d00460c8c1928a4a805f356c0014025a49e004a011c023096e36243d0870f24da12dc184921b047a205a011c309000e2acc11e8a5100fe2ada004c20500110066101811a800f23d400380ef0f2e1dac01181e9004a02a48878019182e24544d04025800e03bc3cb876b004607a4887803b004a0c8c5ef40258076001c077879700321dec790899880470064077879f0ec6000c0128023143636da012c0ef0f3e1d8c45e8db6804702ac00c8007058e0b7c0948023055603bc3d0870f0f2e47f43b58181068200ea011c5b1058e0b7c011828705023dbc4e18e10804747ac1738286803323d405585b70c6a015416380b500460db4012802f08ae015c14181c7010e006420e841b1a6e02b200cc019005a0d6401e840709a100be1b69328804b006401682c705be1f9c5e3402391ea0b1c055800701de1e5c3b58023221e07a416f91d10b4214bc38d835b0b8e04a4184800310b623f426f8556804702ac02a88f5000e03bc3cb8795223a02d4044809d0162026c16386c7061200bc01180b31bde0b7c259812900f6216c012847a805f18d4055805511ea001c077879723fa1e5488e80b50112010404e80b1005e0b9c16387a10e1e115c00184b3016e143c32e87b7055634dc1a182df019a00ea05bc81118f244d4268409d8156015431a88f5000e03bc3ca911d016a022402085b70a7e1d4c0598309016e1974259885b017a0b5c2db81c708ae107474380e325d209748e5809c817b015405585b711ea02d400380ef0f2a447404480410ea602cc0e382c704ae275c22b841d102204f205bc5b708ae1092059c0ab03fa07a407787a10e1e1e5c8fe876b000e0d6c01185490a9a37bc2f8864d08e62f7c9368c2281132b4c1638ebf016e1a6c8b68089072202cc4e184fb033e05f41cb83ef08ae02fc05e842f085a19aa05fcee31d02415ca3482291e2502f676d946902d9022634d80b309f605f41cb83ef0d66173422b8eb1203e406ca348088816f02cc27d81f705ae1ccc6318d0d23c2499a05ac0ab01de1e5c3b580070b6e274c0f4910f0fd2221c92788a280af16dc3ce827527ae196c20e865900ae4ba41ab834c815b19743db4023804604e40de40ab839e02ac30780ad23f606ca056c1bf039e02ac30783090eca168457e924f129902ae2c18635016a02ac0778797058e001c30b876b015a0b7c0948ddb000502d60628587052d02b60f4910f097502ae37285128153169c1a9408f86ba002a024c04918790136016814a809301340248b4e809b0134184846717ee316404a404d93820134001404980922fda028c46509de0fd2026c309194e067400d8a3e809330f4194825715a249dc3848d190092)) (q (ReplayFast.packedGroup 6 0x1c6314800680d719b4003405f8c82001a02cc2d7000100860038021172a16845cc4057805228ba024c02913a1010601489f2806f00a448c40118002014400882d700ae00dc02c8012806f001c02b86d70082000416b812900a20c2429487610d72058c0b390d31b72214c8078fc70c8200dc0e38d1f02fa06540c98f7f0cc23b5c0d381110b3e03ac293826901461a5c3499209062e0524024816e80af01040948051061201a402b83710a51015e00082d700be004a020c00105ae0144020805900020b5c0354011800e014402b800500e2128c0208db91e2e01cc8078011010235ac03f90bc810323e486b81011a0501fe238803b005e01844ab89a90646150c06f4073800e0b944f1936f27961372038c057000a014418490d310a6471403882e51f8d01c600390bd21a6435c265805f201e3bfc461405780a200bc02b807121a63c5c8438e6521ae08e4009815b1eaa406409d90d480e30144039804080af014403f8f171cca0584020802f00ae1a0c038407f80a200bc03f91e71f8e0414046407f80a201fc86980070996399486b810b218901fe028807f00be3c5c7aa80931cc901fe003802f0d0600041688d530dae014403888a91a1a04146f18021079e071c33685d92266000c2dc883f0c2a1e0a038c071002501ee9e5800680bf017c80790410456435a02fc02f0662403c02c8d9100bd01ce73290870472435a038d0411cca08c486b406ba01e47ac02fd087046a435a02cce6500af403c11b90d680ab001c9e588ba80a300bc1984041802600bc19880119f8e00447aa802f01861a7473281611e2d00460ae815f1e2e39949328fc6801f0044090800e806b01ac0004029807600a40179225000e141c184803b065629944ab84b1199617043ae82ab055e447457092ff0b6219b49aa402f9bae001a015c00700422aca014c0071bae071c01493cb000a0cc470c802b14ca01bc4ab4029800e375c01d832b00522e42015c03b065600a609d9190804f187c310804e804b001c111928b0c0e472200ec0f701f639d2006c00d021a03f408d8e6c801b0034739811f1cf5005687b81191d010036087811521cd00060038dd70662001c00e800d0446000401393cb002a00340128013009e12c40db40278662425c19880051ca2042c84e4025803a15741118331006900761988d0d1f65005684e8207045608bc00e900b056641fa006d2a7000d00164f78007250a0014198806b1e7e33c493c8083010a2ba476383e30c56005c00a80d1019e08740ba82df0c162b641278e9f1cf200344e3401b8042001a00cd1c7003d001e0178019004a119c00380d3003631ac02f401b8032001c04383090006006c05380908037140c0128130800f009c0398003003200942338007061200bc04a803b0972006c6db80bf270a1d7a013c019004a119c01780d901d21d94384802724da01ea013c019004a119c00180e9005e03643b28709004e49b401d40278f4e1d3c44a402581b613e401280cb000900962d88040803300ac071802f0612006405686130eca1c2402c4019861200ac017801904a6009a00cc02500560064184802f2752184c2338029016200144fc81e90102021a014c0450052039a015c02501c600bc055803b0c2600ac00383090f4e1dfc028857701de0064045824501a5014630980e30f4e494c1b9800500ae02ca015c02b007602ac01280e30b5e00bc0f680d3003214bc0288245013601c406c80cd00aa1ff4029865d097d01c601280e30032014404d80ab01a6091401581ed0b5e00bc27d830900ab00647cf80c107ae4f12028c52f015600ac0f6803b004a16bc01780d3048a09b437386e30eda1dfc69c859b0f8e0d6c02983d70b72115c0dc8704804b00940708055005e01c4056803b01e20abc0288c910176198c62f4071804a01540178071017e02ac03d80a100f6036407086130f5e1b2405b818880e3036407086130eca1c240288059a4da0222028c0d925f90096017805101c6009403f85ad00b201c4131882b022e339400181690bcd01fe02a800700fe119c003802f004a188c071805506121d9432986f30e121c0c02b927722720314044836326ce08bc06b405781a602ac6bf8018804b009402a861308ce03540568087007602c42d682c7105600640f48080804b038c02a8057000e01fc184802480ff02b401d830900b5015e07180550b5a0164038830904c620ac00c802503d202b404380810075009601787650ebe01cc25c8024804707b40114055805e00ac01380550c2613d404a8056805f00bc06e802f0b3e03b4020c1f903fe13e412a8a62805f00bc00385a1003100be02080cb000a036c32780190b4a0224055802f00fe188c1608029026643aa020c041038a0392020c0190b4a0294065800501b602b4842804081970dcc9d780ca814b039427d8ca5014904761b183d9023a1cc42ca413581fe313a060c0c10031033606c87b280a304ec09c800309f61394028813d026a033402a80c50c264ea209ac00309f604e409d813500a204f409b86130bca009c05686692566287a028c03b00a202fa09ac13b0272000c27d8091010e0146309813500a104f6272813909f2119c3d5413789ca48f42f681368277140c00141398006140c07184fb000604e4048808709f204c60038363026104e6071813909f2001a09cc4fb0646) (q (ReplayFast.packedGroup 6 0x1bc0478e6080cf006c1bd8051000a004c30f800b01ea199c3df80a106121d8c6ba4063805e018c55a8a6d14fa2aa400d86130032188c19184f5012e2b32031c051000a018c4d5801b00de328c1bd87c91cc1018e0178051000a184c00d837b00c6398403789bf12be267c00c86230b4e13d4032c06106461ed2031c08f188d0096038802480bf01ac031405d80d644ca01ec4a3095a01cc042402d8016082c95e8b0d0f7617cc85240178fb6088400b802d070600f2026cb9502563252025ca6502562aba01ac50b00b21f6a00ec57f0a5a165a00cc00b005200642d785b1003a2b3405a8ca2803b006401480230016184400e807b0016013c18485b10b3e188c00583cb263900762d8801c803316e400580230052006200ec331000a0c2401a801d0076016c59b40358c222a340e18a56803b014c07f801d1cd6430c11489e12025006600c8ca3137e188c18484b902764f3200cc30900d60cc400c807b0bb2013c224809f03aa26aa00cc30900d600d400280c90cc2019c2ed85d909460aac22489fd00be2a3400c804c805301ac01185b9010e128c198830900ba012c0148611061201ac2cf85b100ca24043d540658c2200349d4806500c204ac7e68af5011203fa032c6110129012e02e85b9004600ec1848331001a01ac31180650b3e16bc2d8804b003e022400c806c80971844283804b113248f2036c37b1f81019604384a300d61764224852100050176043833109460034035802300ba26045df8a8b0df6007c044800500de386202ec5b9061201ac02e8065069e16c401440658612357202ec06b0b3e00a62ed85d90556112402f4023801616e40358023175a2dbc04384a316c209441848323012a46040f740238c220c240118a5f14ba01f453740238b72002c01480870612128c03580230bb61764155844900ba017e2fe852880bb01ac04380230bb2112418484a3001a0cc43088b5716e6168442987df003e27c40448e7f003202bc026c0ff2185008e184859f0b5e16c4289804d12a600ec5b3802315b5013630887aa805329b45b88b63005216c45d8806515cd00a65b8806b0bb61764155844924d21c1c386911d0ec600a42518f1d172d00a6035808100e618541768668801f00a44ff400b805e002c2dd8a6f0b72003c048807b0b76002c00d8baf0bde2e8c4b08b8f0afe12c41078b98801f006c00585bb0aba0494198800514de00544b0400b8b761574171800b001e0cc40028a8f0416040c00ed0471e463c7c4c8401580de39aa007c00b0b76006c61d8a8f0c2214b41058bc305820052005c01d0b76170c0058013001e01ec0958ac0801f170c2dd801d001601ac19482e306620014064800f0b52002455b805300f22f0455584f70b5e44cc4ec400f8b8616ec00e800b00362b3a005c61f272a49dc34a820b055e1c2c36d86f50eee45c417482c3058a01740d5805f222208fc06381eb090e0134037806d0016003a026c07b0099017e93b8707223a1a5403581030112471c026c01b196d00762dd801d0976007419182e30aba013400d85b100f6077c198800500c2032402f8a7b139629dc29680090126000c0838a7480bf082c0378e38809b16ec00e832300c204ac5f4401d803a0b8c2dd855d0b7201ac02685b128fe176c2ec82ab067a1c1c88e805f041615fc028904680bf112402f84a3061207ba02fc08500e6471c560404d8b722964171855d041615fc02685af165a01e459c404d80d651fc2ed85d9208e0424683401d803616ec5a6806b00360b8c2dd855d0b7216c4a3f85db05560cf4384870b23fa1b6c37a8acf041603cc00e82e903d20164198823b1e06056c030401d80d616c42ec80070bb60aac171855d28fe082c0799171227e17d415f866105be139409482e306622f6c0308e39152e11d200cc07b00a600ea00ac61f05d61bcc34285f70f82118400c808d09fe2c62000c799000100360178001010e003492881b11b4634340e3805f003a313422b8099014a02b42d8809b002a06542e9804d28750266000800d010e071c92881b1003a368c68684490036017c22b80a5002a16e42e58661000602642c1834f1132047425d401580e2005204ccd0d22ee0c242518aef0b72322c29385e50f0500766d1809901263382006c001010e017c68680a322ee232c017801d1a1a028c8bb8da30036003405881ad22d20ccc05340398a1600e40ad823903a5029e4f580a68163021c00681c71a1a028c8bb801b016248c48a440b18002017c2f18657014f022c0388c4d107e0f3a006c001010e00746d1801b00be3b1c04c86610b5e0dec00640a38002021c0e38da300be00bc00e80a3014a18dc05380ad84fa503a053c001010e071c0388da3005e007402f80a3014a18dc75f9149003620fc05385b10bc6000c35489fb0a06339c86a90d1218220c473440ab8026140c67340a780e20f9c6269286814b0fa452940a39a8a51cc0e440a18142028c07e810f1cd5028e73280f721ad028685e8e61021a430a012c441002b00942b9400d801a005200ecddf24910056050801d0029028673790ed0216438a023c03b00a6023c60a4007808e001a033c067000d026ea4c800681274f1c0034091a4d6001a046d1cf000d022e6f08006811319ec00340878eb6001a042d197000d020e26580068103190c003407f8c5a001a039c62b000d) (ReplayFast.packedGroup 5 0xe60178009055608e41168035025200e4021c8bb1f4100ce002800b001201ec1848027006600ec01b801e8067002c95e802d0f8208e44284027800a01ec017804b0972008200bc00500f600bc0058f231e3e2c94019804300410026002801b0012128c043802f004e014403d808b0086005c78f8d3280a700bc4d5802d12ad010e01780130972012a013c02f0662001400484a3010e00bc79180271c0e38e403d8043096212e402789e904162e42021c0090946021c0178f231c321aa40558002804f0014028802f00aa386200cc621001d002600d802f0032002400680511c31002600280090106009c007403d800a006c1848083007a00ec021801e8093006c01789b312b2011e2bf802c807b0014041803d0055010e01b8041805e006201ec01b061200bc00c803d006e26ca01ec309003600bc00c8afb006e25644db86230b42019201bc005017a02e41ad8449079d00ae002801b0612020c01b89a9134a188428389ad264614bc017801912ae199462d854b008a1ee422483d712861d4456f8003242a2662012c0830043006c01780130096006400ecaf114ce0056311800f8f06000a004ce67010a01fc1984005801e00bc00d8015000a004c4c0898300c200744a9400580a2001400a80c900360084049837b008e39840378a8b151a00248614021807603d400a801b0082273454681530eaa187c0059234802b00bc021801b007600540108053008e26042d7805d0081008600a802f0086006c02880050042024c1bd8e61218601bc07f898080430054184801b008226044c285570269005601e801b007600bc0a98a5f0a0a000a007c051000a00bc007800d002a03e400d837b0142335c0128b35004237e47e0402180a2001401789911e9e34ca00ac00f001a00bc2d7804300ba00f41848051000a00844e58014804301042ab803d0612014400280159f9a386408681ee801f0144002802f0042003c064801b0b5e0174015804114da29f400c80148057006c017801900550106028800500de071c70c402b805e257c03080158c4633d2007c00f00a200142d780150c3e002c064866700ba1f044e587a8802b040c00d8051000a00bc016802b002a2572015c5af00a614b4081802d0016187c0288005005e0324333805d0f721eec2b5876b0eee01dc8ef8548801f0144002802f0192006c2d7805d0082015c024800f003b002c00e4021805e018c033801b004200ac5328df9154614b40048625001635a491c86668043040c017861f0016199c01687b9172a2e14010876b01524b22033c06300360dec0288067020601ac02990c280d7040c016837b00a20014017895d1716)))) (q (q (ReplayFast.packedGroup 4 0x3ada012c01b137d006603d80048013001400d802f001226a403d804c8013001400d802f003200a404384a300f6002400a8b90801300bc01d8087004a0024251802b0075006600c8013135615fc0294019800a0064018807b009d00c6017803b0016187c67a8b5b008e29da00cc03b005e002634f812b16b5000e0348001800a000c0178087094601ec0138009000200645c84009800a00d401780330c220c2403d908500022e8c2d0809516b900060028031006a000c013802500f6003400492bd0f821c3c1a08239046600e47e680011f1d00d6002807b0076421400f4025800a021c25180248063000c04384a3006100ce0078002806300f4009400f805e009c002801b00f64f0c04384a3001d000e0028003002f01ec0279085002d009e00d8040802f00ec34f8bdc8007001400580030026009c029807b002e0122013c0050036000c009800b0afe01ec4d489b3002f0c2401b4003800a006c017803300f6009c001857f024e42145ca4003800a005c03d802f0006014445d8fcc800700140048027001601ec01c80430452000c9b480591f1d000e002800900f6009c0058da3229e00c400185031e4e056c7b24031838e0024018812900b2065401a85cd0ff5010e002807b0062417481480431e86056c7d08f0900ea071a021c02f0085) (ReplayFast.packedGroup 3 0x427c4a282410b620a0c14240238002001404383c700e2001c2d793d7013a017c32c93b8803700040038011004e0064007800906121884283846325fe02f49f387b90f761efc1b291fd0e8e1d8c4748113091246ac0974017802e001200cc0050012128c25c84a5010e01ec02780490025003e017801b000a003c004802315e201ec5cf400f8036188c00c8025005204ac007804f001633d45f240298036002400f800f15e2002c61c40258036260400d80190612009404384a3118e26ca012c01b000200643118009004a002c00992bd008a001c00882e71366082c3dd8949031612942839225017a1d1c244803f00a2)) (q (ReplayFast.packedGroup 2 0xb9c00e800d010e016c00883c7002a0d8c227844b0e524c3c7e78ea1025a38240914015800a0004173807b00124214027802f189a008c00c8027002a2e1a009c001000a01ec017800f0012004c00f8027002e02f4173836312f231340114013800a000403d802f001e004c01382e7003625644db8623008a) (q (ReplayFast.packedGroup 1 0x2b92001c0050002187c005807b003200bc007801f004233d42bf802d16b900060008003000a01ec00c802f001e00241848013210a009c027801f000e) (ReplayFast.packedGroup 0 0x3090032000400580030a0e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31186 : (runProg 6 (evenMask 217) (s31186,get4 s31186 0) p31186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h31 h48 h63 h64 h76 h84 h90 h93 h94 h96 h99 h106 h109 h112 h116 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31186 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4091 u109 109),(R Z7512 u28 28),(R u1 Z3 1)⟩,⟨Z909,(R Z4970 u93 93),Z909,Z909⟩,⟨Z1946,(R (R Z5588 u96 96) u106 106),Z1946,Z1946⟩,⟨(R u121 Z2958 121),Z6751,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4399 u93 93),(R (R Z7690 u28 28) u99 99),(R Z190 u84 84)⟩,⟨(R Z1124 u94 94),(R (R Z5113 u84 84) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2196,Z5720,Z2196,Z2196⟩,⟨Z3333,(R Z6876 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z366 71),Z4688,(R Z7831 u99 99),(R u71 Z366 71)⟩,⟨Z1378,(R Z5235 u96 96),Z1378,Z1378⟩,⟨(R u48 Z2402 48),Z6056,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3595,(R Z7097 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z669,(R (R Z4832 u76 76) u96 96),Z669,Z669⟩,⟨(R Z1762 u106 106),(R Z5450 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2674,Z6428,Z2674,Z2674⟩,⟨Z3801,(R Z7393 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4139 u84 84) u96 96),(R Z7568 u28 28),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R Z4998 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1974,(R (R Z5612 u96 96) u106 106),Z1974,Z1974⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6789 u16 16),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z267,(R (R Z4455 u96 96) u117 117),(R Z7743 u28 28),Z267⟩,⟨(R u71 Z1169 71),(R Z5136 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2241 u99 99),(R (R Z5766 u106 106) u109 109),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3388,(R Z6938 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4751 u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u61 61),Z5256,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6168,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3647,(R (R Z7156 u99 99) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4855 u76 76) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1823,Z5476,Z1823,Z1823⟩,⟨(R u62 Z2777 62),Z6517,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3864,(R (R Z7421 u16 16) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4182 u84 84),(R Z7600 u31 31),(R u1 Z43 1)⟩,⟨Z1023,(R Z5047 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2013 71),(R (R Z5648 u96 96) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3116,(R Z6816 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z306 7),(R Z4524 u109 109),(R Z7773 u31 31),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R (R Z5161 u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2259 48),(R (R Z5824 u109 109) u117 117),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3443,Z6978,Z3443,Z3443⟩⟩,⟨⟨Z503,(R Z4773 u76 76),Z503,Z503⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),Z5283,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2576,(R Z6260 u31 31),Z2576,Z2576⟩,⟨Z3712,Z7223,Z3712,Z3712⟩⟩,⟨⟨Z754,(R Z4892 u76 76),Z754,Z754⟩,⟨Z1844,(R (R Z5516 u93 93) u96 96),Z1844,Z1844⟩,⟨(R u63 Z2842 63),(R Z6600 u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3886,(R (R Z7453 u16 16) u31 31),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4315 u93 93),Z7639,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5090 u84 84),Z1082,Z1082⟩,⟨Z2083,Z5678,Z2083,Z2083⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6848 u31 31),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4584 u106 106),(R (R Z7796 u31 31) u116 116),(R u71 Z330 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5212 u106 106),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2320 u61 61),Z5976,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3519,Z7023,Z3519,Z3519⟩⟩,⟨⟨Z561,(R (R Z4809 u76 76) u117 117),Z561,Z561⟩,⟨Z1726,(R Z5425 u93 93),Z1726,Z1726⟩,⟨Z2620,(R (R Z6324 u16 16) u99 99),Z2620,Z2620⟩,⟨Z3760,Z7283,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z851 65),Z4925,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,(R (R Z5549 u93 93) u106 106),Z1895,Z1895⟩,⟨(R u120 (R Z2929 u116 116) 120),(R Z6716 u16 16),(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩,⟨(R (R Z4018 u76 76) u109 109),(R Z7474 u16 16),(R (R Z4018 u76 76) u109 109),(R (R Z4018 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4102,Z7521,(R u1 Z13 1)⟩,⟨Z922,(R Z4977 u93 93),Z922,Z922⟩,⟨Z1954,(R Z5593 u96 96),Z1954,Z1954⟩,⟨(R u121 Z2962 121),Z6760,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z194,(R Z4415 u93 93),(R Z7701 u31 31),Z194⟩,⟨Z1129,(R (R (R Z5119 u84 84) u96 96) u109 109),Z1129,Z1129⟩,⟨Z2210,Z5738,Z2210,Z2210⟩,⟨Z3351,(R Z6883 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z370 71),Z4703,(R Z7844 u116 116),(R u71 Z370 71)⟩,⟨Z1389,(R (R Z5239 u96 96) u109 109),Z1389,Z1389⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6076 u99 99),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3615,(R Z7105 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z678 u16 16),(R Z4838 u76 76),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1770,(R Z5456 u109 109),Z1770,Z1770⟩,⟨Z2681,Z6452,Z2681,Z2681⟩,⟨Z3823,(R Z7406 u16 16),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4148 u84 84),(R Z7586 u116 116),(R u65 Z31 65)⟩,⟨Z973,Z5006,Z973,Z973⟩,⟨(R u7 Z1981 7),(R Z5619 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z6795,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z272,(R Z4464 u96 96),(R (R Z7750 u28 28) u99 99),Z272⟩,⟨(R u71 Z1175 71),(R Z5143 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,(R Z5781 u106 106),Z2245,Z2245⟩,⟨Z3415,(R Z6942 u16 16),Z3415,Z3415⟩⟩,⟨⟨Z440,(R (R Z4756 u76 76) u84 84),Z440,Z440⟩,⟨(R u62 Z1515 62),Z5262,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),(R Z6196 u28 28),(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,⟨Z3658,(R Z7189 u16 16),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4862 u76 76) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,(R (R Z5484 u109 109) u117 117),Z1827,Z1827⟩,⟨(R u62 Z2790 62),(R (R Z6544 u28 28) u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3874,(R Z7431 u16 16),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4200 u93 93),(R Z7604 u31 31),(R u65 Z64 65)⟩,⟨Z1041,(R (R Z5059 u84 84) u93 93),Z1041,Z1041⟩,⟨Z2030,(R Z5659 u117 117),Z2030,Z2030⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6830 u31 31),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z4536,(R (R Z7779 u31 31) u99 99),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2266,(R (R Z5833 u109 109) u117 117),Z2266,Z2266⟩,⟨Z3456,Z6988,Z3456,Z3456⟩⟩,⟨⟨Z519,(R Z4778 u76 76),Z519,Z519⟩,⟨(R u1 Z1666 1),(R Z5290 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2584,Z6276,Z2584,Z2584⟩,⟨Z3722,(R (R Z7248 u28 28) u31 31),Z3722,Z3722⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z4906 u84 84),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1862,(R Z5523 u93 93),Z1862,Z1862⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6644 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z3978 u76 76) u84 84),(R (R Z7457 u16 16) u31 31),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4339 u109 109),(R Z7648 u28 28),Z141⟩,⟨Z1093,(R (R Z5094 u84 84) u109 109),Z1093,Z1093⟩,⟨(R u121 Z2123 121),(R Z5685 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6853 u31 31),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z334,Z4603,Z7804,Z334⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5218 u117 117),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u62 Z2354 62),(R Z5992 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3531,(R Z7044 u31 31),Z3531,Z3531⟩⟩,⟨⟨Z599,(R (R (R Z4816 u76 76) u93 93) u106 106),Z599,Z599⟩,⟨Z1735,(R (R Z5433 u96 96) u106 106),Z1735,Z1735⟩,⟨Z2637,(R Z6340 u16 16),Z2637,Z2637⟩,⟨Z3775,(R (R Z7298 u16 16) u31 31),Z3775,Z3775⟩⟩,⟨⟨Z864,Z4931,Z864,Z864⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5555 u93 93) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2937 57),Z6732,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R (R Z4036 u76 76) u117 117),(R Z7483 u16 16),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4121 u84 84),(R Z7535 u31 31),(R u65 Z19 65)⟩,⟨Z941,(R Z4982 u96 96),Z941,Z941⟩,⟨Z1961,(R Z5599 u96 96),Z1961,Z1961⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6779 u16 16),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4431 u96 96) u106 106),Z7727,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5125 u84 84) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2221,(R Z5748 u117 117),Z2221,Z2221⟩,⟨Z3359,Z6920,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z398 1),(R Z4734 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5245 u96 96),Z1393,Z1393⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6092,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3620,(R Z7133 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z683,(R Z4843 u76 76),Z683,Z683⟩,⟨Z1789,(R Z5464 u106 106),Z1789,Z1789⟩,⟨Z2729,Z6476,Z2729,Z2729⟩,⟨Z3837,(R Z7412 u16 16),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4160 u84 84) u109 109),(R Z7591 u28 28),Z35⟩,⟨Z980,(R (R Z5017 u106 106) u117 117),Z980,Z980⟩,⟨(R u7 Z1990 7),(R (R Z5626 u96 96) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z6804 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z292,(R Z4484 u109 109),(R (R Z7757 u28 28) u116 116),Z292⟩,⟨Z1194,(R (R (R Z5149 u84 84) u106 106) u109 109),Z1194,Z1194⟩,⟨(R u48 Z2249 48),(R (R Z5792 u109 109) u117 117),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3425,(R Z6957 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z462,(R (R (R Z4760 u76 76) u84 84) u109 109),Z462,Z462⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5268 u106 106),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u57 Z2518 57),Z6224,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3671,(R (R Z7195 u16 16) u99 99),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4868 u76 76) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,(R Z5499 u117 117),Z1831,Z1831⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6568 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3878,(R (R Z7442 u16 16) u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4210,Z7619,(R u65 Z68 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5063 u84 84) u106 106),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2053 u56 56),(R Z5666 u106 106),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z3193 62),(R (R Z6839 u28 28) u31 31),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4559 u106 106) u109 109),(R Z7784 u31 31),(R u71 Z321 71)⟩,⟨(R u90 Z1316 90),(R Z5181 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5864 u117 117),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3491,(R Z6997 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4799 u76 76) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1692 65),(R Z5303 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,(R Z6296 u16 16),Z2605,Z2605⟩,⟨Z3735,(R (R Z7255 u28 28) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4911 u84 84) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5530 u93 93),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u120 Z2913 120),Z6664,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7463 u16 16),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4372 u93 93) u96 96),(R (R Z7658 u31 31) u116 116),Z162⟩,⟨Z1103,(R (R (R Z5102 u84 84) u93 93) u96 96),Z1103,Z1103⟩,⟨Z2151,(R Z5698 u117 117),Z2151,Z2151⟩,⟨Z3319,Z6859,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R Z4630 u109 109),(R Z7819 u99 99),(R u7 Z340 7)⟩,⟨Z1369,(R Z5224 u93 93),Z1369,Z1369⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6012,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3572,(R (R Z7072 u16 16) u28 28),Z3572,Z3572⟩⟩,⟨⟨Z625,(R (R Z4821 u76 76) u93 93),Z625,Z625⟩,⟨Z1744,(R Z5438 u96 96),Z1744,Z1744⟩,⟨(R Z2661 u116 116),(R Z6368 u31 31),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3782,(R (R Z7305 u16 16) u116 116),Z3782,Z3782⟩⟩,⟨⟨Z887,(R Z4953 u96 96),Z887,Z887⟩,⟨Z1925,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1925,Z1925⟩,⟨(R u57 Z2945 57),(R Z6738 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4056,Z7490,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4130 u84 84),Z7557,(R u65 Z23 65)⟩,⟨Z958,(R Z4989 u96 96),Z958,Z958⟩,⟨Z1969,(R Z5606 u96 96),Z1969,Z1969⟩,⟨(R u57 Z3020 57),(R (R Z6784 u16 16) u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4438 u96 96) u109 109),(R (R Z7737 u28 28) u31 31),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5130 u84 84) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2237 u99 99),(R Z5759 u106 106),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3380,(R Z6933 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4741 u76 76) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,(R Z5250 u109 109),Z1464,Z1464⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z6112 u16 16),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3641,(R Z7141 u31 31),Z3641,Z3641⟩⟩,⟨⟨Z696,(R (R Z4849 u76 76) u106 106),Z696,Z696⟩,⟨Z1819,(R (R Z5469 u106 106) u117 117),Z1819,Z1819⟩,⟨(R Z2743 u61 61),(R Z6500 u31 31),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3860,(R (R Z7416 u16 16) u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4172 u84 84),(R (R Z7595 u28 28) u116 116),(R u1 Z39 1)⟩,⟨Z989,(R Z5030 u109 109),Z989,Z989⟩,⟨(R u7 Z1996 7),(R Z5638 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6809 u31 31),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z296,(R Z4498 u117 117),(R (R Z7768 u28 28) u116 116),Z296⟩,⟨(R u120 Z1212 120),(R (R Z5155 u84 84) u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u48 Z2255 48),(R Z5807 u117 117),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3434,(R Z6972 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4766 u76 76) u84 84),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5273 u106 106) u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z6244,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,(R (R Z7200 u16 16) u116 116),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z746 71),(R Z4874 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1835,(R (R (R Z5511 u93 93) u96 96) u106 106),Z1835,Z1835⟩,⟨Z2825,(R Z6581 u31 31),Z2825,Z2825⟩,⟨Z3882,(R (R Z7448 u16 16) u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z88,(R Z4224 u109 109),Z7627,Z88⟩,⟨Z1077,(R (R Z5069 u84 84) u117 117),Z1077,Z1077⟩,⟨Z2069,(R Z5672 u109 109),Z2069,Z2069⟩,⟨(R u126 Z3198 126),(R Z6843 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4570 u106 106),(R Z7791 u31 31),(R u71 Z326 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5208 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2310,Z5960,Z2310,Z2310⟩,⟨Z3505,(R Z7006 u31 31),Z3505,Z3505⟩⟩,⟨⟨Z545,(R Z4804 u76 76),Z545,Z545⟩,⟨(R u65 Z1704 65),(R Z5419 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2611 u122 122),(R Z6308 u16 16),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3741,(R Z7262 u31 31),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4917 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R (R (R Z5543 u93 93) u106 106) u109 109),Z1879,Z1879⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z6696 u116 116),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩,⟨(R Z4006 u76 76),(R (R Z7469 u16 16) u99 99),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4384 u93 93) u106 106),Z7678,Z166⟩,⟨Z1114,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1114,Z1114⟩,⟨Z2161,(R Z5712 u106 106),Z2161,Z2161⟩,⟨Z3323,(R Z6866 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4636 u109 109) u117 117),(R Z7827 u99 99),(R u71 Z362 71)⟩,⟨Z1374,(R Z5229 u93 93),Z1374,Z1374⟩,⟨(R u62 Z2368 62),Z6028,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3579,(R Z7077 u16 16),Z3579,Z3579⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4827 u76 76) u96 96),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1757,Z5445,Z1757,Z1757⟩,⟨(R Z2665 u99 99),(R Z6409 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3789,(R Z7356 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z897,(R (R Z4966 u93 93) u96 96),Z897,Z897⟩,⟨Z1937,(R (R Z5577 u93 93) u117 117),Z1937,Z1937⟩,⟨(R u121 Z2954 121),Z6743,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4074,Z7500,Z4074,Z4074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4092 u109 109),(R Z7513 u31 31),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),(R (R Z4971 u93 93) u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1951,(R Z5589 u96 96),Z1951,Z1951⟩,⟨(R u121 Z2959 121),Z6753,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4400 u93 93),(R Z7693 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R (R Z5115 u84 84) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2198,(R Z5726 u109 109),Z2198,Z2198⟩,⟨Z3337,Z6878,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z367 71),(R Z4695 u117 117),Z7833,(R u71 Z367 71)⟩,⟨Z1381,(R Z5236 u96 96),Z1381,Z1381⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6057,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3596,(R Z7098 u31 31),Z3596,Z3596⟩⟩,⟨⟨(R Z674 u16 16),(R (R Z4833 u76 76) u96 96),(R Z674 u16 16),(R Z674 u16 16)⟩,⟨(R Z1763 u106 106),Z5452,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2675,Z6440,Z2675,Z2675⟩,⟨Z3803,(R Z7398 u16 16),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4140 u84 84) u96 96),(R Z7578 u28 28),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),Z5000,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1975,(R (R (R Z5613 u96 96) u106 106) u117 117),Z1975,Z1975⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6790 u16 16),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z268,(R (R Z4456 u96 96) u117 117),(R Z7744 u28 28),Z268⟩,⟨(R u71 Z1171 71),(R (R Z5138 u84 84) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,(R Z5774 u106 106),Z2242,Z2242⟩,⟨Z3390,(R (R Z6939 u16 16) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4753 u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1504 62),(R Z5258 u106 106),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),Z6172,(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,⟨Z3649,Z7163,Z3649,Z3649⟩⟩,⟨⟨(R Z704 u94 94),(R Z4857 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1824,(R Z5477 u117 117),Z1824,Z1824⟩,⟨(R u62 Z2780 62),Z6524,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3866,(R Z7423 u16 16),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4184 u84 84),(R Z7601 u31 31),(R u1 Z44 1)⟩,⟨Z1030,Z5049,Z1030,Z1030⟩,⟨(R u71 Z2018 71),(R Z5655 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6817,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z310 7),Z4532,(R (R Z7774 u31 31) u116 116),(R u7 Z310 7)⟩,⟨(R u57 Z1250 57),(R Z5163 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u48 Z2260 48),(R Z5826 u109 109),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3447,Z6979,Z3447,Z3447⟩⟩,⟨⟨Z514,(R (R Z4774 u76 76) u106 106),Z514,Z514⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5286 u109 109),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2579,Z6264,Z2579,Z2579⟩,⟨Z3713,(R Z7225 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z4894 u76 76) u117 117),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1855,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1855,Z1855⟩,⟨(R u63 Z2843 63),Z6616,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨(R Z3895 u76 76),(R (R (R Z7454 u16 16) u31 31) u99 99),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4319 u96 96),(R Z7641 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1083,(R Z5091 u84 84),Z1083,Z1083⟩,⟨(R u57 Z2086 57),(R Z5681 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z3228 63),(R (R Z6849 u31 31) u99 99),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4590 u109 109),(R Z7798 u99 99),(R u71 Z331 71)⟩,⟨Z1341,(R Z5214 u109 109),Z1341,Z1341⟩,⟨(R Z2321 u61 61),Z5980,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3527,(R Z7029 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4813 u76 76) u93 93) u96 96),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1729,(R Z5426 u93 93),Z1729,Z1729⟩,⟨Z2623,(R Z6328 u16 16),Z2623,Z2623⟩,⟨Z3762,(R Z7288 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z853 65),Z4926,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R (R Z5551 u93 93) u109 109),Z1897,Z1897⟩,⟨(R u120 (R Z2930 u116 116) 120),(R Z6721 u28 28),(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩,⟨(R (R Z4020 u76 76) u109 109),(R Z7475 u16 16),(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4108 u117 117),(R (R Z7522 u28 28) u31 31),(R u1 Z16 1)⟩,⟨Z926,(R Z4979 u96 96),Z926,Z926⟩,⟨Z1956,(R (R Z5594 u96 96) u117 117),Z1956,Z1956⟩,⟨(R u121 Z2963 121),Z6761,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4416 u93 93),(R (R Z7703 u31 31) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5121 u84 84) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,(R Z5739 u117 117),Z2212,Z2212⟩,⟨Z3352,(R Z6886 u16 16),Z3352,Z3352⟩⟩,⟨⟨Z387,Z4704,(R Z7846 u116 116),Z387⟩,⟨Z1390,(R Z5241 u96 96),Z1390,Z1390⟩,⟨(R u63 Z2413 63),Z6080,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3616,Z7124,Z3616,Z3616⟩⟩,⟨⟨Z679,(R (R Z4839 u76 76) u106 106),Z679,Z679⟩,⟨Z1773,Z5458,Z1773,Z1773⟩,⟨Z2682,(R Z6460 u31 31),Z2682,Z2682⟩,⟨Z3830,(R Z7407 u16 16),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4150 u84 84) u106 106),(R (R Z7588 u28 28) u31 31),(R u65 Z32 65)⟩,⟨Z974,(R Z5008 u117 117),Z974,Z974⟩,⟨(R u7 Z1984 7),(R Z5620 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3047 121),(R Z6796 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z285,(R Z4474 u106 106),(R (R (R Z7752 u28 28) u99 99) u116 116),Z285⟩,⟨Z1182,(R (R Z5144 u84 84) u117 117),Z1182,Z1182⟩,⟨Z2246,(R (R Z5784 u106 106) u117 117),Z2246,Z2246⟩,⟨Z3420,(R (R Z6944 u16 16) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z453,(R (R Z4757 u76 76) u84 84),Z453,Z453⟩,⟨(R u62 Z1516 62),Z5263,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2507,(R Z6200 u31 31),Z2507,Z2507⟩,⟨Z3661,(R Z7191 u16 16),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4863 u76 76) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1828,(R Z5486 u109 109),Z1828,Z1828⟩,⟨(R u62 Z2792 62),(R Z6552 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3875,(R (R Z7435 u16 16) u31 31),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4203 u96 96),(R Z7613 u99 99),(R u65 Z65 65)⟩,⟨Z1046,(R (R Z5060 u84 84) u96 96),Z1046,Z1046⟩,⟨(R u48 Z2032 48),Z5661,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3123 u116 116) u122 122),Z6835,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4540 u117 117),(R (R (R Z7780 u31 31) u99 99) u116 116),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5170 u84 84) u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2276,(R Z5853 u117 117),Z2276,Z2276⟩,⟨Z3458,(R Z6990 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z531,(R Z4779 u76 76),Z531,Z531⟩,⟨(R u1 Z1672 1),Z5298,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2585,Z6284,Z2585,Z2585⟩,⟨Z3725,(R (R Z7250 u28 28) u99 99),Z3725,Z3725⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z4907 u84 84) u93 93),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z5524 u93 93) u109 109),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u120 Z2907 120),(R Z6652 u99 99),(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨(R Z3984 u76 76),(R (R Z7458 u16 16) u31 31),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨Z158,Z4350,(R (R Z7650 u28 28) u116 116),Z158⟩,⟨Z1098,(R Z5096 u84 84),Z1098,Z1098⟩,⟨(R u121 Z2125 121),Z5693,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z6854 u31 31) u116 116),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4604,Z7808,(R u7 Z335 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5220,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u62 Z2356 62),(R Z5996 u31 31),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3534,(R Z7069 u16 16),Z3534,Z3534⟩⟩,⟨⟨Z609,(R (R Z4817 u76 76) u93 93),Z609,Z609⟩,⟨Z1738,(R Z5434 u96 96),Z1738,Z1738⟩,⟨Z2652,(R (R Z6344 u16 16) u116 116),Z2652,Z2652⟩,⟨Z3776,(R (R Z7300 u16 16) u99 99),Z3776,Z3776⟩⟩,⟨⟨Z876,(R Z4933 u117 117),Z876,Z876⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5557 u93 93),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2939 57),(R Z6733 u16 16),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4042 u76 76),(R (R Z7484 u16 16) u116 116),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4122 u84 84),(R (R Z7537 u31 31) u116 116),(R u65 Z20 65)⟩,⟨Z942,(R (R Z4983 u96 96) u109 109),Z942,Z942⟩,⟨Z1963,(R (R Z5600 u96 96) u109 109),Z1963,Z1963⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6780 u16 16),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4432 u96 96) u106 106),(R Z7728 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5127 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2222,(R (R Z5753 u106 106) u109 109),Z2222,Z2222⟩,⟨Z3372,(R Z6922 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4737 u76 76) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1424 90),Z5247,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6100,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3632,(R Z7134 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z689,(R Z4844 u76 76),Z689,Z689⟩,⟨Z1790,(R (R Z5465 u106 106) u109 109),Z1790,Z1790⟩,⟨Z2735,Z6484,Z2735,Z2735⟩,⟨Z3854,(R (R Z7413 u16 16) u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4166 u84 84),(R Z7592 u28 28),(R u1 Z36 1)⟩,⟨Z982,(R Z5019 u106 106),Z982,Z982⟩,⟨(R u7 Z1992 7),(R (R Z5627 u96 96) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3060 121),Z6805,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z293,Z4494,(R Z7759 u28 28),Z293⟩,⟨Z1199,(R (R Z5151 u84 84) u106 106),Z1199,Z1199⟩,⟨Z2252,(R Z5794 u109 109),Z2252,Z2252⟩,⟨Z3427,Z6959,Z3427,Z3427⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4762 u76 76) u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z5269 u106 106) u109 109),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2535 121),Z6232,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3675,(R Z7197 u16 16),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z740 71),(R Z4870 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1832,(R Z5504 u117 117),Z1832,Z1832⟩,⟨(R u126 Z2815 126),(R Z6572 u31 31),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3879,(R (R (R Z7444 u16 16) u28 28) u31 31),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4212,Z7623,(R u65 Z69 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5064 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 Z2059 120),(R Z5667 u106 106),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6840 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4560 u106 106) u109 109),(R Z7787 u31 31),(R u71 Z322 71)⟩,⟨(R u90 Z1317 90),(R (R Z5183 u84 84) u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5890,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3498,(R (R Z6999 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4800 u76 76) u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1694 65),Z5305,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6300 u16 16),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3737,(R (R Z7258 u31 31) u99 99),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z817 1),(R Z4912 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R Z5534 u93 93) u109 109),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u120 Z2914 120),Z6672,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨(R (R Z3999 u76 76) u96 96),(R Z7464 u16 16),(R (R Z3999 u76 76) u96 96),(R (R Z3999 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨Z163,(R Z4376 u93 93),Z7661,Z163⟩,⟨Z1105,(R (R Z5103 u84 84) u93 93),Z1105,Z1105⟩,⟨Z2157,Z5700,Z2157,Z2157⟩,⟨Z3320,(R Z6861 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z341 7),(R Z4631 u109 109),(R Z7823 u99 99),(R u7 Z341 7)⟩,⟨Z1370,(R (R Z5225 u93 93) u106 106),Z1370,Z1370⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6016,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3574,(R (R Z7073 u16 16) u31 31),Z3574,Z3574⟩⟩,⟨⟨Z626,(R (R (R Z4822 u76 76) u93 93) u117 117),Z626,Z626⟩,⟨Z1750,(R (R Z5439 u96 96) u117 117),Z1750,Z1750⟩,⟨(R (R Z2662 u99 99) u116 116),Z6400,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3783,(R Z7322 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R Z888 u26 26),(R Z4956 u106 106),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1928,(R (R Z5564 u93 93) u109 109),Z1928,Z1928⟩,⟨(R u57 Z2946 57),(R Z6739 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4067 u93 93),(R Z7491 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4134 u84 84) u93 93),(R Z7559 u116 116),(R u65 Z24 65)⟩,⟨Z961,(R Z4992 u106 106),Z961,Z961⟩,⟨Z1971,(R (R Z5608 u96 96) u106 106),Z1971,Z1971⟩,⟨(R u57 Z3021 57),(R Z6785 u16 16),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z247,(R (R Z4439 u96 96) u109 109),(R (R Z7738 u28 28) u31 31),Z247⟩,⟨(R u71 Z1163 71),(R Z5132 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2238,(R (R Z5762 u106 106) u109 109),Z2238,Z2238⟩,⟨Z3382,(R Z6934 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z422 65),(R Z4742 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5252,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6124,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3642,Z7148,Z3642,Z3642⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4851 u76 76) u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1820,(R Z5471 u106 106),Z1820,Z1820⟩,⟨(R Z2744 u61 61),(R Z6508 u99 99),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3861,(R Z7418 u16 16),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4174 u84 84) u117 117),(R Z7596 u28 28),(R u1 Z40 1)⟩,⟨(R Z991 u28 28),(R Z5034 u109 109),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u7 Z1997 7),(R (R Z5639 u96 96) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6811 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z297,Z4506,(R (R Z7769 u31 31) u99 99),Z297⟩,⟨(R u120 Z1224 120),(R (R Z5157 u84 84) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2256,Z5809,Z2256,Z2256⟩,⟨Z3437,(R Z6973 u31 31),Z3437,Z3437⟩⟩,⟨⟨Z493,(R (R Z4770 u76 76) u93 93),Z493,Z493⟩,⟨(R (R (R Z1627 u16 16) u28 28) u31 31),(R Z5275 u106 106),(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R (R Z1627 u16 16) u28 28) u31 31)⟩,⟨(R u121 Z2548 121),Z6248,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,Z7216,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4877 u76 76) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1836,(R (R Z5512 u93 93) u96 96),Z1836,Z1836⟩,⟨(R u63 Z2836 63),(R Z6584 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3883,(R (R Z7449 u16 16) u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4235,(R Z7628 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R Z5071 u84 84),Z1079,Z1079⟩,⟨(R u120 Z2072 120),Z5674,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3201 126),(R Z6844 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4571 u106 106),(R (R Z7792 u31 31) u116 116),(R u71 Z327 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5209 u96 96),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2316 u61 61),Z5964,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3510,(R (R Z7007 u31 31) u116 116),Z3510,Z3510⟩⟩,⟨⟨Z548,(R (R Z4805 u76 76) u109 109),Z548,Z548⟩,⟨Z1712,(R (R Z5421 u93 93) u106 106),Z1712,Z1712⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z6312 u16 16) u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3756,Z7268,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z845 65),(R Z4919 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,(R (R Z5545 u93 93) u106 106),Z1885,Z1885⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6700,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,⟨(R Z4008 u76 76),(R (R Z7470 u16 16) u99 99),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨Z180,(R Z4387 u93 93),Z7682,Z180⟩,⟨Z1118,(R (R Z5109 u84 84) u93 93),Z1118,Z1118⟩,⟨Z2162,(R (R Z5713 u106 106) u117 117),Z2162,Z2162⟩,⟨Z3325,(R (R Z6867 u99 99) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z363 71),(R Z4644 u109 109),(R (R Z7828 u99 99) u116 116),(R u71 Z363 71)⟩,⟨Z1375,(R Z5230 u93 93),Z1375,Z1375⟩,⟨(R u126 Z2394 126),Z6040,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3589,(R Z7078 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z4828 u76 76) u96 96) u106 106),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1759 u106 106),(R Z5446 u109 109),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2668,(R Z6412 u28 28),Z2668,Z2668⟩,⟨Z3792,(R (R Z7360 u28 28) u116 116),Z3792,Z3792⟩⟩,⟨⟨(R u90 Z899 90),(R Z4967 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1940,(R Z5579 u93 93),Z1940,Z1940⟩,⟨(R u121 Z2955 121),Z6744,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4076,(R Z7503 u31 31),Z4076,Z4076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4098,Z7518,(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R Z4973 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1952,(R (R Z5590 u96 96) u109 109),Z1952,Z1952⟩,⟨(R u121 Z2960 121),(R Z6754 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4407 u93 93) u117 117),(R (R Z7695 u28 28) u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R (R (R Z5117 u84 84) u96 96) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2200,(R (R Z5728 u109 109) u117 117),Z2200,Z2200⟩,⟨Z3339,(R Z6879 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z368 71),(R Z4696 u117 117),Z7837,(R u71 Z368 71)⟩,⟨Z1384,(R (R Z5237 u96 96) u106 106),Z1384,Z1384⟩,⟨(R u48 Z2405 48),Z6060,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3613,Z7101,Z3613,Z3613⟩⟩,⟨⟨(R Z675 u16 16),(R (R (R Z4834 u76 76) u96 96) u117 117),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R Z1764 u106 106),(R Z5454 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2676,(R Z6444 u116 116),Z2676,Z2676⟩,⟨Z3805,(R Z7400 u16 16),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4142 u84 84),(R Z7579 u31 31),(R u65 Z29 65)⟩,⟨Z969,(R Z5002 u106 106),Z969,Z969⟩,⟨Z1976,(R (R Z5615 u96 96) u106 106),Z1976,Z1976⟩,⟨(R u57 Z3033 57),(R (R Z6791 u16 16) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z269,(R Z4462 u96 96),(R (R Z7746 u28 28) u116 116),Z269⟩,⟨(R u71 Z1172 71),(R (R Z5140 u84 84) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2243 48),(R (R Z5775 u106 106) u117 117),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3412,(R Z6940 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1509 62),Z5259,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R Z6176 u16 16),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,⟨Z3651,(R Z7168 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z705,(R (R Z4859 u76 76) u106 106),Z705,Z705⟩,⟨Z1825,(R Z5482 u109 109),Z1825,Z1825⟩,⟨(R u62 Z2781 62),Z6532,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3868,(R (R Z7425 u16 16) u31 31),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4195,(R Z7602 u31 31),(R u65 Z62 65)⟩,⟨Z1032,(R Z5052 u117 117),Z1032,Z1032⟩,⟨(R u71 Z2019 71),Z5657,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6819 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),Z4534,(R (R Z7777 u31 31) u99 99),(R u7 Z314 7)⟩,⟨(R u57 Z1251 57),(R (R Z5166 u84 84) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u48 Z2261 48),(R (R Z5828 u109 109) u117 117),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3451,(R Z6980 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z515,(R Z4775 u76 76),Z515,Z515⟩,⟨Z1659,(R Z5287 u109 109),Z1659,Z1659⟩,⟨Z2581,(R Z6268 u99 99),Z2581,Z2581⟩,⟨Z3715,Z7244,Z3715,Z3715⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z4899 u76 76) u117 117),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1857,(R (R Z5519 u93 93) u96 96),Z1857,Z1857⟩,⟨(R u120 Z2857 120),(R Z6632 u99 99),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3967,(R (R Z7455 u16 16) u31 31),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4322,(R (R Z7643 u28 28) u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1086,(R (R Z5092 u84 84) u106 106),Z1086,Z1086⟩,⟨(R u57 Z2089 57),(R Z5682 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6851 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4592 u109 109),(R Z7799 u99 99),(R u71 Z332 71)⟩,⟨Z1355,Z5216,Z1355,Z1355⟩,⟨Z2348,Z5984,Z2348,Z2348⟩,⟨Z3528,(R Z7032 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4814 u76 76) u93 93),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1732,(R Z5431 u96 96),Z1732,Z1732⟩,⟨Z2632,(R Z6332 u16 16),Z2632,Z2632⟩,⟨Z3763,(R Z7290 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),(R Z4927 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u109 109),(R Z5553 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2933 57),Z6727,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R Z4030 u76 76),(R Z7479 u16 16),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4114,(R (R Z7529 u28 28) u116 116),(R u1 Z17 1)⟩,⟨Z938,(R Z4980 u96 96),Z938,Z938⟩,⟨Z1957,(R Z5596 u96 96),Z1957,Z1957⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6762 u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4422 u96 96),(R Z7713 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5122 u84 84) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2216,Z5741,Z2216,Z2216⟩,⟨Z3353,(R Z6892 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),(R Z4716 u117 117),(R Z7849 u116 116),(R u1 Z389 1)⟩,⟨Z1391,(R Z5242 u96 96),Z1391,Z1391⟩,⟨(R u63 Z2415 63),Z6084,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3618,(R Z7126 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z680,(R Z4840 u76 76),Z680,Z680⟩,⟨Z1787,Z5459,Z1787,Z1787⟩,⟨Z2686,(R Z6468 u99 99),Z2686,Z2686⟩,⟨Z3833,(R Z7408 u16 16),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4154 u84 84),(R Z7589 u28 28),(R u65 Z33 65)⟩,⟨Z976,(R (R Z5013 u106 106) u109 109),Z976,Z976⟩,⟨(R u7 Z1986 7),(R (R Z5621 u96 96) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),(R Z6797 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z288,Z4478,(R (R Z7753 u28 28) u99 99),Z288⟩,⟨Z1187,(R Z5146 u84 84),Z1187,Z1187⟩,⟨(R u48 Z2247 48),(R Z5790 u109 109),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3422,(R Z6950 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z455,(R (R (R Z4758 u76 76) u84 84) u106 106),Z455,Z455⟩,⟨(R u62 Z1520 62),(R Z5264 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2509 57),Z6212,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R (R Z7192 u16 16) u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1829,Z5494,Z1829,Z1829⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6560 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3876,(R (R Z7437 u16 16) u99 99),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4206,(R Z7614 u99 99),(R u65 Z66 65)⟩,⟨(R Z1070 u93 93),(R Z5061 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u48 Z2041 48),(R Z5663 u106 106),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u62 Z3191 62),(R Z6837 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4548,(R (R Z7781 u31 31) u99 99),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z5178 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2289 u106 106) u112 112),Z5855,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3488,(R (R Z6992 u28 28) u31 31),Z3488,Z3488⟩⟩,⟨⟨Z535,(R (R Z4780 u76 76) u117 117),Z535,Z535⟩,⟨(R u1 Z1677 1),(R Z5299 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2586,(R Z6288 u116 116),Z2586,Z2586⟩,⟨Z3729,(R Z7253 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4908 u84 84) u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R Z1866 u99 99),(R Z5526 u93 93),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u120 Z2908 120),Z6656,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z3990 u76 76),(R (R (R Z7459 u16 16) u31 31) u116 116),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨Z160,Z4362,(R (R Z7653 u31 31) u99 99),Z160⟩,⟨Z1101,(R Z5097 u84 84),Z1101,Z1101⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5694 u117 117),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6856 u99 99),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4616,(R Z7810 u116 116),(R u7 Z337 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5222 u93 93) u96 96),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u62 Z2358 62),(R Z6004 u99 99),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3545,(R Z7070 u16 16),Z3545,Z3545⟩⟩,⟨⟨Z615,(R (R (R Z4818 u76 76) u93 93) u109 109),Z615,Z615⟩,⟨Z1739,(R (R Z5435 u96 96) u109 109),Z1739,Z1739⟩,⟨Z2657,(R Z6348 u16 16),Z2657,Z2657⟩,⟨Z3778,(R Z7301 u16 16),Z3778,Z3778⟩⟩,⟨⟨Z877,Z4935,Z877,Z877⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5560 u93 93) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2940 57),Z6735,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4050 u84 84),(R (R Z7486 u16 16) u116 116),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4123 u84 84),(R Z7548 u99 99),(R u65 Z21 65)⟩,⟨Z943,(R Z4985 u96 96),Z943,Z943⟩,⟨Z1966,(R Z5602 u96 96),Z1966,Z1966⟩,⟨Z3018,(R Z6782 u16 16),Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4434 u96 96),(R Z7732 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5128 u84 84) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2225,(R Z5755 u106 106),Z2225,Z2225⟩,⟨Z3373,(R Z6923 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4738 u76 76) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5248 u106 106),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z6104,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3633,(R (R Z7135 u28 28) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z691,(R (R Z4845 u76 76) u117 117),Z691,Z691⟩,⟨Z1791,(R Z5467 u106 106),Z1791,Z1791⟩,⟨(R Z2740 u61 61),Z6492,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3858,(R (R Z7414 u16 16) u31 31),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4170 u84 84),(R Z7593 u28 28),(R u1 Z37 1)⟩,⟨Z983,(R Z5021 u109 109),Z983,Z983⟩,⟨(R u7 Z1993 7),(R (R (R Z5628 u96 96) u109 109) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z6807,Z3071,Z3071⟩⟩,⟨⟨Z294,Z4495,(R (R Z7761 u28 28) u116 116),Z294⟩,⟨(R Z1205 u56 56),(R (R Z5152 u84 84) u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u48 Z2253 48),Z5802,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3428,(R Z6961 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4763 u76 76) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5271 u106 106),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2541 121),(R Z6236 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,(R Z7198 u16 16),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z742 71),(R Z4871 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1833,(R (R Z5509 u93 93) u96 96),Z1833,Z1833⟩,⟨(R u126 Z2816 126),(R (R Z6576 u31 31) u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3880,(R (R Z7445 u16 16) u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4216 u106 106),Z7624,(R u65 Z70 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5065 u84 84) u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 Z2062 120),(R (R Z5668 u106 106) u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 Z3195 126),(R (R Z6841 u28 28) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4566 u106 106),(R Z7788 u31 31),(R u71 Z324 71)⟩,⟨(R u90 Z1322 90),(R Z5185 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5918 u31 31),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3501,(R Z7003 u31 31),Z3501,Z3501⟩⟩,⟨⟨(R Z543 u76 76),(R Z4801 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5308 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6304 u16 16),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3738,(R Z7260 u31 31),Z3738,Z3738⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4913 u84 84) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u116 116),(R (R Z5538 u93 93) u117 117),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 Z2920 120),Z6680,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨(R Z4002 u76 76),(R Z7465 u16 16),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨Z164,(R Z4380 u93 93),Z7663,Z164⟩,⟨Z1108,(R (R Z5104 u84 84) u93 93),Z1108,Z1108⟩,⟨Z2159,(R Z5703 u117 117),Z2159,Z2159⟩,⟨Z3321,(R Z6864 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),(R Z4632 u109 109),(R Z7824 u99 99),(R u7 Z344 7)⟩,⟨Z1372,(R Z5226 u93 93),Z1372,Z1372⟩,⟨(R u62 Z2365 62),Z6020,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3575,(R (R Z7075 u16 16) u99 99),Z3575,Z3575⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4824 u76 76) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1751,(R Z5441 u96 96),Z1751,Z1751⟩,⟨(R (R Z2663 u99 99) u116 116),Z6404,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3784,(R Z7323 u31 31),Z3784,Z3784⟩⟩,⟨⟨(R Z890 u26 26),(R Z4958 u109 109),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1930,(R Z5572 u93 93),Z1930,Z1930⟩,⟨(R u57 Z2947 57),(R Z6741 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4068 u93 93),Z7498,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4135 u84 84) u93 93),(R Z7562 u116 116),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z4993,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1972,(R (R (R Z5609 u96 96) u106 106) u109 109),Z1972,Z1972⟩,⟨(R u57 Z3022 57),(R (R Z6786 u16 16) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z262,(R Z4447 u96 96),(R (R (R Z7739 u28 28) u31 31) u116 116),Z262⟩,⟨(R u71 Z1165 71),(R Z5133 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2239 u99 99),(R (R Z5763 u106 106) u109 109),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3384,(R (R Z6936 u16 16) u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4743 u76 76) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5253,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u48 Z2455 48),(R Z6136 u31 31),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3644,(R Z7153 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R Z701 u94 94),(R Z4853 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1821,(R Z5473 u109 109),Z1821,Z1821⟩,⟨(R Z2745 u61 61),Z6512,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3862,(R Z7419 u16 16),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4175 u84 84) u117 117),(R (R Z7598 u31 31) u99 99),(R u1 Z41 1)⟩,⟨(R Z992 u28 28),(R Z5043 u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2007 71),(R Z5641 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6814,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z298,(R Z4516 u106 106),(R Z7771 u31 31),Z298⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5159 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2257,(R Z5812 u117 117),Z2257,Z2257⟩,⟨Z3439,(R Z6975 u99 99),Z3439,Z3439⟩⟩,⟨⟨Z496,(R (R Z4771 u76 76) u96 96),Z496,Z496⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5277 u109 109),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2556 u117 117),Z6252,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3708,(R Z7217 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1837,(R (R (R Z5513 u93 93) u96 96) u109 109),Z1837,Z1837⟩,⟨(R u63 Z2839 63),(R Z6592 u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3884,(R (R Z7450 u16 16) u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4240 u117 117),(R Z7632 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,(R (R Z5088 u84 84) u93 93),Z1080,Z1080⟩,⟨(R u120 Z2075 120),Z5675,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3202 126),(R Z6845 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4576 u106 106) u117 117),(R Z7793 u31 31),(R u71 Z328 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5210,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2318 u61 61),Z5968,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3512,Z7012,Z3512,Z3512⟩⟩,⟨⟨Z550,(R Z4807 u76 76),Z550,Z550⟩,⟨Z1723,(R Z5422 u93 93),Z1723,Z1723⟩,⟨Z2613,(R (R Z6313 u16 16) u31 31),Z2613,Z2613⟩,⟨Z3758,(R Z7273 u99 99),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z847 65),(R Z4923 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R (R Z5546 u93 93) u106 106),Z1893,Z1893⟩,⟨(R u120 (R Z2927 u116 116) 120),Z6708,(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩,⟨(R (R Z4010 u76 76) u106 106),(R (R Z7471 u16 16) u99 99),(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4391 u93 93) u109 109),(R Z7683 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1121,(R (R Z5110 u84 84) u93 93),Z1121,Z1121⟩,⟨Z2189,(R Z5715 u106 106),Z2189,Z2189⟩,⟨Z3326,Z6870,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z364 71),Z4675,(R Z7829 u99 99),(R u71 Z364 71)⟩,⟨Z1376,(R (R Z5231 u93 93) u117 117),Z1376,Z1376⟩,⟨(R (R (R Z2396 u106 106) u109 109) u112 112),(R Z6041 u16 16),(R (R (R Z2396 u106 106) u109 109) u112 112),(R (R (R Z2396 u106 106) u109 109) u112 112)⟩,⟨Z3591,(R (R Z7080 u16 16) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z652,(R (R Z4829 u76 76) u96 96),Z652,Z652⟩,⟨(R Z1760 u106 106),Z5448,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2669,(R Z6416 u31 31),Z2669,Z2669⟩,⟨Z3795,(R Z7364 u31 31),Z3795,Z3795⟩⟩,⟨⟨(R u90 Z907 90),(R Z4968 u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1943,(R (R Z5582 u93 93) u117 117),Z1943,Z1943⟩,⟨(R u121 Z2956 121),(R Z6746 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4080,Z7508,Z4080,Z4080⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4100,(R Z7520 u116 116),(R u1 Z7 1)⟩,⟨Z917,(R (R Z4975 u93 93) u117 117),Z917,Z917⟩,⟨Z1953,(R Z5592 u96 96),Z1953,Z1953⟩,⟨(R u121 Z2961 121),(R Z6755 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4408 u93 93) u117 117),(R Z7700 u31 31),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1128 u94 94),(R (R Z5118 u84 84) u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,(R Z5730 u109 109),Z2207,Z2207⟩,⟨Z3341,(R Z6881 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z369 71),Z4702,(R Z7838 u116 116),(R u71 Z369 71)⟩,⟨Z1388,(R Z5238 u96 96),Z1388,Z1388⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6068 u31 31),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3614,Z7103,Z3614,Z3614⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4836 u76 76) u96 96),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1768,Z5455,Z1768,Z1768⟩,⟨Z2680,Z6448,Z2680,Z2680⟩,⟨Z3806,(R (R Z7404 u16 16) u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4144 u84 84),Z7584,(R u65 Z30 65)⟩,⟨Z971,(R Z5004 u109 109),Z971,Z971⟩,⟨Z1977,(R (R Z5617 u96 96) u109 109),Z1977,Z1977⟩,⟨(R u57 Z3034 57),Z6793,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z270,(R Z4463 u96 96),(R (R Z7749 u28 28) u99 99),Z270⟩,⟨(R u71 Z1174 71),(R Z5142 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,(R Z5777 u106 106),Z2244,Z2244⟩,⟨Z3413,(R Z6941 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z436,(R (R (R Z4755 u76 76) u84 84) u96 96),Z436,Z436⟩,⟨(R u62 Z1510 62),(R Z5260 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),Z6188,(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,⟨Z3653,(R Z7170 u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4860 u76 76) u106 106) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1826,(R Z5483 u109 109),Z1826,Z1826⟩,⟨(R u62 Z2789 62),(R (R Z6536 u28 28) u31 31),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3873,(R Z7430 u16 16),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4199 u93 93),(R (R Z7603 u31 31) u116 116),(R u65 Z63 65)⟩,⟨Z1038,(R Z5058 u84 84),Z1038,Z1038⟩,⟨(R u71 Z2023 71),Z5658,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3120 u122 122),(R Z6829 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z4535,(R (R Z7778 u31 31) u99 99),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5167 u84 84) u109 109),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2262,(R Z5830 u109 109),Z2262,Z2262⟩,⟨Z3452,(R Z6983 u31 31),Z3452,Z3452⟩⟩,⟨⟨Z517,(R (R Z4776 u76 76) u109 109),Z517,Z517⟩,⟨(R u1 Z1663 1),(R (R Z5288 u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z6272,Z2582,Z2582⟩,⟨Z3719,(R Z7246 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z4904 u84 84),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1859,(R (R Z5522 u93 93) u106 106),Z1859,Z1859⟩,⟨(R u120 Z2858 120),(R Z6636 u99 99),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z3976 u76 76),(R (R Z7456 u16 16) u31 31),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4330 u106 106),(R Z7646 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z5093 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R (R Z5683 u109 109) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6852 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4602,(R (R Z7801 u99 99) u116 116),(R u71 Z333 71)⟩,⟨Z1361,Z5217,Z1361,Z1361⟩,⟨(R u62 (R u48 Z2351 48) 62),Z5988,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3530,(R Z7038 u16 16),Z3530,Z3530⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4815 u76 76) u93 93),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1734,(R Z5432 u96 96),Z1734,Z1734⟩,⟨Z2635,(R Z6333 u16 16),Z2635,Z2635⟩,⟨Z3764,(R Z7295 u16 16),Z3764,Z3764⟩⟩,⟨⟨(R u65 Z856 65),(R Z4929 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),(R Z5554 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2936 57),Z6731,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z4031 u76 76),(R (R Z7481 u16 16) u116 116),(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4116,(R Z7534 u31 31),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4981 u96 96) u106 106),Z940,Z940⟩,⟨Z1960,(R (R Z5598 u96 96) u106 106),Z1960,Z1960⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6769 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4430 u96 96) u106 106),(R Z7714 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2219,Z5745,Z2219,Z2219⟩,⟨Z3355,(R Z6917 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4733 u76 76) u84 84),(R Z7852 u116 116),(R u1 Z392 1)⟩,⟨Z1392,(R (R Z5243 u96 96) u117 117),Z1392,Z1392⟩,⟨(R u63 Z2417 63),Z6088,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3619,(R (R Z7130 u28 28) u99 99),Z3619,Z3619⟩⟩,⟨⟨Z682,(R (R Z4841 u76 76) u109 109),Z682,Z682⟩,⟨Z1788,(R Z5460 u117 117),Z1788,Z1788⟩,⟨(R Z2692 u56 56),Z6472,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3835,(R (R Z7409 u16 16) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4156 u84 84),(R (R Z7590 u28 28) u99 99),(R u65 Z34 65)⟩,⟨Z977,(R Z5015 u106 106),Z977,Z977⟩,⟨(R u7 Z1987 7),(R Z5623 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3058 121),Z6803,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z291,Z4480,(R Z7755 u28 28),Z291⟩,⟨Z1193,(R (R Z5148 u84 84) u106 106),Z1193,Z1193⟩,⟨(R u48 Z2248 48),(R Z5791 u109 109),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3424,Z6955,Z3424,Z3424⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4759 u76 76) u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5266,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u57 Z2512 57),Z6216,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,(R (R Z7193 u16 16) u31 31),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4866 u76 76) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1830,(R Z5495 u117 117),Z1830,Z1830⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z6564 u28 28) u116 116),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3877,(R Z7440 u16 16),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4208,(R Z7615 u99 99),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),(R Z5062 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u48 Z2045 48),(R (R Z5664 u106 106) u109 109),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u62 Z3192 62),Z6838,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4554 u106 106),(R Z7783 u31 31),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R (R Z5179 u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5858 u117 117),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3489,(R Z6995 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z538,(R Z4782 u76 76),Z538,Z538⟩,⟨(R u1 Z1678 1),Z5301,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2596,Z6292,Z2596,Z2596⟩,⟨Z3733,(R Z7254 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z811,(R Z4909 u84 84),Z811,Z811⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5527 u93 93),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u120 Z2912 120),Z6660,(R u120 Z2912 120),(R u120 Z2912 120)⟩,⟨(R (R Z3995 u76 76) u93 93),(R (R Z7461 u16 16) u99 99),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4371 u93 93) u96 96),(R Z7656 u31 31),Z161⟩,⟨Z1102,(R (R Z5098 u84 84) u117 117),Z1102,Z1102⟩,⟨Z2145,Z5696,Z2145,Z2145⟩,⟨Z3318,Z6858,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),(R Z4628 u109 109),(R Z7813 u116 116),(R u7 Z338 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5223 u93 93),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6008,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3547,(R Z7071 u16 16),Z3547,Z3547⟩⟩,⟨⟨Z621,(R (R Z4820 u76 76) u93 93),Z621,Z621⟩,⟨Z1741,(R Z5437 u96 96),Z1741,Z1741⟩,⟨(R (R Z2660 u99 99) u116 116),Z6360,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3780,(R Z7303 u16 16),Z3780,Z3780⟩⟩,⟨⟨(R Z885 u26 26),(R Z4952 u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1924,(R (R Z5561 u93 93) u109 109),Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z6737,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4052 u84 84),(R (R Z7488 u16 16) u116 116),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4124 u84 84),Z7553,(R u65 Z22 65)⟩,⟨Z954,(R (R Z4987 u96 96) u117 117),Z954,Z954⟩,⟨Z1968,(R (R Z5604 u96 96) u117 117),Z1968,Z1968⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6783 u16 16) u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4435 u96 96),(R (R (R Z7734 u28 28) u31 31) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5129 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2236 u99 99),(R Z5756 u106 106),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3375,Z6926,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z418 65),(R Z4739 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1455,Z5249,Z1455,Z1455⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z6108,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3635,(R Z7140 u31 31),Z3635,Z3635⟩⟩,⟨⟨Z693,(R Z4847 u76 76),Z693,Z693⟩,⟨Z1818,(R Z5468 u106 106),Z1818,Z1818⟩,⟨(R Z2741 u61 61),(R Z6496 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3859,(R Z7415 u16 16),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4171 u84 84),(R Z7594 u28 28),(R u1 Z38 1)⟩,⟨Z986,Z5024,Z986,Z986⟩,⟨(R u7 Z1995 7),(R (R Z5630 u96 96) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3092 u64 64),(R Z6808 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z295,Z4496,(R (R Z7764 u28 28) u116 116),Z295⟩,⟨(R Z1207 u56 56),(R (R (R Z5153 u84 84) u106 106) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u48 Z2254 48),(R Z5803 u117 117),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3430,(R Z6962 u31 31),Z3430,Z3430⟩⟩,⟨⟨(R u90 Z483 90),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5272 u106 106),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2542 121),Z6240,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,(R Z7199 u16 16),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4872 u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1834,(R (R Z5510 u93 93) u96 96),Z1834,Z1834⟩,⟨(R u126 Z2818 126),(R Z6580 u31 31),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,(R (R (R Z7446 u16 16) u28 28) u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4223 u109 109),(R Z7625 u116 116),(R u65 Z71 65)⟩,⟨Z1076,(R Z5068 u84 84),Z1076,Z1076⟩,⟨(R u120 Z2068 120),(R Z5670 u106 106),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 Z3197 126),(R Z6842 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4568 u106 106),(R (R Z7789 u31 31) u116 116),(R u71 Z325 71)⟩,⟨(R u90 Z1328 90),(R (R Z5188 u84 84) u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5956,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3503,(R Z7004 u31 31),Z3503,Z3503⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4803 u76 76) u106 106),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1703 65),(R (R Z5418 u93 93) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6305 u16 16),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3739,(R Z7261 u31 31),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z840 65),(R Z4916 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5540 u93 93),Z1871,Z1871⟩,⟨(R u120 Z2924 120),Z6688,(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨(R Z4004 u76 76),(R (R Z7466 u16 16) u116 116),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4383 u93 93) u106 106),(R Z7676 u116 116),Z165⟩,⟨Z1112,(R (R (R Z5105 u84 84) u93 93) u106 106),Z1112,Z1112⟩,⟨Z2160,(R (R Z5709 u106 106) u109 109),Z2160,Z2160⟩,⟨Z3322,(R Z6865 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4635 u109 109) u117 117),(R (R Z7825 u99 99) u116 116),(R u71 Z361 71)⟩,⟨Z1373,(R (R Z5227 u93 93) u109 109),Z1373,Z1373⟩,⟨(R u62 Z2367 62),(R Z6024 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3577,(R Z7076 u16 16),Z3577,Z3577⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4826 u76 76) u96 96),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1754,Z5443,Z1754,Z1754⟩,⟨(R (R Z2664 u99 99) u116 116),Z6408,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3787,(R Z7334 u31 31),Z3787,Z3787⟩⟩,⟨⟨(R u90 Z895 90),Z4960,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1931,(R Z5575 u93 93),Z1931,Z1931⟩,⟨(R (R u57 Z2948 57) u61 61),Z6742,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4071 u96 96),(R Z7499 u116 116),(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4136 u84 84) u93 93),(R Z7566 u116 116),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),Z4997,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1973,(R (R Z5611 u96 96) u106 106),Z1973,Z1973⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6788 u16 16),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z265,(R Z4448 u96 96),(R (R Z7741 u28 28) u99 99),Z265⟩,⟨(R u71 Z1167 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2240 u99 99),(R (R (R Z5764 u106 106) u109 109) u117 117),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3385,(R (R Z6937 u16 16) u31 31),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z427 65),(R Z4749 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5254 u117 117),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u48 Z2459 48),Z6152,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3645,(R Z7154 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R Z702 u94 94),(R Z4854 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1822,Z5475,Z1822,Z1822⟩,⟨Z2772,Z6516,Z2772,Z2772⟩,⟨Z3863,(R Z7420 u16 16),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4176 u84 84) u117 117),(R Z7599 u31 31),(R u1 Z42 1)⟩,⟨(R Z995 u28 28),Z5045,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2012 71),(R Z5645 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3107,Z6815,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z304 7),(R Z4523 u109 109),(R Z7772 u31 31),(R u7 Z304 7)⟩,⟨Z1235,(R Z5160 u84 84),Z1235,Z1235⟩,⟨Z2258,(R Z5823 u109 109),Z2258,Z2258⟩,⟨Z3441,Z6976,Z3441,Z3441⟩⟩,⟨⟨Z499,(R Z4772 u76 76),Z499,Z499⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z5280,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2560,(R Z6256 u28 28),Z2560,Z2560⟩,⟨Z3710,(R Z7218 u31 31),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z751 71),(R Z4889 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1838,(R (R Z5515 u93 93) u96 96),Z1838,Z1838⟩,⟨(R u63 Z2840 63),(R (R Z6596 u31 31) u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3885,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4248,(R Z7634 u31 31),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1081,(R (R Z5089 u84 84) u96 96),Z1081,Z1081⟩,⟨(R Z2078 u112 112),(R Z5676 u117 117),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u126 Z3207 126),(R (R Z6846 u28 28) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4582 u106 106),(R (R Z7794 u31 31) u116 116),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5211,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2319 u61 61),(R Z5972 u16 16),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3515,(R Z7018 u99 99),Z3515,Z3515⟩⟩,⟨⟨Z555,(R Z4808 u76 76),Z555,Z555⟩,⟨Z1724,(R (R Z5423 u93 93) u109 109),Z1724,Z1724⟩,⟨Z2619,(R (R Z6316 u16 16) u31 31),Z2619,Z2619⟩,⟨Z3759,(R Z7274 u99 99),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z849 65),(R Z4924 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R (R (R Z5547 u93 93) u106 106) u117 117),Z1894,Z1894⟩,⟨(R u120 Z2928 120),(R Z6712 u116 116),(R u120 Z2928 120),(R u120 Z2928 120)⟩,⟨(R Z4014 u76 76),(R (R (R Z7472 u16 16) u99 99) u116 116),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4392 u93 93) u109 109),(R (R Z7688 u28 28) u31 31),(R Z189 u76 76)⟩,⟨(R Z1123 u94 94),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2194,(R Z5717 u109 109),Z2194,Z2194⟩,⟨Z3328,Z6874,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z365 71),(R Z4680 u117 117),(R (R Z7830 u99 99) u116 116),(R u71 Z365 71)⟩,⟨Z1377,(R Z5233 u93 93),Z1377,Z1377⟩,⟨Z2401,(R Z6044 u16 16),Z2401,Z2401⟩,⟨Z3594,Z7096,Z3594,Z3594⟩⟩,⟨⟨Z657,(R (R (R Z4830 u76 76) u96 96) u109 109),Z657,Z657⟩,⟨Z1761,Z5449,Z1761,Z1761⟩,⟨Z2670,(R Z6424 u99 99),Z2670,Z2670⟩,⟨Z3800,(R Z7365 u31 31),Z3800,Z3800⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4969 u93 93) u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1945,(R Z5587 u96 96),Z1945,Z1945⟩,⟨(R u121 Z2957 121),(R Z6749 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4084 u106 106),(R Z7510 u116 116),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31186 ok31186)
