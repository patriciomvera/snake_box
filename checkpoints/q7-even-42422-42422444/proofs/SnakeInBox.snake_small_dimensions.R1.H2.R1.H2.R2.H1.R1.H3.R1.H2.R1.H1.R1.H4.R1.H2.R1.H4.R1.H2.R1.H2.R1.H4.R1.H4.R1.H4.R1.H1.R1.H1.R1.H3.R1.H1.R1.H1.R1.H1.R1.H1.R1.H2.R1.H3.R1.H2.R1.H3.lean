import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s18219 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116998268757737526) (lf 90117) (lf 90117)) (node (lf 11879637129) (lf 7969849206241004863510) (lf 11879637129) (lf 11879637129)) (lf 52232909840411) (lf 3514795)) (node (node (lf 1400971) (lf 1117009263874179148) (lf 1400971) (lf 1400971)) (node (lf 837768498751226002) (lf 7453277332776530870314) (lf 837768498751226002) (lf 837768498751226002)) (lf 62129454243941) (lf 954848892238331932)) (node (node (lf 1220629) (lf 8781397851398063046664) (lf 1220629) (lf 1220629)) (lf 106115624272032) (lf 17114800375) (lf 105565196386356)) (node (node (lf 6375596059) (lf 738667311682322444) (lf 6375596059) (lf 6375596059)) (lf 6375989319) (lf 3522845) (lf 139652607492186))) (node (node (node (lf 1335435) (lf 864793387868880954) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 6494019610548032061466) (lf 12550758563) (lf 12550758563)) (lf 140202833862863) (lf 3408241)) (node (node (lf 647185) (lf 126451354222692) (lf 647185) (lf 647185)) (node (lf 11437512784544503578646) (lf 891820490707484740) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16040878283) (lf 126453166161974)) (node (node (lf 954862087049461892) (lf 7969849198544423469064) (lf 954862087049461892) (lf 954862087049461892)) (lf 46734412161093) (lf 1720444884563640414) (lf 819254)) (node (node (lf 10625612834976808796176) (lf 7969849200743446724620) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 15034073232) (lf 3309867) (lf 85769423978524))) (node (node (node (lf 9463472261) (lf 1116998268757803072) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 882793494874718240) (lf 4228243495) (lf 4228243495)) (lf 6913040483) (lf 3391869)) (node (node (lf 7600842271574581133446) (lf 6124949611188743929864) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 102816283967642) (lf 8191246185913173721150) (lf 102816283967642) (lf 102816283967642)) (lf 1144045712428351662) (lf 1035947770391609434)) (node (node (lf 102814874558611) (lf 5534689831825006821388) (lf 102814874558611) (lf 102814874558611)) (lf 113263053914246) (lf 3449251) (lf 119859653066816)) (node (node (lf 1008911880453062800) (lf 7305604288900155785236) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 12544308436063486623764) (lf 3522875) (lf 1144019866924613676))) (node (node (node (lf 1368199) (lf 116554944118856) (lf 1368199) (lf 1368199)) (node (lf 11215908654132681342992) (lf 6494019617145101828134) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 61029808136231) (lf 12080734260)) (node (node (lf 1319057) (lf 8191029983444245594120) (lf 1319057) (lf 1319057)) (lf 140200551866543) (lf 1859763) (lf 126454307012636)) (node (node (lf 1279038238836817932) (lf 5682272791614206427148) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 50033081294923) (lf 3244303) (lf 14227767372)) (node (node (lf 12148056227) (lf 891794097059708948) (lf 12148056227) (lf 12148056227)) (lf 12618104422856315781190) (lf 3490121) (lf 98963563282484)))) (node (node (node (node (lf 286731) (lf 116553870311478) (lf 286731) (lf 286731)) (node (lf 12416491657) (lf 6051252716781923729434) (lf 12416491657) (lf 12416491657)) (lf 122610245001371) (lf 3457381)) (node (node (lf 42334217707533) (lf 981901273710936148) (lf 42334217707533) (lf 42334217707533)) (node (lf 1387172460461588500) (lf 101166479114282) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 62129454243913) (lf 126453166161964)) (node (node (lf 46732801187861) (lf 8191120055436793167880) (lf 46732801187861) (lf 46732801187861)) (lf 5033730115) (lf 2039929) (lf 123157382692916)) (node (node (lf 10805829787) (lf 7010528436916257636364) (lf 10805829787) (lf 10805829787)) (lf 1695943) (lf 3277089) (lf 139653010145376))) (node (node (node (lf 1597603) (lf 102261292859450) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 882806692369694746) (lf 24741897609229) (lf 24741897609229)) (lf 1144037465621479582) (lf 3359091)) (node (node (lf 1187979) (lf 1144050653250650212) (lf 1187979) (lf 1187979)) (node (lf 16711688377) (lf 972886383511928902) (lf 16711688377) (lf 16711688377)) (lf 1957999) (lf 1116994971498381370)) (node (node (lf 86871553228934) (lf 7969876220142187741192) (lf 86871553228934) (lf 86871553228934)) (lf 97926090784102505085681668) (lf 140204310257855) (lf 17046683702)) (node (node (lf 106113677910173) (lf 972854492306014220) (lf 106113677910173) (lf 106113677910173)) (lf 696403) (lf 3211569) (lf 98960878764076))) (node (node (node (lf 10000375941) (lf 9150539929242110165056) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 828753601907441700) (lf 11879702695) (lf 11879702695)) (lf 15504007331) (lf 3506557)) (node (node (lf 3288473613) (lf 8190984947447971807240) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956091) (lf 999903577860980798) (lf 69823350956091) (lf 69823350956091)) (lf 202317723713584) (lf 136348770959460)) (node (node (lf 120409073868947) (lf 6124985642184786214924) (lf 120409073868947) (lf 120409073868947)) (lf 1035941177349128326) (lf 3178761) (lf 12885819456)) (node (node (lf 11208532131) (lf 7305631310497920057364) (lf 11208532131) (lf 11208532131)) (lf 117112149942421) (lf 3408193) (lf 981901273039798316))) (node (node (node (lf 9740205138888510980100) (lf 1144034160575987784) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460881) (lf 855785095410728998) (lf 12953460881) (lf 12953460881)) (lf 131407143526567) (lf 1138764)) (node (node (lf 1812111379) (lf 693629116385280008) (lf 1812111379) (lf 1812111379)) (lf 1144019871287689374) (lf 958565) (lf 12080021548)) (node (node (lf 720662262378037388) (lf 6272586616372495335436) (lf 720662262378037388) (lf 720662262378037388)) (lf 12175256455500754599946) (lf 3227925) (lf 16643981388)) (node (node (lf 10846928735012479320070) (lf 828747003898052630) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 8120901717) (lf 3260747) (lf 1035926877187637300)))) (node (node (node (node (lf 1138821) (lf 126450683117622) (lf 1138821) (lf 1138821)) (node (lf 101166211170440) (lf 828750302701420570) (lf 101166211170440) (lf 101166211170440)) (lf 120410617757850) (lf 3424615)) (node (node (lf 81000834017446539126980612) (lf 1117009263874310228) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 101166881767472) (lf 101716973625493) (lf 101716973625493)) (lf 66527500738633) (lf 98961147199499)) (node (node (lf 117110136283283) (lf 855785093397463048) (lf 117110136283283) (lf 117110136283283)) (lf 14161584323) (lf 1693419988130267224) (lf 136351522422836)) (node (node (lf 10671579287) (lf 8781415867995595816972) (lf 10671579287) (lf 10671579287)) (lf 14966972619) (lf 3162407) (lf 17046683748))) (node (node (node (lf 1409359877) (lf 1035930175722520634) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 972862188887408666) (lf 1433647) (lf 1433647)) (lf 53332690018337) (lf 3375481)) (node (node (lf 1695889) (lf 720652914045222924) (lf 1695889) (lf 1695889)) (node (lf 1414164371814629418) (lf 118759604682840) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 13503584176538181550126) (lf 123154631229516)) (node (node (lf 50031738724379) (lf 7969885227341442498568) (lf 50031738724379) (lf 50031738724379)) (lf 13222035588) (lf 140204243140798) (lf 123157785346106)) (node (node (lf 123705863938193) (lf 7010438369321756573716) (lf 123705863938193) (lf 123705863938193)) (lf 14295916739) (lf 3424565) (lf 105557411676204))) (node (node (node (lf 13221666949) (lf 1116998268758032448) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 7453250307880231714852) (lf 12819226795) (lf 12819226795)) (lf 13134604255219359170628) (lf 3408255)) (node (node (lf 9731940489) (lf 8191020976244990836744) (lf 9731940489) (lf 9731940489)) (node (lf 96111964126363120197550110) (lf 972885278631592004) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 974899) (lf 139647305891952)) (node (node (lf 8043618171440365453450) (lf 7010429357724455305228) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 57730333745223) (lf 3293449) (lf 14227767368)) (node (node (lf 12013887651) (lf 6494019607249497178132) (lf 12013887651) (lf 12013887651)) (lf 972894631594852500) (lf 3195205) (lf 136347495825452))) (node (node (node (lf 79174032212100) (lf 136347495727176) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959857203) (lf 972878685722574886) (lf 3959857203) (lf 3959857203)) (lf 131407143297191) (lf 1138788)) (node (node (lf 12013707411) (lf 8191093033839028895752) (lf 12013707411) (lf 12013707411)) (lf 35738356162593) (lf 8523817079) (lf 589868)) (node (node (lf 87971467526284) (lf 7305604284502109274124) (lf 87971467526284) (lf 87971467526284)) (lf 981897982089117834) (lf 3277079) (lf 126458065109076)) (node (node (lf 11745419427) (lf 828753600967917590) (lf 11745419427) (lf 11745419427)) (lf 66526963769429) (lf 3490125) (lf 1116991671688364084)))) (node (node (node (node (lf 1138823) (lf 126451354222646) (lf 1138823) (lf 1138823)) (node (lf 32438613270563) (lf 6493992588950267789338) (lf 32438613270563) (lf 32438613270563)) (lf 8523604059) (lf 3285391)) (node (node (lf 85771571798154) (lf 1117012562409193562) (lf 85771571798154) (lf 85771571798154)) (node (lf 99517749035156) (lf 891817192172601406) (lf 99517749035156) (lf 99517749035156)) (lf 1958115) (lf 116557561364534)) (node (node (lf 117110136283269) (lf 101164197412872) (lf 117110136283269) (lf 117110136283269)) (lf 15235342531) (lf 136905708208312) (lf 589878)) (node (node (lf 14966579351) (lf 882806691430170636) (lf 14966579351) (lf 14966579351)) (lf 16040845519) (lf 3309863) (lf 16643981424))) (node (node (node (lf 2483134469) (lf 1035930176393625658) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 891813892027105312) (lf 7449485359) (lf 7449485359)) (lf 123710025179297) (lf 3539321)) (node (node (lf 1695879) (lf 855780694075883568) (lf 1695879) (lf 1695879)) (node (lf 105015911211163) (lf 7969876249829001691198) (lf 105015911211163) (lf 105015911211163)) (lf 17114718415) (lf 981901276328181844)) (node (node (lf 85232590957989897410068490) (lf 909801898499457032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1630279) (lf 3252619) (lf 139650460008506)) (node (node (lf 1008894837821505680) (lf 6272586620770541846548) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 981901281160872082) (lf 3424567) (lf 1144016568389681196))) (node (node (node (lf 319495) (lf 1116998268758130752) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 792723701350400036) (lf 16040583343) (lf 16040583343)) (lf 1892455) (lf 85771235328007)) (node (node (lf 10805715081) (lf 7010438362724686807048) (lf 10805715081) (lf 10805715081)) (node (lf 106115691405471) (lf 999907975907491910) (lf 106115691405471) (lf 106115691405471)) (lf 2023651) (lf 105563585773596)) (node (node (lf 18143888236557) (lf 7969660049559096819724) (lf 18143888236557) (lf 18143888236557)) (lf 48933166948361) (lf 3260685) (lf 15435874376)) (node (node (lf 55528894341157) (lf 882806691967041556) (lf 55528894341157) (lf 55528894341157)) (lf 6376071191) (lf 3211591) (lf 8043645206227906461748))) (node (node (node (lf 352267) (lf 136347495825480) (lf 352267) (lf 352267)) (node (lf 12148170915) (lf 855775195645329446) (lf 12148170915) (lf 12148170915)) (lf 1071983720075411622) (lf 16644137080)) (node (node (lf 14161207443) (lf 7305658325498614562824) (lf 14161207443) (lf 14161207443)) (lf 106115691389089) (lf 8523800679) (lf 917548)) (node (node (lf 4228128799) (lf 7010483400919983849484) (lf 4228128799) (lf 4228128799)) (lf 1695823) (lf 3244315) (lf 123159932829786)) (node (node (lf 11879637157) (lf 891813891356016662) (lf 11879637157) (lf 11879637157)) (lf 16644776148) (lf 3490135) (lf 1116994970222805046))))) (node (node (node (node (node (lf 155653) (lf 126450682888246) (lf 155653) (lf 155653)) (node (lf 12416508041) (lf 8191210135125922136086) (lf 12416508041) (lf 12416508041)) (lf 1558297154224275482) (lf 3375461)) (node (node (lf 1663115) (lf 126450683117644) (lf 1663115) (lf 1663115)) (node (lf 1482805) (lf 792726999885283370) (lf 1482805) (lf 1482805)) (lf 66527500755045) (lf 85771235917852)) (node (node (lf 29139004465171) (lf 6494019600652427411464) (lf 29139004465171) (lf 29139004465171)) (lf 106115624206496) (lf 16712130791) (lf 12080185396)) (node (node (lf 4228112407) (lf 6272640659568023879692) (lf 4228112407) (lf 4228112407)) (lf 7449731143) (lf 3178785) (lf 15033204832))) (node (node (node (lf 1597579) (lf 864793389747929146) (lf 1597579) (lf 1597579)) (node (lf 837765199679471754) (lf 7010528444612839030810) (lf 837765199679471754) (lf 837765199679471754)) (lf 140202833862815) (lf 3441009)) (node (node (lf 647199) (lf 1117019159478976612) (lf 647199) (lf 647199)) (node (lf 12953526453) (lf 972885284000301124) (lf 12953526453) (lf 12953526453)) (lf 16040681643) (lf 139647305891894)) (node (node (lf 954862087519248516) (lf 8191210127429340741640) (lf 954862087519248516) (lf 954862087519248516)) (lf 55530505183301) (lf 1720444884563640382) (lf 15435874358)) (node (node (lf 10625756950164884652048) (lf 855760901994168332) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 15034073232) (lf 3457325) (lf 1116978477548732444))) (node (node (node (lf 10000343173) (lf 954868679756578880) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 891800694129475616) (lf 7449468967) (lf 7449468967)) (lf 6778806339) (lf 3416479)) (node (node (lf 1187857) (lf 6272523563778688778248) (lf 1187857) (lf 1187857)) (node (lf 855786745484361882) (lf 891817186803892286) (lf 855786745484361882) (lf 855786745484361882)) (lf 62129856913457) (lf 1117012563684425818)) (node (node (lf 120407060603027) (lf 5682263784414951669772) (lf 120407060603027) (lf 120407060603027)) (lf 1035941177349128326) (lf 3482023) (lf 123158187999296)) (node (node (lf 2617548835) (lf 6272613642368306118676) (lf 2617548835) (lf 2617548835)) (lf 12544308434414017740820) (lf 3162431) (lf 116553870278700))) (node (node (node (lf 1630343) (lf 1035944469373550664) (lf 1630343) (lf 1630343)) (node (lf 11216124826914795126800) (lf 828755801064947750) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 108203214782563847118798918) (lf 1138742)) (node (node (lf 1450129) (lf 6125012661583527231496) (lf 1450129) (lf 1450129)) (lf 140200551866527) (lf 1728691) (lf 10469900316)) (node (node (lf 1279039888305586188) (lf 6272568601973985820684) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 50032947060803) (lf 3293455) (lf 14630469708)) (node (node (lf 12148056197) (lf 999880488116797460) (lf 12148056197) (lf 12148056197)) (lf 1777753) (lf 3162443) (lf 1116991671688036404)))) (node (node (node (node (lf 286739) (lf 126450682921014) (lf 286739) (lf 286739)) (node (lf 12416589961) (lf 6125039693076896153626) (lf 12416589961) (lf 12416589961)) (lf 122060489244874) (lf 3506533)) (node (node (lf 42334217805837) (lf 8486484175180238897236) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 855777394668585002) (lf 101716973740197) (lf 101716973740197)) (lf 66527500755017) (lf 136348770959404)) (node (node (lf 10182981046450943836164) (lf 765686710423339016) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 5033746499) (lf 13872496543863466164312) (lf 12080414772)) (node (node (lf 10805829783) (lf 7305676342096147333132) (lf 10805829783) (lf 10805829783)) (lf 1827023) (lf 3195173) (lf 15435874404))) (node (node (node (lf 7158066364012550996100) (lf 1116994970222919738) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 101165405372442) (lf 26941055082509) (lf 26941055082509)) (lf 1144037465621381278) (lf 3391859)) (node (node (lf 1187975) (lf 1117019159479058534) (lf 1187975) (lf 1187975)) (node (lf 136352328261812) (lf 999907981276201030) (lf 136352328261812) (lf 136352328261812)) (lf 69826572574823) (lf 116553870278663)) (node (node (lf 10134634630) (lf 8191237149027105013768) (lf 10134634630) (lf 10134634630)) (lf 97926681115941660810297348) (lf 140203773386943) (lf 105565599039546)) (node (node (lf 123705863954589) (lf 5682272796012252938260) (lf 123705863954589) (lf 123705863954589)) (lf 6107603027) (lf 3244337) (lf 954862082686615596))) (node (node (node (lf 11074117765) (lf 981890279399964736) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 6494019616045590200356) (lf 12819243183) (lf 12819243183)) (lf 1859779) (lf 3539325)) (node (node (lf 2214731785) (lf 630578721601978376) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956087) (lf 1071961172301643838) (lf 69823350956087) (lf 69823350956087)) (lf 202317723664432) (lf 126453166243942)) (node (node (lf 6862900449933387776138) (lf 6272559594774731063308) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 48933166964805) (lf 3211529) (lf 136352327729216)) (node (node (lf 11476967587) (lf 6272631656766815633428) (lf 11476967587) (lf 11476967587)) (lf 119311307415701) (lf 3473729) (lf 1117012562409111596))) (node (node (node (lf 9740205138888510980100) (lf 1144037459110920264) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105564995960976) (lf 882806693175001126) (lf 105564995960976) (lf 105564995960976)) (lf 127008828350631) (lf 14228217940)) (node (node (lf 1812127763) (lf 6272631650169745866760) (lf 1812127763) (lf 1812127763)) (lf 1144019871287591070) (lf 958549) (lf 442412)) (node (node (lf 87971467575444) (lf 6493947545257412608012) (lf 87971467575444) (lf 87971467575444)) (lf 13893198019) (lf 3326229) (lf 119860995244116)) (node (node (lf 10847144907794593103878) (lf 7010456384819777716246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6510288969) (lf 3293515) (lf 98963563511860)))) (node (node (node (node (lf 1204357) (lf 7517012022) (lf 1204357) (lf 1204357)) (node (lf 101166882275464) (lf 7010483408616565243930) (lf 101166882275464) (lf 101166882275464)) (lf 1826911) (lf 3309929)) (node (node (lf 702640716170477700) (lf 1035944470044786772) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101167217918116) (lf 7969849220534656024624) (lf 101167217918116) (lf 101167217918116)) (lf 66528037642313) (lf 98962757812235)) (node (node (lf 99516339626117) (lf 882806691161735176) (lf 99516339626117) (lf 99516339626117)) (lf 15235326147) (lf 136905775325369) (lf 139650057355316)) (node (node (lf 12819095707) (lf 7010555458514021908492) (lf 12819095707) (lf 12819095707)) (lf 16040714443) (lf 3211559) (lf 15435956326))) (node (node (node (lf 2483101701) (lf 102262098395194) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 828753601639006240) (lf 3288719403) (lf 3288719403)) (lf 193520556818520) (lf 3408249)) (node (node (lf 1302667) (lf 855760902866583564) (lf 1302667) (lf 1302667)) (node (lf 1414164371814629402) (lf 122058139566174) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 17114718439) (lf 6711509003)) (node (node (lf 85231410240267290920763402) (lf 8191246156226359771144) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 116561454579844) (lf 140203706269886) (lf 12483067962)) (node (node (lf 123708011454621) (lf 675621314945531924) (lf 123708011454621) (lf 123708011454621)) (lf 14295916691) (lf 3506485) (lf 139646432886828))) (node (node (node (lf 13221798021) (lf 1144019866924908608) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 765702103586127908) (lf 16040452267) (lf 16040452267)) (lf 13134604255219359170596) (lf 3441023)) (node (node (lf 10805715085) (lf 5682272789415183171592) (lf 10805715085) (lf 10805715085)) (node (lf 96114251527134608856825886) (lf 909835983359918150) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 811091) (lf 1144050654123114616)) (node (node (lf 8043618172539877081226) (lf 7231790286609372577804) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 48933166964745) (lf 3178765) (lf 14630469704)) (node (node (lf 15235113123) (lf 7010528441314304147476) (lf 15235113123) (lf 15235113123)) (lf 117112082825364) (lf 3227973) (lf 1144050653250650156))) (node (node (node (lf 1138699) (lf 139646433263688) (lf 1138699) (lf 1138699)) (node (lf 3557187603) (lf 999900283486847014) (lf 3557187603) (lf 3557187603)) (lf 135805189808295) (lf 15435874315)) (node (node (lf 14161191059) (lf 6272640657369000624136) (lf 14161191059) (lf 14161191059)) (lf 175926223028272) (lf 8121147495) (lf 14227767340)) (node (node (lf 1302559) (lf 693631315408535564) (lf 1302559) (lf 1302559)) (lf 42336231399437) (lf 3293463) (lf 14227996756)) (node (node (lf 15503515811) (lf 6494019608349008805910) (lf 15503515811) (lf 15503515811)) (lf 136904298930389) (lf 3424597) (lf 102259413696566)))) (node (node (node (node (lf 1204359) (lf 1144040757645852726) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 828752501724708890) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 123710025195727) (lf 3309935)) (node (node (lf 85771370446980) (lf 1035947768579670106) (lf 85771370446980) (lf 85771370446980)) (node (lf 101167217803412) (lf 909831590682116158) (lf 101167217803412) (lf 101167217803412)) (lf 1958091) (lf 119856096297014)) (node (node (lf 810733704834072708) (lf 1071957875511640072) (lf 810733704834072708) (lf 810733704834072708)) (lf 8338874188302428700867) (lf 16711876792) (lf 14227767350)) (node (node (lf 14966841503) (lf 891813890684928012) (lf 14966841503) (lf 14966841503)) (lf 1835214) (lf 3326247) (lf 17046683760))) (node (node (node (lf 4630618117) (lf 9371981919621785370682) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 972878685319921696) (lf 3154468903) (lf 3154468903)) (lf 15101321377) (lf 3187075)) (node (node (lf 1433759) (lf 104461457227838) (lf 1433759) (lf 1433759)) (node (lf 104466155454634) (lf 8191237178713918963774) (lf 104466155454634) (lf 104466155454634)) (lf 17114718383) (lf 1008922874092453972)) (node (node (lf 87421711769747) (lf 8191327221019652587528) (lf 87421711769747) (lf 87421711769747)) (lf 6912811079) (lf 3260675) (lf 12885491776)) (node (node (lf 1008911880453079196) (lf 6493947549655459119124) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1744981) (lf 3522871) (lf 105557948629036))) (node (node (node (lf 581639) (lf 9372062987713613070400) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 101166076461092) (lf 1450033) (lf 1450033)) (lf 61029942616135) (lf 9328574471)) (node (node (lf 11879456905) (lf 7231799291609604079624) (lf 11879456905) (lf 11879456905)) (node (lf 140200686117051) (lf 972888577166475338) (lf 140200686117051) (lf 140200686117051)) (lf 2023635) (lf 10469572636)) (node (node (lf 15944730714125) (lf 8191020978444014092300) (lf 15944730714125) (lf 15944730714125)) (lf 57729259970569) (lf 3293453) (lf 917576)) (node (node (lf 10773132750418740527108) (lf 891813891221798932) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5973270551) (lf 3227975) (lf 954862082686779444))) (node (node (node (lf 614411) (lf 139646433361992) (lf 614411) (lf 614411)) (node (lf 12148170899) (lf 972868785957175334) (lf 12148170899) (lf 12148170899)) (lf 1108012517094375590) (lf 17046790270)) (node (node (lf 12013756563) (lf 7453232278088559411208) (lf 12013756563) (lf 12013756563)) (lf 106115691323553) (lf 1040503) (lf 16643981356)) (node (node (lf 6375612447) (lf 7305631306099873546252) (lf 6375612447) (lf 6375612447)) (lf 5302214727) (lf 3277083) (lf 14630551642)) (node (node (lf 12416508069) (lf 972878684648833046) (lf 12416508069) (lf 12416508069)) (lf 16644833497) (lf 3359067) (lf 981890277923356726))))) (node (node (node (node (node (lf 286725) (lf 136347495497782) (lf 286725) (lf 286725)) (node (lf 12416589989) (lf 855766399552307222) (lf 12416589989) (lf 12416589989)) (lf 1558295504352788506) (lf 3391845)) (node (node (lf 1155085) (lf 7517012044) (lf 1155085) (lf 1155085)) (node (lf 1387172460461703204) (lf 8781442906086034505770) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 57731273498697) (lf 1116978478823964700)) (node (node (lf 46731190509587) (lf 828755799051681800) (lf 46731190509587) (lf 46731190509587)) (lf 106115221553312) (lf 17114783975) (lf 12080218164)) (node (node (lf 6375596055) (lf 828753600296828940) (lf 6375596055) (lf 6375596055)) (lf 7449862223) (lf 3211553) (lf 126458870415456))) (node (node (node (lf 1335443) (lf 8486367067296275890234) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 828759098794573850) (lf 26941055131685) (lf 26941055131685)) (lf 1144037465621479630) (lf 3457393)) (node (node (lf 647215) (lf 136347495825508) (lf 647215) (lf 647215)) (node (lf 136902151184565) (lf 999906881764573252) (lf 136902151184565) (lf 136902151184565)) (lf 15235375275) (lf 102263910105146)) (node (node (lf 10256632915856606773254) (lf 855758702970912776) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 55531042054213) (lf 1720444884563509310) (lf 917558)) (node (node (lf 10625756967207516225552) (lf 882782499758440460) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1835152) (lf 3522861) (lf 1035913683719208988))) (node (node (node (lf 11074084997) (lf 1116998268757835840) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 972865487422292000) (lf 7449600047) (lf 7449600047)) (lf 1892579) (lf 3441021)) (node (node (lf 1140957193) (lf 828739306377019400) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 8191327250706466537534) (lf 1564735) (lf 1564735)) (lf 202317723713640) (lf 123154631262304)) (node (node (lf 120409073885339) (lf 5903624713299868942348) (lf 120409073885339) (lf 120409073885339)) (lf 126457193447558) (lf 3547567) (lf 12885721152)) (node (node (lf 2885984291) (lf 828750302298767380) (lf 2885984291) (lf 2885984291)) (lf 12544308436063486509076) (lf 3309887) (lf 136347495497772))) (node (node (node (lf 1122313) (lf 1117009263874179144) (lf 1122313) (lf 1122313)) (node (lf 11216124835161333678096) (lf 828759099599880230) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 108203214782563847118798886) (lf 12483387450)) (node (node (lf 1204243) (lf 7305604282303086018568) (lf 1204243) (lf 1204243)) (lf 864796144299262110) (lf 135255098540210) (lf 136349911810076)) (node (node (lf 88521223397525) (lf 6051225687487578062860) (lf 88521223397525) (lf 88521223397525)) (lf 99739700883462732043010058) (lf 3326223) (lf 819276)) (node (node (lf 98967120789636) (lf 5903651740395191353366) (lf 98967120789636) (lf 98967120789636)) (lf 6510288981) (lf 3195211) (lf 8043735278220454035508)))) (node (node (node (node (lf 548899) (lf 1035944469373550646) (lf 548899) (lf 548899)) (node (lf 101166882275492) (lf 6272613645666841002010) (lf 101166882275492) (lf 101166882275492)) (lf 122060489244826) (lf 3539301)) (node (node (lf 80999653353768227677749252) (lf 981901274516242516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740181) (lf 855785096081817648) (lf 101716973740181) (lf 101716973740181)) (lf 66528037642341) (lf 98965375074356)) (node (node (lf 99516339626131) (lf 7305703361494888349704) (lf 99516339626131) (lf 99516339626131)) (lf 13356277955) (lf 1693419988264583272) (lf 126455917625396)) (node (node (lf 12819112095) (lf 7453250294686092181516) (lf 12819112095) (lf 12819112095)) (lf 1958095) (lf 3227941) (lf 917604))) (node (node (node (lf 1089541) (lf 954865381221695546) (lf 1089541) (lf 1089541)) (node (lf 1351106279510458404) (lf 8191210137324945391642) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1144036915530023070) (lf 3506547)) (node (node (lf 1302673) (lf 1144050653250650224) (lf 1302673) (lf 1302673)) (node (lf 1531963) (lf 108864000032838) (lf 1531963) (lf 1531963)) (lf 13503521126143398363182) (lf 136348770959432)) (node (node (lf 10604437638) (lf 882780300735184904) (lf 10604437638) (lf 10604437638)) (lf 14228693186) (lf 140204243271902) (lf 12482838586)) (node (node (lf 123708011454623) (lf 5903633724897170210836) (lf 123708011454623) (lf 123708011454623)) (lf 745555) (lf 3375413) (lf 981883680853491756))) (node (node (node (lf 13221601413) (lf 9150566950839874437184) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 7010528450110397169700) (lf 16040468655) (lf 16040468655)) (lf 1859747) (lf 3359103)) (node (node (lf 3288473609) (lf 5534689829625983565832) (lf 3288473609) (lf 3288473609)) (node (lf 34638576148527) (lf 7969885260326791331908) (lf 34638576148527) (lf 34638576148527)) (lf 974947) (lf 1117019160754192486)) (node (node (lf 8043492070650799079562) (lf 6493920523659648335884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 57729259987013) (lf 3227913) (lf 139650862661696)) (node (node (lf 11476983971) (lf 6272640663966070390804) (lf 11476983971) (lf 11476983971)) (lf 118761551708356) (lf 3522881) (lf 7517012012))) (node (node (node (lf 1188989884648439812) (lf 126450683117640) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1466419) (lf 891813892429758502) (lf 1466419) (lf 1466419)) (lf 135805726941383) (lf 14630871130)) (node (node (lf 10134659219) (lf 828752500516749320) (lf 10134659219) (lf 10134659219)) (lf 1144019321196232862) (lf 958517) (lf 12482723884)) (node (node (lf 87971467575436) (lf 828747003226963980) (lf 87971467575436) (lf 87971467575436)) (lf 14698537163) (lf 3162391) (lf 123159530176596)) (node (node (lf 10847144912193109417990) (lf 8191048005539336503318) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 8120967257) (lf 3342667) (lf 1035926877858742324)))) (node (node (node (node (lf 1335429) (lf 136347495727158) (lf 1335429) (lf 1335429)) (node (lf 101166882259080) (lf 7305631313796454940698) (lf 101166882259080) (lf 101166882259080)) (lf 6510338139) (lf 3342697)) (node (node (lf 702640716170477700) (lf 9150621005030519259220) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101167217918100) (lf 855780693203468336) (lf 101167217918100) (lf 101167217918100)) (lf 13282196226605860044900) (lf 1116991672963498036)) (node (node (lf 117108525670533) (lf 891813890416492552) (lf 117108525670533) (lf 117108525670533)) (lf 13624729795) (lf 16712122584) (lf 12482723894)) (node (node (lf 14966579355) (lf 792710507210866700) (lf 14966579355) (lf 14966579355)) (lf 14966972615) (lf 3227943) (lf 136354877866086))) (node (node (node (lf 4630585349) (lf 1116994970223149114) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 855785095008075808) (lf 3288719399) (lf 3288719399)) (lf 1585320401457315872) (lf 3449251)) (node (node (lf 1433739) (lf 765696606900404250) (lf 1433739) (lf 1433739)) (node (lf 1414162721943142426) (lf 130854232637544) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 16040911055) (lf 126453166161996)) (node (node (lf 85232590831888008332066826) (lf 891787499989942280) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 116561454579844) (lf 3187075) (lf 12483166266)) (node (node (lf 123708011454609) (lf 6051225691885624573972) (lf 123708011454609) (lf 123708011454609)) (lf 14698569923) (lf 3522869) (lf 864793387331960876))) (node (node (node (lf 73735) (lf 9150620994035402981440) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 8781415881189735350308) (lf 12819226791) (lf 12819226791)) (lf 13134604253569890156580) (lf 3473791)) (node (node (lf 11879456909) (lf 6124994647185017716744) (lf 11879456909) (lf 11879456909)) (node (lf 96114251527134608588390430) (lf 8191327255104513048646) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 811059) (lf 10469343260)) (node (node (lf 1286173) (lf 7305577262904345001996) (lf 1286173) (lf 1286173)) (lf 57729259986953) (lf 3195149) (lf 15033172040)) (node (node (lf 8338730055520019054755) (lf 7010555462912068419604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 118761551593620) (lf 3342661) (lf 837768491569725492))) (node (node (node (lf 106507) (lf 126451354222664) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 101166210678822) (lf 3959873587) (lf 3959873587)) (lf 1108016365720846534) (lf 15436177510)) (node (node (lf 10403111059) (lf 828753600028393480) (lf 10403111059) (lf 10403111059)) (lf 175926223028256) (lf 991351) (lf 14630469676)) (node (node (lf 2214846491) (lf 6272613637970259607564) (lf 2214846491) (lf 2214846491)) (lf 182524098199564) (lf 3162395) (lf 136353669906516)) (node (node (lf 15503581351) (lf 855785094336987158) (lf 15503581351) (lf 15503581351)) (lf 136354476007636) (lf 3490133) (lf 102261292744758)))) (node (node (node (node (lf 1597575) (lf 136347495825462) (lf 1597575) (lf 1597575)) (node (lf 10994466657705893576714) (lf 6272640667264605274138) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 140202833862875) (lf 3342703)) (node (node (lf 253969) (lf 9150621008329054142554) (lf 253969) (lf 253969)) (node (lf 34638307581975) (lf 972881985465417790) (lf 34638307581975) (lf 34638307581975)) (lf 1958059) (lf 123154631229494)) (node (node (lf 954848892909928580) (lf 7231979435594699227144) (lf 954848892909928580) (lf 954848892909928580)) (lf 1613893) (lf 3113076) (lf 14630469686)) (node (node (lf 1318945) (lf 101164465848332) (lf 1318945) (lf 1318945)) (lf 15034073232) (lf 3162411) (lf 9150449837458353291292))) (node (node (node (lf 2483200005) (lf 1116994970223247418) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 101165808025632) (lf 4228243499) (lf 4228243499)) (lf 15101272225) (lf 3219847)) (node (node (lf 1695903) (lf 5460866824533992112136) (lf 1695903) (lf 1695903)) (node (lf 104466155454618) (lf 882809987549134910) (lf 104466155454618) (lf 104466155454618)) (lf 140203773452495) (lf 1117009265149542484)) (node (node (lf 102815008792731) (lf 972852293282758664) (lf 102815008792731) (lf 102815008792731)) (lf 98531217785703672605851654) (lf 3318163) (lf 12885524544)) (node (node (lf 8265006124671624773776) (lf 828747003763834900) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 48933972254741) (lf 3359035) (lf 981890277923356716))) (node (node (node (lf 1122439) (lf 126450682921032) (lf 1122439) (lf 1122439)) (node (lf 62126769446957) (lf 7969849213937586257956) (lf 62126769446957) (lf 62126769446957)) (lf 61029942616103) (lf 10470121500)) (node (node (lf 1187977) (lf 7453160220494521352200) (lf 1187977) (lf 1187977)) (node (lf 140200686117039) (lf 999917871512141912) (lf 140200686117039) (lf 140200686117039)) (lf 2023603) (lf 116558702215196)) (node (node (lf 18143888187405) (lf 666609717644263436) (lf 18143888187405) (lf 18143888187405)) (lf 57730333745161) (lf 3162383) (lf 16643981384)) (node (node (lf 10773348923200854310916) (lf 101165002719252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 6376022039) (lf 3293511) (lf 98962757976116))) (node (node (node (lf 1155211) (lf 1144050653250650184) (lf 1155211) (lf 1155211)) (node (lf 12550824099) (lf 7010555475006696325162) (lf 12550824099) (lf 12550824099)) (lf 1108016365720617126) (lf 810733704162213916)) (node (node (lf 14161240211) (lf 7969741112153366380552) (lf 14161240211) (lf 14161240211)) (lf 106115288670369) (lf 8523800631) (lf 17046683692)) (node (node (lf 2080595991) (lf 6272631652368769122316) (lf 2080595991) (lf 2080595991)) (lf 6375989323) (lf 3326235) (lf 126458467762266)) (node (node (lf 11208532105) (lf 101165136936982) (lf 11208532105) (lf 11208532105)) (lf 136354476007636) (lf 3318163) (lf 105559827677238))))) (node (node (node (node (node (lf 548869) (lf 139646433034294) (lf 548869) (lf 548869)) (node (lf 11879620745) (lf 972859989864153110) (lf 11879620745) (lf 11879620745)) (lf 122610245066907) (lf 3424613)) (node (node (lf 24740957921293) (lf 136347495727180) (lf 24740957921293) (lf 24740957921293)) (node (lf 1387172460461703188) (lf 882806693443436586) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 66528037642343) (lf 5100634123)) (node (node (lf 46731190509573) (lf 7305676339897124077576) (lf 46731190509573) (lf 46731190509573)) (lf 4765294659) (lf 139654621749478) (lf 116560312827956)) (node (node (lf 6375858207) (lf 6494019602851450667020) (lf 6375858207) (lf 6375858207)) (lf 1695947) (lf 3244321) (lf 136354475212896))) (node (node (node (lf 1597587) (lf 9150449853951027707962) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 855785094605422618) (lf 26941055131661) (lf 26941055131661)) (lf 1008928926708908190) (lf 3482023)) (node (node (lf 81605370723245044590002182) (lf 139646433362020) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711622837) (lf 1071964475802632260) (lf 16711622837) (lf 16711622837)) (lf 130857051963562) (lf 1035930178205564986)) (node (node (lf 86871553228934) (lf 7305793433487435923464) (lf 86871553228934) (lf 86871553228934)) (lf 55531042086981) (lf 140204310388927) (lf 16643981366)) (node (node (lf 10625756967207516209168) (lf 891789699013197836) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 1728595) (lf 3178801) (lf 1116978477548830748))) (node (node (node (lf 13221568645) (lf 8043735284817523802176) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 6272640672762163413028) (lf 11879702699) (lf 11879702699)) (lf 15504007363) (lf 3473789)) (node (node (lf 2214731789) (lf 7305541231908302716936) (lf 2214731789) (lf 2214731789)) (node (lf 35738356244535) (lf 972881980096708670) (lf 35738356244535) (lf 35738356244535)) (lf 1657386792662138928) (lf 126453166162020)) (node (node (lf 120409073901723) (lf 6051198665889813790732) (lf 120409073901723) (lf 120409073901723)) (lf 126457663250566) (lf 3383707) (lf 126456722931776)) (node (node (lf 2886000675) (lf 7010483405318030360596) (lf 2886000675) (lf 2886000675)) (lf 119311307530389) (lf 3350935) (lf 116553870311468))) (node (node (node (lf 1188959098322862084) (lf 1008926169741606984) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12953460911) (lf 8781442903887011250214) (lf 12953460911) (lf 12953460911)) (lf 131407143526599) (lf 1138760)) (node (node (lf 1543675923) (lf 8191047997842755108872) (lf 1543675923) (lf 1543675923)) (lf 1144019871287689390) (lf 991349) (lf 139648446742556)) (node (node (lf 86322065875085) (lf 6125012663782550487052) (lf 86322065875085) (lf 86322065875085)) (lf 12175202411205714526218) (lf 3195157) (lf 917580)) (node (node (lf 1368103) (lf 6272586621870053474326) (lf 1368103) (lf 1368103)) (lf 5973385289) (lf 3244363) (lf 981883682330198068)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119854284357686) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768164659336) (lf 6493974574551758274586) (lf 96768164659336) (lf 96768164659336)) (lf 122060489179290) (lf 3359079)) (node (node (lf 81000833945388945089052676) (lf 9150566961834990714964) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517816152213) (lf 972878686393663536) (lf 99517816152213) (lf 99517816152213)) (lf 62129454227529) (lf 98965375221812)) (node (node (lf 117108525670547) (lf 792708308187611144) (lf 117108525670547) (lf 117108525670547)) (lf 13624713411) (lf 1693419988264583256) (lf 12080513076)) (node (node (lf 14966595743) (lf 765688909446594572) (lf 14966595743) (lf 14966595743)) (lf 13893198023) (lf 3309861) (lf 16643981412))) (node (node (node (lf 872488965) (lf 8043735281518988918842) (lf 872488965) (lf 872488965)) (node (lf 1351104630041640972) (lf 891797395594592282) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1843297) (lf 3252619)) (node (node (lf 1433745) (lf 666609718516678668) (lf 1433745) (lf 1433745)) (node (lf 34638576050203) (lf 1071965575314260038) (lf 34638576050203) (lf 34638576050203)) (lf 110621361578709332299202606) (lf 116557561364556)) (node (node (lf 1269787) (lf 7453376393276635529224) (lf 1269787) (lf 1269787)) (lf 116561454579844) (lf 140204243271870) (lf 12482871354)) (node (node (lf 106113677893777) (lf 6272568606372032331796) (lf 106113677893777) (lf 106113677893777)) (lf 14698586323) (lf 3391797) (lf 102258474139692))) (node (node (node (lf 11074183301) (lf 105560633278528) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 7305676355290286866468) (lf 11745452199) (lf 11745452199)) (lf 57731139018789) (lf 3383707)) (node (node (lf 3288604689) (lf 828743704423596040) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705591) (lf 891820485338775620) (lf 69823216705591) (lf 69823216705591)) (lf 974931) (lf 1144040758518464614)) (node (node (lf 8043618172539944263818) (lf 828743704692031500) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 40136939708425) (lf 3260681) (lf 622664)) (node (node (lf 12013854883) (lf 828753600833699860) (lf 12013854883) (lf 12013854883)) (lf 118761551708308) (lf 3547567) (lf 136347495727148))) (node (node (node (lf 1188989885118226438) (lf 7517012040) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3691421747) (lf 909828290939273254) (lf 3691421747) (lf 3691421747)) (lf 135805726941351) (lf 15033524320)) (node (node (lf 10403094675) (lf 7305649318299359805448) (lf 10403094675) (lf 10403094675)) (lf 1581121) (lf 2023543) (lf 12885426220)) (node (node (lf 86321998758028) (lf 7010456379322219577356) (lf 86321998758028) (lf 86321998758028)) (lf 14698504387) (lf 3227927) (lf 14227898452)) (node (node (lf 88859811120685952352403462) (lf 6272631657866327261206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8120901705) (lf 3457357) (lf 9150620987438333214772)))) (node (node (node (node (lf 1597573) (lf 139646433263670) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 6272631660065350516762) (lf 1400875) (lf 1400875)) (lf 8523620447) (lf 3244399)) (node (node (lf 79174300680324) (lf 1117009263874408532) (lf 79174300680324) (lf 79174300680324)) (node (lf 828761849185206420) (lf 972874283515314224) (lf 828761849185206420) (lf 828761849185206420)) (lf 13282160193960349040712) (lf 9328754742)) (node (node (lf 117110136348821) (lf 972878683709308936) (lf 117110136348821) (lf 117110136348821)) (lf 14161600707) (lf 16712122552) (lf 12885426230)) (node (node (lf 12819095703) (lf 855785093665898508) (lf 12819095703) (lf 12819095703)) (lf 16040714439) (lf 3260711) (lf 139653412798566))) (node (node (node (lf 1409392645) (lf 1144016568390025274) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 882806692772347936) (lf 4228259887) (lf 4228259887)) (lf 15101321433) (lf 3473785)) (node (node (lf 1695883) (lf 101166210785318) (lf 1695883) (lf 1695883)) (node (lf 105015911276699) (lf 7305793463174249873470) (lf 105015911276699) (lf 105015911276699)) (lf 16040911023) (lf 136348770959436)) (node (node (lf 85232590957989897477251082) (lf 8191264170624869285896) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 14228693124) (lf 3195139) (lf 136351925076026)) (node (node (lf 864779649745649808) (lf 6125012668180596998164) (lf 864779649745649808) (lf 864779649745649808)) (lf 14698569875) (lf 3408183) (lf 102259413696556))) (node (node (node (lf 188423) (lf 9371981922920320254016) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 7010555471708161441828) (lf 16040452263) (lf 16040452263)) (lf 13134604255219358924836) (lf 3539327)) (node (node (lf 1187981) (lf 6272568599774962565128) (lf 1187981) (lf 1187981)) (node (lf 106115691405487) (lf 972886378143219782) (lf 106115691405487) (lf 106115691405487)) (lf 13651122103079349665842) (lf 10469425180)) (node (node (lf 18143888236565) (lf 7453151215494289850380) (lf 18143888236565) (lf 18143888236565)) (lf 57730333745221) (lf 3244301) (lf 819272)) (node (node (lf 1351717) (lf 855785094202769428) (lf 1351717) (lf 1351717)) (lf 6376071239) (lf 3162439) (lf 864790089333997620))) (node (node (node (lf 221195) (lf 1117019159478976584) (lf 221195) (lf 221195)) (node (lf 12550840499) (lf 1071957877524906022) (lf 12550840499) (lf 12550840499)) (lf 1108016365720846502) (lf 1138800)) (node (node (lf 12013723795) (lf 7010510420318724866056) (lf 12013723795) (lf 12013723795)) (lf 106115691389105) (lf 8121147447) (lf 819244)) (node (node (lf 2214846487) (lf 828750301761896460) (lf 2214846487) (lf 2214846487)) (lf 182524098150412) (lf 3195163) (lf 139652204838996)) (node (node (lf 1035923583015338118) (lf 882806692101259286) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15034163412) (lf 3539285) (lf 1035930175722176566)))) (node (node (node (node (lf 1204363) (lf 1144050653250650166) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 828753601236353050) (lf 12550791339) (lf 12550791339)) (lf 123710025195679) (lf 3375473)) (node (node (lf 385041) (lf 1117012562409291866) (lf 385041) (lf 385041)) (node (lf 11437512784544503578662) (lf 104465953521726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1663147) (lf 126452897726518)) (node (node (lf 954862087519248530) (lf 7305766411889671651336) (lf 954862087519248530) (lf 954862087519248530)) (lf 55530505150531) (lf 2089087) (lf 15033172022)) (node (node (lf 53330676293661) (lf 7231979437793722482700) (lf 53330676293661) (lf 53330676293661)) (lf 1687696) (lf 3195179) (lf 1116978477548503068))) (node (node (node (lf 4630683653) (lf 9372062984415078187066) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 855771897110446112) (lf 7449468971) (lf 7449468971)) (lf 123709958062240) (lf 3375485)) (node (node (lf 1695919) (lf 5534653800828964536328) (lf 1695919) (lf 1695919)) (node (lf 104466155389082) (lf 7969885257028256448574) (lf 104466155389082) (lf 104466155389082)) (lf 140203773452463) (lf 1144030862913814612)) (node (node (lf 120407194837147) (lf 999873891047030792) (lf 120407194837147) (lf 120407194837147)) (lf 127007486173379) (lf 3416479) (lf 116561118134336)) (node (node (lf 1008911880453079184) (lf 7010456383720266088468) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 12544308436063486623812) (lf 3440955) (lf 1116998268757737516))) (node (node (node (lf 1237127) (lf 136347495530568) (lf 1237127) (lf 1237127)) (node (lf 62126769446929) (lf 855774096133701668) (lf 62126769446929) (lf 62126769446929)) (lf 57731273252903) (lf 1138732)) (node (node (lf 11879587985) (lf 7969669054559328321544) (lf 11879587985) (lf 11879587985)) (node (lf 140200686117023) (lf 1071975465952804952) (lf 140200686117023) (lf 140200686117023)) (lf 1859795) (lf 10469802012)) (node (node (lf 1279039888305635340) (lf 8781316788803793485836) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 12101532535098123534404) (lf 3211535) (lf 17046683720)) (node (node (lf 88255274414894044026257412) (lf 855765300040679444) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 6375923735) (lf 3342663) (lf 1035926877187407924))) (node (node (node (lf 1269899) (lf 1035944469373550668) (lf 1269899) (lf 1269899)) (node (lf 12550824083) (lf 7305703380186586021930) (lf 12550824083) (lf 12550824083)) (lf 9076870067985174806694) (lf 85771235541020)) (node (node (lf 7748434236364146507923) (lf 8191102041038283653128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115624272048) (lf 7986798647) (lf 12080037940)) (node (node (lf 4228112411) (lf 7010501415318493364236) (lf 4228112411) (lf 4228112411)) (lf 7449731147) (lf 3473693) (lf 14630649946)) (node (node (lf 12416589991) (lf 7305766419586253045782) (lf 12416589991) (lf 12416589991)) (lf 1794139) (lf 3408225) (lf 1035933474257109046))))))
set_option maxRecDepth 524288 in
private def p18219 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17322e0c5cf0b8116d62e785b48b4b173c2d245818b9e16022fcc6010bf117d630085f48be318042f845e18c0217822f7c6270bdd182631386088c1f193c30745c78b8e187230ac5c70c2917562e385d48bfb17f430d46138bfa184a2c7c5fd0b1d162630c85888a6f18f429b45d18c7a17422c5c63d0b151476325851c8c5b192428e453b8c8e147226bc62d09ad003e29d800e8a6f14dc0074067819601540334bdb855e05fc11e82d096a301645a84b6181d6015c5b04b2789da2c9a599c08116652c060318b00960f0384583437181060dc204dc07d01352bc60308af083ef01840fb42238102088a57cc08115f1026603e80988253017c0944aeb80fe2baa0a6c07f0299052e03f814a82a301fc0a8434580c60d121a3c063068d2f66281851496330c5458c4b99808e2c2a571c06115c516762ce821c80cf2e640334bd783162d6602f8b5897ab112c0154bd381da04ae02f812a8b47189c2d1409580fa02525e8c237019e0bc4130412d80be062c0964b0f88762c3a038c04100ba03440384bcf80922f3606b809780fa025a5e5c05500cd2f260c7843903712f1e21c81ba8693018c1a44bc5831e10b25e1c439031e10aa5e0c0e1073d17162fe85c4977f136c29845ed8b8e17b22bac63b0ae92ef603a80c9045600e40464bbb81ce04925dcc18b01812c0e0238b0283d701640f54bb781c60e240604bb581c62ece1c580c09763099c0604baf84960bb25d6c2f103412eae06b81709753175c2a44b6586160da2053cb65014d2d4611d8b50974f038c5a94ba58bb2179631e85e496a7020412380c08f83018412480c08aa30a742a847b5819a0dec29c45658aca029a29cc35500aa14e22aec55d014d1ec63da87c1059e1ec2321cb5303d518ae321862b09ad2e8e1868ba187960cba58bc04f162d166602a859896db15342d5406f80aa01ba2ccc03300cd15ce06582350aa115b602a803506b601a2132c2f104c9154602a85510bfa16640f4800b000a15b22a8c0550aa215cc5b64b6596ca07b22d0c5fd0b412e7e0768b9d80be066409445d38c5e174a5cdc0ed024d177e2e385de8abf157c0534b5d855e029c5ae813297332e0c0d0421b855e086a5cbc3ad082a100a5cac079043513c627384f0812701f406a809297271434320c51d0c66190c3204b3f89da2cfa278c4f10a19158e2b180a6964f09c4143459d8b3a2c9c1304b9183660c0a5c7c271050b13b41424b8d83260bb25c5c48315ed2e2613a82cf0565159e2b3863d0a951f2e20c87ca96df0e34060453596de0c120cbc0d10a69049e02f8197024d2cfe1388b3e970f18ec2ce4b85838e11840f745958c5e16525c1c5870a9b18bc2a645a78b4e099259fc285167e0aca2dec64f0b7916a6070843d037d167e05e82ec84c7167c2d4826295f7010c58545558c7a1552314c4d70a3a2bec3144b818a8e14925a2c4e716892dfe576860296fb2c7422940938096024a5bac07900b2071c5ba821d0b262d9e31e859e96cb2d9c2ca45db83660c122c8c05916e914f60ba8159014e023c2ae863b0aa514d603e8041012501ae2c885990a6a14f42a485dd00d515862b080a68a73029c2ae85610a6a14e42a485db00d72d940354b7b814e0cf42b08b798c5e176a5bbc5990bfa17725bac1c703d52dce0cb8b7180be04b25b7c18d05d92db6033800302492dae04682610aaa16a631e85a896d3020c1c380c08adf18bc2b74b678c5e15825b2c00706792d8e0338b4f814e2d3c2a4457b8c3215ea5b0c17d02492d7e31d85908aef18f42bb45d78c76175a5aec5770c7a157a5adc5830345053e03f814e96b303b4093456d824a019c2b6863b0a912d5e2c2863d0acd2d5629e859896a71664053853d0ac52d460e381e8969f18ec2ae46258caa131c2a1c5430c492d3627885230c62142a577c5470a4516ee1f786f082a701fc0a942e989e22bba173c2e901760b9a2a2c5450b752cfe59f85bc96972d0c2194b498a022d1e1548516968b151c27885248c9b18cc2d7c6430b5d151e32685470c7f18fc28e4b438a7e17fa2f9c4fd0a4915062f985410c8b191428e4b418c9a2cfe32785ac96370a1c2d8c51d163616c259ec2f50b9214fe29f86410a39143e273850e96770aa428c4b398c6a17ca59bc5010a5d17ee32785fa966b18d42d84b3384a2088a1d2c3f30a290e6e1cd80b107492cc627e82cb053d2cbe27583e707520efa596c013004e0cba595c2db057910a618a84289653098c2c88b278c76169a2e1c63b0b852c9605880bd03710d0603183408ae318642b84b2384ee0a4a590c0b7017200aa58fc4e908ae2c7628e8607163718d43224b1980c60e3c1a04b178522046a58ac0630a2a140c1a44b1387320302588c0f307712c3e1c58b0d831e109a585c0d90383017403841bb838202b40dd4b098a021462583c43b160b0e2c1d1442981060e3c1b843438712018c1868342884b10a405e84249607017406e807096030e241a04aff8a3a0bcc32086430b912bf628e85fb15f7193c31f4af9839a088a57bc4e70a1a114c57ac6330c0b190c3024af38a3a168c313864695e311c45714aef8a1a148c318c63115db193c3264aeb81fa0532574c4e709ee143a573c3b1076600aa572c25d09950ac613a82c705612b8e0e6824f03ed0d7e1f5835e95c30974116450b89ce142a1afc33b06bd) (ReplayFast.packedGroup 6 0x252c11589aa935b26b44dac9af0cd926ae4d589d313960a740fd89cc92d725a44f38a2114460a741158a1d03f6285a4b2c011004219f64b581e51415074e15182a90cf2139c0e9867d0d06076452341d3803e0044151811b00fa008403f897503a626d44dd866103ca19c40ec896483a70a8c00f8011023625d405a80b300fa0abc0e982ed05ee28244dc89c2941304c433649bb844e08a40ae8a0f040a28224dac07d00fe250c1138229137608144da4a57989e14724b3c07d00fe259c4bc49d180fa02044c3815b13a1264e11482251325291e2d88b8e938702dc0598083010201fc208840f09be10ac253852b060525ae03e807f045208944b5497f92fe089c52b49b9810601fc20e840e92eb02044dc897502b2056c4e14975937201f4040894b02ae25d2513c1b302d9286652689ef053a291a1d5c3ab078126c603e807f020205ba4d7c08300fe27924d5c9af13560be44d849ad8cba1984084866a935726ac4a08159135926be4d782af135517de2da85f6942701f403f816c941701f4040807f12ca285c1138a1893cb0ebc208496792ce0a744d589e502ba25824dbc131144d259e03e807f141626dc0ae8966916b14ec2a184c4856b020403f82b5116a16f2506c53b0c1211424dcc07d010201fc4b48a0d02ba26e24e3c37b1845132629d8543099125e603e807f12df25bc0e9c1d3138e056c4bc496f92de284a201cafd080532061388b1a968b104c1678b4498ff0b1c59e4c6b803e02cc0944c2b89d60fc463545418a820efa4dfc4e7185525be4df815d12dd074e0ab815912a107460e881d309c931f603d837d0ab9061e12081870ac131ee27c852298f3037c63bc18d018131d606f818f018131ce1cb834698e3091c0e5822285f7063412582fb05c9011602281c090eb1244246887490df121c245848310dd31be246845715ea1432636cc61018201fc1604c6b8c822ba2634c25d15fd319e1b884a698cb013c0904c6388e207da099c17d01d604ca5bbc03f16ed318604082510181159e1ac83bd00d2159c0854c5f81f6054a5cac053005507160e282291729087611981c5044a087262ec38308b60cf21c7c19101ea04a218ac38f0629316e0c982b904a20b9262cc2b9166515fe04583770afe058262bc2c5042e0aea62acbfd0609183e22084528c07183c3014c538552146a091c0ef0295047e0918013023d314612882ea862b0c541a44c4f8b020582626c4eb189715041e04c4989d61504597433789da14ea196c32d002e0cda265c53b0a86132a623c26f188b16d41424c43875e0f3a620c277058130fe1d783d2854309bc16582a08b7f16fc59a8b26987b06cc1804c3b828a103261cc3af081530de26d840a986b06c40d580c09867045c14c4c3187d23092617c5810a3930b627a848d185719042854c2980f601d41ba4c278be213a43164c258c82143a294c529057910161d58404971b094415c8b8c8aff17bc2bf4a2d80f60dfc2ae49ed809a02524f5c9eb02fa30924f5c9ed13d6061451649ed830605fc0c389ec984b06040bf8a0298470c2c1aa8ba89843063c0708bb2983f00d4066835b00d10b4611b82f10ac617141684c1d806a0d3c5d4c33d175201a260dc0fb04ee052a033c2f102f2019a0a7c14b029e03f42054263844a07141314c19817e0e7a5eac04d012d11362268bd4982f0ffc2134c15871610aa233c46708da139218cc319062e13925aec079047a2d72609c155012930460c682e4981f035404b4c0d887606fa605c24b04d52ee602f8bb89813010c0e04be7818a2f9a603c23f0ac130160cd82e49807012404a4c01855e05fc0994bff831a06da16cc2d901812ff6125819b17692fee0cd8b1297f3047409180f105252fde013834097eb068c04785550b092fce017815900cd2fa61cc8be897e308d422e84c309592c4e12c8b1297df0e541a34bed8ad2155a5c1cb8303452fae186839506812fa62958bb697cf00bc5e54bdd87122f725f2c0af015a0b925f1c2850b5e1724179400f8ae2003a5f0c38907392f7e208842c8b7b16f431f4bdd861a0d025ddc02906612ca611a845d09862ca40f54b5b8aba2d6a5dbc25909812e1608681e100552dde1de810a96eb012404b4b6596ca0b925b5c5b10509190e06b864296cb096429647b584b2193e1cb80c084c708cc131821c8c9714ac12c82ea8c6b012404d459d844e08cc03c8635000a1672324c079044a07142ce46478a9a2f2a188c31306221392321c04b012d18f6070839c8c772ddc19e459d8466167231ac07516d518be02c8642814f0164053453d818e14f2313c07b0f6901ae02d806a843701e410d4265846e099230ec07b16c9186e02d8b848c3305dc5dd461180c62eda2b9c1770ae5181e11d8b7480db0154036406980aa01a222ac4e908a904ce03b813283d301640f4409180ea024210ec079043904d603b8134827301dc09c433d80b60cf2046c07501190d9e03d8366826f01dc09b41ef80b207ba0f6c05903d9049602b812486cb01ec1b2408f80ea023a143c4ed050d0a262768288878b13ac1e243c389d60f0a1e0c4eb07810da603d83688a1b139c286451189ce14421dfc4eb077d115e274845688a313a4228445389d2114a300c6350c2116e631a85b88bc718d4303458d8c5e16322b4c62f0ad1157631d855c8b9f18ec2f145cd8b9e)) (q (ReplayFast.packedGroup 6 0x25ea4e1c4810c1d26fe12b8c62937b0b2c2f9464b8336192a4ddc277057503f60ca80fc936b093c57c422f95e608ba4d8c46100d51a1e0a2840e8bdf051420684e305810dd61cc825301810cde1ba8687185217bc19b46b389ba0aea349c4f5137d1a1e359868700f201d40ec822f0b4a1a46276851c86eb1a44349807b00ea309c1ba49ad8a062d1a4d5c4e108f5267e13b82bc8d6308945e8406b8d6201aa0f7c1c703dd20c624684871061264e19384048ecf1d9c193877290df123c2448493114521b6240848f091a21da203c87110de21b207ec0fd080d034602e80d1162526461d7840c931b06540914449889200aa4c5c2c105d926260e481f688cb12ac29186530b72180414f84d508c9186627984410c3118a613786288c33186428643d188c20f424bfc15d12fd25e601b8978930f10dc60b498388120532493c177019600c4493497f845602324bec1770196249a323c6470b0d25ee0ae80c7011d15a62b4857892f305745fa497589b60f3a35bc037018e1ada4b0c961122925c614e8572924f2e0c5e5464d8a922f2a048c22b0121118e255846286970d2c48a835915410d2e1a9834b12250a1e286864d050d23ae1a88357124d0d764758acd06ba2b3a475c35911d525ae1a7835506a62b4249ac1c70c5d24c611d81c48b2308ec2c840b9817202ac1cf492d926a0d2c4964929926224a41a6893c92d30b9448f46398c722c9a4b0c919069a244a475c35b15ad14f603b853c8da717942c9447d8482154223cc47d09b211e2368c35315591ade0ae86b68d8b1b1450a815b12f51b160ae815712e11a5e0e186968d7f2e941b246bd8c661aee2d782848d73076422b46b7811e2fb408546b1801a00145d443bf87520efa357c26f17c51a8e1838c1c8d3b09d43074657859617cc17985cd0cad1a6e16d83028d33128c25284748d2f08d4317406b80d607aa346c1c307a3090c0f5401d802e0074011802915ce0f42342c39706911a0e22284a68d0302f405881be8cff12d433ec44508e919ae074815b0269101e20381528cd3100409c4429881210a20f7c23b03dd198e07c81288cc3059c091465b8e161b7c084876e8c3318cc30284508bf3140428a45f18a0a14b22c0c16d16ea05aa21ac5f10c151016045853b0bde0dda1f8c27b02220a621f0c4ed148d0e8647a8a6b069e29b215ac5e30c4509d6622860c83a71414259852e801f003c332415f86c6145a007c66304ea003c32f82cd0cba074c0af813100fe01f44b6808b0cd1057e0e9815f059a0d8c28c83f305690d8e05b80b50106020426c85030a02258a15ac01f002204743368c6b016a02cc041807f1372103c17684390cf9003e13a82cd0cc6003c0e9868b0d0a01f403f86b701160d8c15a86c286c71b2435b80b5016601f40118011135e26e435e833505da1b4c19382cf133d0ad6098896c84eb02dc05483a08433140428b416182ea2fca0afc0b5004207dc083c5030a2d04165a18434801f074c635808300fe139c32f83f10cc209d433f869d056a1a64007869b1372103c20886a308260e9c26d84df09ea0fa4475863f0a7e17e4576863307c21484285833908b612a423a86a0801f1a6432d84e700fa01cc040807f0262147431f85810bf6101434b808b06c625a44b0816102be08640838105001e186215ac9af0d3604c403e807f12da022c34b42758cbe0fc463581d30cc21a0413a84e700fa01fc33581310a3a0ad44b689e90b82089c11482b3144a286c14e81f9143d19ae4da866a8d0313dc273853f0c66143434184e70c7e2bb427b848d09061b42335c65f07e2074c33086810d1a1ac435d86c500fa008c008808b0cd51a3632f83f103a61984340808300fa01fc34686af011625b409886b91372103c5a286be92cf2bb429146818d1a1a02337c32708a119ae19a83271331135e26b85f5077d1986166866e87e30fc4335865d09ce01f403f816f0202045c28e85b5164e1982335c663185619aa287c4e718490fc627383f10a1e1a6431f89af0bf61a6c4b2c131172d258e26084a68a1f13dc273853f0c660fb428743f187e2240e273853f0c6613d428746d1810602043658445094e12a425986d1059e148a475c4e70c59230e4e289bd02b2253a0e9c1d30cbd1a3627b84e7186118e62da86390a1d19f64ba8979055e259a2d3c26f050d12be03e807f02dd074e0e98664859b01f403f8a2683a70aa433c8c6b00fa020403f82a303a6284c17e82f90cfa12bc166896a895f139c34689b119010b361518a1305fa0be433e80b5010601f403980810042169c25782cd118608ac4b1829d1305230e4f9829d14c10b360fb8203059912be03e808114fa08ac4c442cd88b205fc16682cf11d626344b18987131e230c02b8627019a262c2388991098612ba475c459045600e44f9890315062a0402b80c5138e29fc2388a85145a12bc2a4849300d112be1bf84af0bfa158a2d3c2a314260bf417c867d05de02d4041807d010200844b28a4d143227bc4be8a51149605fc16681f70406015c0648a5308b223ac3138a4f08e229542618a2d0b4d2596008802103c919f603e801100422594157899303ca25fa0e9c2a318d6004401081d305fa0be432e89ab0cfa007c008811b00fa04c415789ad12a2089c4ea49ab85f20bf4331801f0022046c03e808100fe25ac09889d1135a) (ReplayFast.packedGroup 6 0x33fe0cc8b708c9325344a38649129533f6013833099f7011c0e04cf98086048267bcb71025602b467ac01303811a4622e868d0b36185424b45fd8b6a1a42256c5fd0959134620e840c899b106c1c3840a84eb1344266827489a313442864cf380a607923e1c7c30df50ad626282b508a133c657383cc96ff0dbc2054303857e0c0c0c48cda93cf279c5bf89c299df014c6454ccb88c211745564135806203a40ab80cb026a332c034496b81d205d409a4431886205ec4b545678062159a676c0dd19d710dc5824ce994e20a7454e4ce789ea18e261dc4dd09b605142948c3a8c770e0c0e1863a99cb04242d342b384e20aca671ca6d07be29ca670c8f508c224524bfc03712fd03460cd80d081230324048462989da18a2168c17905a118ee230863b07a1337e2cb854f179600140f54cdd8a0214b412c89d0897f141425f852e99b703845b74c7984ba31e435c4cd983ae115a66bc1b519a5335617f8c75849a31d2669c2df05ba0302668c2dd0a5e09345c84ad580fe020c208492986ba24a249dcadd15aa0d5449d4ccf89b6137407f4ccd961605c2665c5770a953326059842a998f11bc2724cc5836605c238ac2c90e29330e06e821299830ebc1d9815290b706240a9481f903e216a65fc02b02822e1265dc17102da043465d4cbd844a0bca65dc07f0055287650e82229917020c6454cb983360af23d7c2cb05921eba16cc14305b132de1238222988702b46214cb584ee0a5264cc19302a5322e187802a96eb02fc1114a9789c6138464c483f815a322a2b9ca45127a2a5c503857314f504ee09d816b031603fa150c4fd0541207e41f82c7103d200609f840c8ff31fe440043ed87da2dd2659c0f909c932c6086802a995f09e413d802a995701345e64ca784ae07da0dfccab037d200641382cf10012a3e653874a94772a7454782f114751ce6163873898930f946244cad8a0e13923fcc2cb05921fe2329c5b90ca503c607880f309c932ae0c7816a99530b244f342d9876e103216bc2d705b1329e1f4873e8f870fa41f787c2994b0fa41f7875099471dd41f3875c9943120c24687ec993f06ac0b28bec993b02bc05682ea993702bc12582551929326618d827c992f1fc424787e2992b084c022820c915712144554c9399060a4a648c4e9185932261938c88991f032c1bd86a2991b0a941804c8b816210b22a3c2cb0a8e279a644c32510bd321e210853298af315c179410589d2041213ac27508a5321626f8449876211ea223c44708912e962098ba4990707840f1802a99030bac12c825508f131ee151829492cf173c2a9422d842e08b22fbc5f70785187e4b3861e98f3183430285cd0c420bcc61484c698df13a4634460b93a2314421345e18bc2182a631c3e5077d2ea61628c68968326f45a08a4e95cb13a429f43eb8a7e17fc31084c5095229841f58ba88b97097457285cb05e5314659b839913a1193e031864e8c1f121430749e5828a2792627c2a70431312e024812098930fac3a84c4587ce1d522e5c5430b95310e05e839c986303e40954c2b84ba30aa617c2a5043130ae2648aff185312a41628b36984f105c5a54a7f8bfe29fa278c4e709e1132612e84c898470c846244c1d802a00940904c1788260b144e84bf389ba145a5f6c2c118a20af25f1c25d098d2f4612382ba9753104c2194ba5895214b2069c16b02de034c04b432f802a00a41974b97808e083a406c4f709e62032232c4fd08c92e3e1f58702971706340b54b85857a0afc040827c970701fc04082be96eb0fbc3aa427d84fa09fc0154a47948e274a5b5c2db060106fe0b5816f01a606fa5abc427073214ba57bc10b16ae068a4e9c2db0a611446249851084db09b4142447b88f611dc35dc39706811ace0ec8b1e8a4318fc27c84ab15da1482319c9d30d65134657b863309aa1aea13ac4d104e92d760b2814c963713b458d4af583b22b32285caf50a152d161d783cd18862d0e187805106612cbe1d78053009e0f4a589c2cb15fd2bf616586ae8bfb17f42ee4af9864e1502579c4dd09c211d2567c3df12b52b3613784ed16d51ace16d86b28c27184c2ee43c5878a182a290c4170a412a161f185f8950311042798b8a94ff105c2194a7d83ae0a22513c4eb144d150627585408d7b076435e8ae894c314042964a558096026a528c1d9149f09bc1424a4d89b61032117c08b045d292e0258094878b17d41e24149876e05242064a4789ba2caa513c3a918950efe19383be8d671acc29846bd84de1af23f0c48d09221f82512c4fb08322e02511c0bd05d52886077811a943b00940a94a1b89fa0b2c2914a19804e005c0904a17827a05b250ac5f50c1511fe282847e941f064407a814c93a70b6c4e94163985e058a505c44109022832504c1f7042127ce1fb851a8dcf042437349ef9622139236cc1090db127a61928b2e93cf12ac63d45b183120302278c53f0c6613c2144c5b1051127561928c6e93a7128c29949d18a0214c20dec18903791a76240869c939b078c5c2417f82fe2d7230cc4830c3125fe067897e92f3031c4bc446389f2118a0c3c059030d25ae06581a28b3b03242ce40d180fa0342048c03901210d764b5835c8cd306043344875890621d24e5c24b18f1086e11e821a84cb033c13249c586f6187230dc23f0c350ba627382e8930706544c1497b806e))) (q (q (ReplayFast.packedGroup 6 0x2e644ae894912be254c367808912b20d5c33c86908113257c367895d1292117436b894701121a342cd8615087a125428483fa8d9f257426186128d23251c044869086930d6c1a4830d12a51b2e58580170d751b26005845f08ba25543da895e8d8f10bc0d246c5825203dc65942f785ee192a333c3df0ccd1b0e03788bc8d83066c29584a317bd1afe4a781fb128d1ad633c89468d53017406d80c0847708d411d894d174e252a353c38d0a5610dc21545bf86222e520c2c45f12b906060c281810b7e250217ec2fd129d184e4a6820b129d125e22d895301120d3462e8613092d1a8603c89348d13252c62d89428d072fec33ec00b12b919e6104894e8cd72dc44a046699632255a2a8c5511281199e09489408c2f07ec4a7417382e62dc22dfc38f12850ace2df82b283bb077446145eb8ffe20ec163881a8bd3205c42982c7106d0b2616487fd059e208a164c2cb05921fd22ecc7ff05960b243fb45a98f621ebc3d982c70f7116861b187390e99163e4c4821486c70d8c394457d8ff2207a2bdc0cb03410b0e161877689631bcc36a81090dd1051e0a3899e86c71c5438b42c38dce1c4a10dc34f148103ee07d814a82b303746044021822e12ba005c00b0ce2123433b4019935e006403e8023003e0044010811d19760482005c00b016e008c1a0400f8cbe003a005c00b02b219e20e2c2a7020d046e04180810d05002e00586790236284c0e2821b06c6145210dc0b30b51046e0e280b3015206dc08d41c5816a02cc040807f168e19f426e85011315046e008801f023601f403f865d038a0d5433341c58d8a1b22005c1370015057e05a80b3001e0b920adc4dd13550566153815e826f004405481c08113251c22789528017002c16181370112117c367815908be1a8427e86c709d2020c040807f094e137c2708ad505821b043538419059e2e020acc0b5016e1302044c0b5016e130405a802103ee020c47d837b00fa230403f88e3010223cc02d80b31202116c25384e10d121ad44c58159011602240bf88f6826f02d401081f70106020428f813702b623cc47d890106f60c2c22d823f09621b1c30b8b790d96123c19e4137826e056e22f867482b301fc47180b3003e03ac0ac4137803e02cc05a802103ee04dc0acc12911a904de05a802103ee020c47d830b06f601fc471808111e602dc05980eb02fa0f7c47f852b11ee0abc1ed88fd086e109c1ff81390afa17b41b44073816e02d4041808112c5002e3238159026e01cc00582c3016a02cc008802119020bb432f89ad0b1e07941ef88f082b3191c00580b50166020c040807f0822138c4c5407388b20b0c041807d004600440398c6b117e237409b83ff135e056419a88da82b30c2c1bd834d06e61afc19e41378c8e1aa2043c159034501ce63584590586020c03e8023002201fc46988bf11c22374200838103020c2c03983650bce17a45bc857b067a19ac1eb834d119a237c5d088da80e7020c46e807d117e008c00883730662236a005c6470586016c041807d00e6020403f867918d6231c36189eb02b6234c45f88d711c22374200838106160da411e8401055e17ac2f485ed0b4215ec2b28669026e021c005821a82b7041c63588c708b201f400f808100fe0f7c46488e712120abc11e88d90bb22d9c2bb81c5026623c40aa815b162e234246cc083126e0c2c1bd802300220cf41a683311255231e36188d907be248a361c5030d8610dc28a46c3816e332233ecb83001d197e040807f1881191e282844514cd0b0e361865f0c8e0b0c282867d0a56231a161c64705862b54354c0b7016610b2161c0b50166020403f84db09c619f4161852b13150b0e03f88e50102241c48f82c30d51191e03f88e50106191a463c07f11ca020448380190046004448f8b850d530abc354465f8a06145c0408907135a0a9c46381ff03f6243447782250cbd231e22c8081120e004401088f90b22164c5b388c703ca23ba463c081120e071c03f88e500fa231c05a80b3045224c410d82ad12d11b0e33a8671090a199a323c40f0c8e1b0a650c029004e0a023f5c4111a02102a3f4cb1d13851b5e06c804489ab1bfc38d81090dad121e65087e9090e1faa21ac40916190dde1bb843508ad0a1626a82849a2306cc21f4d0f8eb612343ab4d0d8e2207643c74cd589021e3a577c4fd059e2bba628ca7513fa0a7454f418f831e06245234b3785b631444e88b3719aa2daa63ac4b3088a31d265cc25b041931d62828476977713a458e4b6d85b60bfa4c6c411131a102a57bc1d904e9299e2598474942300545dd4a0d873231d24f0c1951971209611f823b0466299a13fc2c1051a09fc090469596da1662345c0e702ee2bda221c05107990c7e27584ed0e0d0776412868b0d290246115800d000e164c2aa858b01220774221831f141903ce07780f30819215e040825319b520960ae86948fff215c41282cf0ffd26c61c189b09393031403449c187120d1a4b6c32308a124ce070843e8d9325544e4815913811a564bb815712d91a2e0ad8a108b1f1b2434581d90d29156e2c7855a925f008c198408d805e02320e8c1d10445191e4998401125d069e32381a6936727844d949e3805e25f24f0c9e307be27825b6cb6d04c1342e198802702353426071839e9a0f02b405e839e9a0b052c681c02700260cc2680c1950295) (ReplayFast.packedGroup 6 0x250c00d837907020dec4ad895708120dc200dc1c7129203fc4ad86f312aa177c4a08d0707b6256400d86a702fa253405f84370e2a0934123842712be252c23081ef0da60e5a00dc6f312aa177c4a083db12b203fc4ad80e51286006c00f80a702ee060c4a28951184210e405780bf17862c3416e81430379029e0e38949014e25443798955030a071c4a480e51286125c01286a118b2252a053c6f312aa177c4a081c712920a740f6895f0272061424b81c7014e25220f6c1ed038e25243798955092e118405386f312aa071c4a48461095203fc4ad80e51286006c00f8d0700f201ec339894b12ae0e4420480c1107e129423f41ed838e252407f895b01ca250c37989551a0e02fc0f6807900f6252c4ab82530812257c21684a508c211fc33941ed838e25242ef894100ae125c2b0859503da257c1298b51129507b63798955092e11840f641c781fe256c0e3824f129601e424b8249129a1a9c2ef894100ae09544a881830aca17b41cb855d0b0602fc68382d5128a0bc40c186c7084d0e5e07289430de625541ff8409138a255a16ac1c7049e252c03c84970492253435385df1282015c12a8951030615942f680bf01fe256c07289430de625541ed895908720b44586895707fe2712168c3910869071e07f895b02fa03944a186f312aa177c4a08057092e006c00f8d0718420e2c4a280c102ee0f6c4ac8437084e10244ab807b0aba1524373895c82fb006c00f8d0701862eca09cc07900f61afc4a540e581ca14e44af801b003e341c126813901c6030209cc53912be177c4a086f302722552072c53912be177c4a086f312aa039409cc399159d03fe37989550bbe0f7c4a040e58de625542ef89411a0e04bc29c895f129a039409c80ff12920a744a88acf003e006c01380130a560bb413e86c1058104e64a6813912a214e44af85df12821bcc2ee413981ca1a9c29c895f01fe25242ef894102fa01dc379895500ae125c00d801f1a0e04e42af856305a217942e283df07b6252c4ad8959072e0304251895706160da41ff883f084e147c21c82d505e2251209cc5df1282006c00f8d0706f2030406e80e1117a25c44a240e58d4e14e44af80ff1292177c4a0817d0de6255424b80e51a0e02fc12c825312a2252c14e82af038e0b4409c838107fe256c25d842c8a7303fc4a485df128205f43798955092e11841c185390aee253435386d5053a1ce44a845778a7202fc379895501fe25242ef894102fa039468382470496252c4a882af053a0f7c1ed861b12b625642c98577130e04e229cc5390de625541c180ff1292177c4a0817d00ee015c24b856316aa1a344a6861d07a2185445e468d8bbe250407f8949129e1bcc4aa838302fa125c03b80570ac62d5423082050d1a251a36ac6f312aa0e0c2ef894102fa125c03b80ff1292118405345398de625542ef89410036007c68380c301820e2c56740ff804a03fc29c86a7129a1a1612481f68a7303fc34285df128205f403b86f312aa125c36a895f129e080c4ae88bd08b614e236ac0ff004a329a342c6f312aa00941c18ca712bd03fe09785df0de603fc097868504aa1b542ef894102fa01dc379895500ae125c00d801f1a0e0e344ae80c10dce15242ae83810dd214ac4ad46d58de6177c36a80fe8d0b1a144ae42d18de625542ef894100ee05f4072849707b625641ef895b00ae158c2e2855f0aee30041578bdb02aa0b441778bc712891a1609786f30bbe006c00f8d0701fe095c3a683790182038407180dd0d0a25123a6c5df0de604bc07f82570daa11642ef894102fa01dc3798955092e253c1018539117903fe6678af308ea137c07f4739849609444a6894b0d4e1a8224ac49512911c562ef89410036007c6838bfd01c625443e0829d12911bce1c48bf68af319344a441c78af216540e381e9853a07a230ec6a708c21a5c35a45c79a0e171c4ae439786f20e5c1cc839312aa256c4ab84010c391b5600d801f1a0e030c5b745df9a0e2dc2235c46b08e6139224bc0250462177c36a895f03ee125c4a080f701f211a224bc2310daa257c01285df03ee12d4259849712aa1ba668383df12b60f6c215843712b11b9e06e88bd06aa01ba24bc5df092e1b544af4497804e125a36ac5df04721a42234c469198d1b0629586c1076e10b22efc949003608ee121895f1a0e0e3411d459b849a2dba19ec0cb00d1001e2cd8b5f0bbe152419e800700d91b3e58c89548d970d1c4aa46c98a9201ba35fc4a312ad1a9e06780cd128a022445e469587060dfc33489548d2319344a64685929a19ae45e895105e208dc0658617128e00cc34a822512962bc4571895508b2128c4e389568c9b07fc4a7462f8c5e18562ae80050c99171e031800b0182318411882550496252c4a4894d038e1b240f5859b0b8e2fc22eec95507be0f6c4ad895903361a9a24bc4710d09049e11880610016125c22c8ae303ee252c0128233129a049c4a083df01c62fec4ad4497813e271c01986be860f254c18384968113022424ac203129d02260448691092a2564676895b1732254c044894912ba002c02e845f069a0c1c1c0833d0bba2d542c8894b04a618544a0818b19b5185624a895919da2b3a24ac95d092a2554044800b01b2017430a80bb07b619aa30ac38d18422ee430a46918d96255230ac94107b2256a24ac6cb0113)) (q (ReplayFast.packedGroup 6 0xf4c14c831d19b1017e248845680bb137463d403382322cbc002401f8312287465a80ef16b9006e12c8c76801b0d8c2d082cb059e1caa004c009150608a452c40098456089c5294007849a09aa001c40710ea21b443c40018002000c4a4800712a208dc34840078006252432680031292017445e8001129a08e4119800712be252c4aa895d15c6049c237869912ad000e0008003015608ea003c0010466252c11c895f046a2bc44a4400180060384000800712ae002436740078bbe250402e837f06fa001a004c5df1282000c02e838307020384003c95f003e256a002c277053100060308007000225240028009129a000c061805d117a01545b1802d006a00cc00d8952800b01e403b894b1286073462c4001800e177c4a080030186017445e8055115e003417780010a92153c02f8589128a05dc2bd855d00ee295a000c0030186017445e8bcb00c20004002405f85f2253a006c0070bbe2504001805f001a0012030c0030bbe2504006c1770019001600180c30162017445e80550aba15845b185490b2a001403781eb06761164365405f80f201dc344400981c6000a003c5df1282000c061805d117a25440c180a50d22000c061805d117a177c4a08951030602942ef894112a2060c02e88bd00aa000c06180070aba1524004895300be00b4019801b928e072400180af015602a402e88bd003607dc22c802b19160c344ab89550c4e257202fc5df128225440c1805d117a015400180c3000e2d8a004c05d117a00d402f400792a2177c4a080010012001c4a3805f0a922d7c0f486171291017e00180c300ba2f2c45e400780062544003800d81c22512003c05d117a01dc4a1807b12ae00042ef89410306000c061801b1a0e0bc4033859902aa15242a7814b1306170c2c482ad12b6069420b82d28007017c006895500c6000c0038949046a017445e86a700aa341c1c4806112ba002c0608253129601e403585610d42153422c8c1f0686254a035c061001a255403183891a0e257400580c104b203944a84061800e341c001895f00c225444a4823500ba22f4353801b02520272030c00d12aa0e242e3805f801a255402f895f06fe19a202fc05f12b6000c0038949046a1a9c02e88bd0bbe02744a8800d12aa018c341405f8006001c4a482350d4e017445e85df013a2544006895500c6341c1c2837d12be255c12c8b68801b006c683805f014604a4006405f80ba22f400186a7000e252411a818500d62572006c003000e252411a805d117a1a9c4a0800d08b2017c4af895d00d6189c1c0895712b6007c21d83db05a225640b78bc880bf017445e8003000e25244a082350d4e26c41a983df12b233ac4ad400d8006001c4a4823500ba22f43538055001a257c23083830ce618ba006c003000e252411a805d117a1a9c4ae845f06aa189c4ab84a3129616445af86c8800f001c127894b04ae257c00186a712ba130c30b8263128d001e0308d0716d2255c006800712a900360308d0707120032003c0611a0e001c4ad838b001b19f4060400780c22574001805d117a341c00580c1071a257c22d82390302189a001c94d12ba15e4001800b1a0e117422f895f12aa0934327400380ba22f4001805f00c2018c4a08007129225541aa80890d3e0a744a8894f040a251c01980690a920034092895e8113253c001808900c6018423c895500be2504092c2f7159d022602e88bd00c2252402f800712a2090404e4003824a257c005805d117a341c0448143129211e409c8b530182252c001824b00f216444a8859516be1524037805d117a0d6c4a98beb0d2a061c4ad41438016017445e801b1a0e1f040b9895503f2251c0a18129000d05ce124800b1a0e1842044c0890af1050e02e88bd0066006c68389c712ae0e44333895a811304944af800b00ba22f4683824302722d4c060894b000616445af8549011225541c1806a8113017445e8349011104e6121800b00ba22f468380bf06f204e4035861112a901ae1aa806a8273017445e85df000d04960058d07014d0226361805d8c2619e44ae813912be002c02e80dd1a0e04941c480c1128e12544ae84c304621a9c044894508ba070c0f58b290b2a08942d5894b04ca09444a8413992ba002c02e80dd1a0e04941c480c10d4e096c044894504a609644a882f10cf21922092c0dd12ba002c044894500ba341c4aa81250272257c1c680c104ae094c12c8949129625442c885950b561ac435a413992aa2574261867916060c1a092c0dd12ba002c02e8d0708be116c4a4895f04ae2dba050c31707a500365af85d707a2003462e409d9282060c2a840079282002c353894d1a0e0194001861112aa032c4a280c3000e303456740078d4e253406582fd1289000e45e86a7129a02841268249048e257c4a4894b08ba1644001895506aa001a001c8bd0bbe2504353894d049225241258951053a09344af845d048e252c2c88b5f0a92165c2b8809d024a000c036835b17ba254a07fc17b18f903960c181731281029e071859a803f02e400f40a588fa252200fc67d1a0e007c1268bb4803f251445e894d003e2524052866b12b902964a288bd003e25241bc8d070a5610ac21b895917d211c41ed8954803f028405180a51a0e25c44a8864b05de007c21781a517d2162422c8cde803f14ac1bc842a8037009c379895501ca) (ReplayFast.packedGroup 6 0x12bc2868673198205aa0d5c1d90f8904e61df80610c6e04e42988533000631cc26d82ab15662ab41ef89fd16e22f4c1c781ab07a632ac0b446379a0e018431b46b58ce62eac06046378556326c17244d983262e2a030c757077e045c01084d900c2107421184530a1b0f3c1e9843902e205ac0268cfd02a501861df81390a6214cc00184ef0952018430486050c6e1884286884110f22f8c3e244d9877e13642118021022e0b940578453079e0f4c21c8bd502e113661df8021022e114c1e98d0314222ccc365852d09ba136461986b5094d1b2e2938d07024d1b0615486c08c93192436d41b9804a0a620a3c2db16ae274a00fc2db0546007c5b68b6b028e09a40dc46c997061b1e13486b08ccf344433384210d8702bc1cf46679a22108c33345e1803e125620e85e0803f0b6c4cf849505462db45b58267003d15e606a8098817302e42bc452b817214aa1bac0b906e9154605c8550899702e4265418181720602229c0b908a509f605c827c8d8302e459b42e981720ba214ec0b90539111e05c844682c702e40b146bf81722da22dfc0b90b7d1ad605c8cee814f02e4053401b8172006a358c0b917611abe05c8cf08d4f02e442b46a18172334a34fc0b919ad0c0e05c83028d3302e465f469581722a5a348c0b919150b5e05c82d68d1b02e465746898172320a341c0b918c119f605c8c6c8cf302e44e54673817230d2337c0b9139919ae05c8bfa8cd302e45fe466781722ed2060c0b9018100ae05c802a8cc702e457343bf877e1d42324c1090e050efe1df86490eb9193e52888048c9b21e44208c690f89060e13b8505030605f4323464987d213d411d8c248c67240c4384617986e180a207c6f104ba185c3138718829f053c20746318172029c2ed43bf950a1d5c11d864516720efc3a7462f883a09cc12384db0999189e16386ae8c3f12342cd461d8972298230dc865191221c21dbc0b9076e2dfc01544a1883a137c26c840b0942180a2f7c687093e17ba30bc70303b21d5a30ac44d09c9184e28083f304e5113605c844c84e702e420e89b904e6180e20e852c8bff02e464945ed81720784641844b099517a65f18ae50c4117864e984db0c66102a2efc41d087d177625985f08baf216c0b845c78172044c658449781c61f02121c243092d170e2e182948b43168414c45c5822e170c6194253864a1104129436387520d8a24ac2770929170e27183ce8b7b045c1e945b1874a0fcc4ba45a189c60f4a158c2c7197a0ac2285c50b1405166e27a81c68b331274299459799d227ea2cac1170b270f4c27182948b23110419d84510c06118a2c5c50b140115ee220848108a115e627183b704420b022bbc4e9141515c61d78aea83030b6c5c181808acf30a4179456595662ab41ef89fc8ac720f4247882a8aa301fc2d845398a5a0bb229bc4e909d62242295cae707a5142e28583df07b22afa285cac107b62b1226bc05b07062dea195c3bd007e0caa265c4e5076f0edc1da802a84e714c4139843e898b02b4057841d05ca14ca25ec3e90ee50dd6040837481f7064c15b80fa894b217443f83251105125e06289b0892b0b6c15d448b95d218c450d447f956a332c53a445788960dbc253436d86da115a23ec6e302121c3a230c71b07d21c9a13ec2e704fa2fb222bc41b081d0fb61f6875c88a7138c1d883b3190630ca1e2c327078a19ba21ac3d707b227fa219c0b1017a06da215c485088225b2008c011125d0e660988398884f0634093428789ea0a1a20fc0031561102649981b7087d101e3d1848f0f4d100e249869287471dd437281090e210e662de8b8884831f8464b423d848208f453142c9859217a2043c175010d09ce0708272826b05d409a407581c601d2003c0e3000d0e5e01789c88723055c4b5438181ae27b21b1c4eb09ad0d7e06689c68693329465140a1861a0282183c869082e219a17ec9b504250be62c78212810f031c043408d844e023217bc387073d0ba60c98c60814b136427080a485ab17841af42d38882318c2408a150cdd0b4627484ca859f14fc2ff88b5174a10ca15ac269035e0c12157c3f3079d094e12989e881f303b407c83ce855b198c5ac83ce853b315461e42858262100a119c4ab09f208ca139c38d003509961f98c5284c713a42428441163a25b2129ca1508a1094612b8212849f1074530424792660e7a081c1eb15c60aea048c1d90d3901d61c683a280b3070c02c822b007201d42c980910aaa162c29b8bbd03b609cc0818b1a847713a427588608473005c58042338c3e1312033c4ab00cd08966248c450ed907be0f38cb883ab08840ea41ed80a20f2c596812083d709540fb41e987e6146a0e4c4f7038f139c5c9418185b606044e941bd83b218142d7828508a50696247848d10f9061e1348304830b05dc0d141838a0a108425e852c83030c0417f8a0d0a5d05f618c8340804b0054012811c82e7095460241638226043422341438dc21dc4084870c82731414298412796ca14c2092c0e90acd03960b6804902d502ae077814c814b0c641a240898a2e0a2c2724003800621bc044849109162282044c86f0112229204ec41f1001022643788aa80bf017c248850a80ef1234174406f953e2a241578a2a801300244ca8981044a263a035c8b102c5019e24084410569018e53d829d140d018626e84db022e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a3e1c5843e8ccf1b4448c46618cc2123c44c84191151198644f84191159193e02281c102320a6a31cc999146e0584514463783920a52319cbef18e629822f8c5f1154518be244878a8b3f02fc2cf45fb955e29dc22f8ab48be3245c1a78aa88bd702c41a345c5964a18f22a0c5c505350fa6275853b0c120c9422884d30a810f162408441078909f660d83e880571a6413e802a8bc3141407d84e48bb310742f845d787de1d3a2dec3ef0db508b659189bb03ae08b226cc6d90e7d09f60a084d904f911f623e8772827700842de40f782562dc407b813a8b8f0d1418b83cc8a1314240a340db85b6036a046c0c5011903ee26e80fa8a6f139c29b430397060c0a0d3c0cb034d0bc617887948b8b01445fc4577958624941a78abc81f7138c07d84d08a5719cc0b5444989b61122142c50505090ece27183b307621a2414b4447864a0c8c4164285888e0a12075c1e103c60a44075450d83c6014414d42738a0a09cc20e83f904ee197c01982490292111a27bc3ef0d25109e213853089e70a8c27183b309e30ec42ff44cf83663314077816c890720e42418832897f0a8c0c0404b8096303a229c447049103e607c812a84e714141394405910a1e8420287cc88870aac1094423801a2a72210c5d90bd5103e15582f887db143c26784f709e620344058af910210fa6091829483730fa40f181e103710fa6149829b02261a320dcc5c70d1a0a5209fc279037103ee20e80fb0a61049e066813f083a049a11cc23903810efe2488493114d0eee05781f5192903c6058826a809f03c408e404b8096013c0b843838dbe1d9404586f685e30fa43b842bf8026025a157cc3f1a0a264214ec3af13190a1633184e484930ebc27241c982320722121c443079d09060298b9683a70fa43bb415181de05420e4c111005506fe1f4876e835f0eb420c82848353130c1794187836a061a0d2c419060d00860108452833f00f43af41479a1e13c401e8807028e07220c0c1b3059a0a746884147807a21cc0d2887a822b12d425b80c0821f0e3c4cf406b833e022c03540d59a0614aa01ec75b0e320efc06a81050a0204540a3803d0eae13a4381875504de18fc2fd82a903021cb44b28753075e1c0c58d8101135a0f4c087875882ff0aa40c04147877e01bc082411581aa30bc082410f863a15da00fc5e1003d035606a85f9020b1d6c3ab861f0eb903ae33183ce81ab1cec1df875701aa0fcc1f1803d0eaa067c2748105182e2cf206ac3e30eae05fc075403d807a1b6a02ecc110a6500f606a85f9077e00f402e80d5021e1a6c5b582db1706074c33381a9022a082c607816d027a051c26d84dd0a0a0f3415d83ed00062b8c1a189a915ae127449e8a7b04862b7a0d4c3d502fb05c40268c0e821f074c16d81b3035e06a40878165148e2cac15f84dd06ea14ba087c3cf09b6051a06ac03d00ba0b6c5c186c1007a017416d8b83077e03540be869b02e205b4087811507960f1c09e844d037e137415d83fb093a321c36441bf85b62e0c4e9852f09ca12cc24d8bef0d29035616d8b8302fa1a6c06a8c0f0b022f5408a813d07a61ac426d84b90a5d05f60d983fa80bb00f45a4805c82df113425340db82be1a82066cc9902a6108c29840c38bae05ba02ec39b007a0efc02e81bf09b613bc28282490202043c08a82af083a18bc268813f18720f8c3308387093e0e7c07180030482030c06d80cd0c7205f2061c7a90186075c00442af8366341c157427582a605b2124ccc519560f4a0dfc1b3037e043c08a82750492108c157c153050f2f340b64275883a180c24d8c38849306cc2988bcd193205b2120c82910e2339c3ee405d822e01740dfc2cd19a20904210841d037d09062968d0709721ad20dfc4230a1900f639d875b007a1d5c27481be83a72d144f2406f8a020e9201ec75b007a01bc1f6875719221d720d5c3fb07a901be1df806f07c61d5c27481830e06074c2468af70de1060e08b85c507aa06ac1e7406f80de18cc276818303a71f143228b350c9d060e2768c2c81fb045c65a406f8c6603f4120806e81fb0efc31984e904ee060c61981d719221fa443b403d807a1d5c07e87d70f7607641f0882081fb03f43ad41bf98561bc207ec03d0e5a103c381403d807a0efc08b81d30eae13a41248413037e03f408b83cf07c62d2c3aa42498a02274426c812683a7045c1f982af0b8a0f540d5c3b100a60cc201ec03d0eae05fe3ae848d0eb505f63f987b70d7a1f5201ec03d07da03aa09ccb45187103ae349875c81b7030c13a882b10f221dc138869c819b06ac3f140618422083406d81c0807b18dc01e81d30005015e650817c807b0efc030803d02020a1c31b8139083a108c087815302520454210815505562a7c4fe8a2b00ae1cec07582f1015e12fc0e08bef12322ab41288ab507060eec571824915122a44066817e8777314453a8ccb10050946126825085e310bc0aa8673018228f41788a910d52035448c89e313390a1e00586a50d5a1a3c138828681871f8c54087de80df1a4c3f1403d82720efc01e84db086e0f3a01ec0610c6e0aac037852f097600f2037c07f0102002c03786a4807b18dc2978061077e04e41558cff084610842178155077619cc06080c3007a12cc0014627841a1aa4108403d93ba27f454f8a3d0e761a2c178872d0e061c6401e86268a1b) (ReplayFast.packedGroup 6 0x2a2c54a8227134500661b5801881130a741a540198112146c00c8277001e32d459181e3073602241f9811d01de2fb405d81c5035d022600c8277196a2c8c0f1800f011204e408e84cb066603bc5f680bd06820d242f881048273006465a81110cbe2c8c0f08277073602240f18663079a16fc08081d7001e04e42198bc082730414277831d1a0e2fb40a6812f0272106c684839f193a0b4c1a3c6fb0ed215fc37242d385a6017c51d874485a716ec2eb857f0b79022604483f884fb02ec0d7c2a505f10226044801882df051c4208805059621f2044c39b086e32d4088865f164607840f18277001e341c16940198112003c05980a9036e0b9c202801900fe0034332865d136e19b2044c08904fa0a5426e8519011205bc00782e7035d09f60b784cb01120ccc28d810502de132c0448160835f00341a48a9c82c32c0402540f3957224841ad8ac6811303cc14d829509c613742708089080503ce20181c502de058420181c5001e0f8c0b782e701e609f40d78013002e2fcc2ff41af82022fe404d81d7035e13a45dd83bb0c5a183c26985f507821dc20d7c3830dbe1ccc3c8877b116606ba13ec2c908420d1c5dd844681e705bc012839b086e341c07983b704fa005c20684e30bfd111e220845108560c942238809058e210a201c16f07f10a7624984910f1905be20185c308060e6c007829d02de10cc5e2824682df0e6c201811108ba0f3408c8a11053a10fc41f816e88bb138c278441f800624945618353158d100e1cd83e307e6107c14d859303ae0c740828403069614d2201c4f500be100c3c6441f82221174147800f07360fcc08283c702320f8c22684e509de0034287834b083d1176149811904f204440b780e30429107e34987990f1e1d2c111cc6f0df505be683839f017e088c0b7440580fa01fc006896f0cb90a765a2829c877713a4176848f0a761d9c304845486d703740ef435d815e07da1a3c421090a0b22176c4e916f90b4e1db814c85a328ec2cb8716849f009c12742a5817602b4135414d829a2fb2151c38f17360af211dc48f05a1058611d816084d30d1c5ba845e84cf1e1c3ba878f0f2a1da41698798849f0dbc3f5424b944e1dd2117c9c30f1d07a644e83ab1129036606c88a883bf01140e080430535074619183250f8d061e3e7848f0fa103663d18899106a0e6440a4083880224e2025c92906ba23ac34a400f801e036415281d10106176c0d9829b00963312041c00f0226043406c808303a20fcc19682a5187a176c12582cd0366077c1478c0f02da064c22685170432041c26d8b8d05da117c0c3866f0cfa0dac18d41df854a30f42ed82cd03662c8c1498c0f02da064c62f8baf0c62093a0e8c00f01b20a9404183f708ba165206cc083001e0a8c1fd81b30bb60fe408b859502e214346074039807208ac5de855b03bd020e00784bf0735003e151800e80c7341c055404f958e018c2b9401f89c60ec40e48298801f013c007864f04d20364182400f809e0744286800f07e20a4c591821504f232dc1338269083d003e007804f03a20784041801f0426075c286831d03d213cc049844b061a1a641dd864708e609dc65a84690796129c17f8217060a3164208822f160e1012117c5090f8a21c442f879f09d208ba202c5410b3e139c24984910809167e330893b06a22aaa2a0c667156114d658f878e88e714d417f40838a1a020c1878092803f09a413381f903c2074428681e9009e003c04980270c2211cc13b801f0a0e16fa239c04f03a2099c134800f03c21434049802718e2107e683816e83a3013c20f829305360854108800f09c609e408c826704d2024c0fb859f03a1107e0f085410d32150410981e103c6013c1dd800f09e6024c0e8836b083d0746222831b08d611cc238827703a2129a2a0c1e103c6013c13485410106024c2cfc36b073d1506134826703f207840f181e9009e003c279809308960c6c308845f196e09dc00f8cac83d3013c0f4839a88bf2c64356445d8a2e146c26e83cb05290d2e3cc848f0f1d04fe3e587d281271a3431b404f8546024c09f8293053613742708043009d04fe04982a3040e1b5c182409381260a8c10a813f03ae0cb41a5823b0eb21d6c3f48756883f0e6c0c3839e8697107c04982a3060a10f409f89c1069617c220fc13f13820fdc1128928827f26b429b834907f20a8c09f8187065a0e7c1c485f10a1221c43cf88650f8a264c42f413f81260a8c2e2830481270a8c1338093027e15041498b230536138465b8bf9002e0db450489ad07f20d24494810486db2c6435d84a681270a8c04983f90692107c00781f904ce09a430840938546146c4f9843d01250b5e16b845d08be2aba16bca6d08b629da0b0c75b0eb21d7c25586a881270a8c4f9851709ba0a540f1811d01de32340078269135a0864013859f05ae0db41628345065a024c177869d12c218e41ad81608b3f167c1cf46b187f20d2420f416f873e0e3435f80b702dd05861a78a43145e05844d34611873e341c308838d08f11ab663984a68d531cb438c8aef0ebd043e5b9810e8a4f149c283433380a20cca238c47118e511b623683188d4b031406589768d4324f45228ad715b6323c56844cb804e005c08e43078cbe09dc26541a5834a0c1c20a886a8d3b1d7c3a8875309d6289234cc21303d60bfa34ac35d1259)) (q (ReplayFast.packedGroup 6 0x29422f402180320a44107800f01c63064135401180320044101820904160a9c0078159000a01c45818445004211241e94021820a0b9c1fc800d06922b1c54989a114ba0a7411581868023003c00c82a7002203640c183e30736008407584af009e0c740aa842f088a043c1738105009a075c0f181fb0516071423c84e5096e12d4277852b0ce601141c78089037d0136087801101b2060c1cd80eb095e013c14c83f109ba09e4061804d086e0eda026c445095e005c026847b02e207d44da867306da19fa087c01900220e6c07584af009e00140f181fb038a11e425b84b50ce6190c0b840eb8022045c06cc32d009d02a60718c0b17a209aa027c01102760064153800f009e043c0078019054e004409d804f05220a341fc816100960c5c19f846b1a12083a027c5370a1204f2008c0eb07020e6c027814700320a9c007816f01b20b9c2be811b17ba0044271827b02b62bcc1e781ff136a10dc24d87eb01510046075839b009e006406c811b17ba003c15381470afa0b9c0b78381031610dc14c81e103c608140fd84791a06127400883b7015302a408e411b888a003c148828d023204441e481c503a6139206cc0eb0032003c13b8bdd01b200140fd8479093a01dc15d40d9803209dc153814701d60c7408080d9057a04bc1a340d9801e01da054c407030e15f417380a9114a0364428825d117103ae222804f028e0064153800f01d60b9c082857d03be04fc148828d16022c6401483b108ce11ac2538cb7041d03ae222839b009e0064007865f04ee03cc1ea80eb023607cc0ea40f3886e01dc68382bd057615c424f83d3081602aa027c32d001e013c1738019054e03cc082404f8032071c1538105065a013a0e3c019054e041426580f102c30fe40b0414780320a9c27a8147053a071a0c5c18b03f60a620efc44507a6136c1d8847b03f61682087c04f05ce03ce00683f9069203ca027c019054e003c002820503f60fe41a4810f00960e2403b8bc10112013a0e9c1df03a6083a0efc44503e626d42378691094d074e0038478838b0c34198416f82de21e4438884118de1f120c5c3cf09b63212061c14d009a030a0b3c3fb030504fe2bb813f123a0d5455b413f86b60d3448f413983160ab208dc1190d5d03c62658332816b0ecc1e940a989d212442b1848f115a20741cc889e810313dc2be405f81ba0be2022c2c900be15f2011c11b018500660118277196a0064151800f0736327c217804502b2059c03bcc9d08360e7a022c019004632d40868b2303c6197c22681b9008a09dc00780fd058a0aec10f807702b2127c196851705f2136c13585eb063501de011801901fa01143584073891e12143c94023801e011400c80f10526075c0068023038a06e2011c01901e20a5408b8293065a0784022844b04d20b4c007801901e20a541cd8023052601140ac81e3021a146c13e815303bd008e00c80f1052a045c086829303c607840eb800f05ce011401181b91642020403e80a9016602d4005807304d6137c09c8ad5085a01dc08e4023821a141c08b82930a6e003c08081e303ae008c2f680770c5a18fc29d85f515da182410a813f05e2270c3cc413f827e270c0f441c58cee19ec33a89e70ce103c600c804509c201cc0dc801703a6071414780f108ae100c63882fc83bf10f414341d38032011427080730372005c08ac279022901de1f6845d05e212f40e984ab00ed0716147814d84f6030c069811b812e02b40a94115842201841ae81de81e3011400780f0808b003c00c811b01fa0714022853706920fe41968115027b05bc3264115835e2a8a022c0190236197c0dc800f073609dc65a8b2303c605340228115062e0cfc235815906d5045664f847903fa2f4c2178155022a04f2022c11b1646078413b80190cbe06e465a80fd038a003c2368421069201120b3c155027b0af40b381f8822b32746408097142d011625484f503ae0fe40a38115193a192c022893b06be0eec1df411587f20aec15e8165027a116408a84a301c60564168832d137e0224350414d8236006400780fd038a0534481435f858a12a45a6879b0eee27543c8413f944e225a08ec11d027e2b2208dc01902360a5408b81c5001e0d241fc842283f3244451a89f513c6265a08dc27b04f2138c00c800f025607e40dc80b3016e12bc56a828f085a0d7c05a80a9023626fc135820c86bf002c05a80a900fa020413583c083f30714007845103f2028422341f988a20a6c1cd8019001e056c0fc829b02b607f45798257002e008c13d812b05ce11642178155096a19cc2958171012e0034056815306de06fc48889d715322a3454d803106bd06fe4928a3f140a249c4ef4077897a06fc03b81d288bb05342be442385ce108a228c019001e045c0e28447820a0d241fc82e7001a02245634421828a0ed41b78410883702fc51142d185460af40b282d081e309440ef80f0880b2edc12c8a22880701c46664251815e02c426040f184a2130407882f887830b9c00485a9140a2b0c1ef8ac8877f0efc284887c877f0efc33043bb8cc2124c24888130916213a1b5cd0904250d2e58f88a4844f000c56541af835e089c4484215906a229442888a91952228a108c2150d0a0842169c36f076a0c6a113c321064a221a0d7c323064a22020a6ca8f08c20b2c0e94139859215f45408420823b) (ReplayFast.packedGroup 6 0x14ca004c4bb09720302002c011189e0024008801904ee197c002801f02c6044c0448019001200442828277000a197c00f816309ca043408b83b9003209dc0528008803f003c0758009002214140028021005200cc0128101003211141838049003d00ce0048273003100a600c82770cbe0024019811108a5008600c8277000a008400480110a0a132c05540218012006432f82770022001408c8111050a088401040058012004400c8cb501020012011c48f07d100660088009001e03ca004c009003201dc0118029001232d4075810101fa003c035824b0a6e1f0c3cc825d0a76168c5d4822c8053002400c8029009e03ac026402980120064011800900520164089804f00c60454149406381d6075c627809880b30a5414d81e30299013e0118009001e045c2ca8011052a340c06180b90432059c011c0090032313c00780eb0012008c5918cb50202295400f800900462c8c0f181e10cbe032404980090432008c13b8009196a008410b8b230202075c075800f00c614dc0458003009e016429d834b0f9e168c570406380c6024e004801880c7008c13b80091646078c32f81e10cc632d4088844d09ca024c010800f0736127c03140238012008c00c408b835e186a03bc00904310166316853b0bea182422a84d308820f0c44a404d989e099a011c08b00120864011804d051e04640048114804703ac004829b03ae0474011404d989e03ac026807701d6003c04d81010c6a044408c80590a02036400f409b80ee002414b8c3f075e093c0f1833080ef01dc045c00901d60864026407781160464088800900ee2c2428083c707e6139422680b302be182a03bc0eb00ee00f2045c009052e075c0758219015e1e6404d808a815f075c07580998a6e008e32285e30045022e00480eb0f1e02bc176831d08821b3405a404f8a6e013c42c40238f3208bc3ca400981d60a9c0048023022e022c00840238012008c15380eb0131008e01180090022003c066800501720a62066c0090046004420e82d9095e07840f183b68173107416c84e309ba049a057c78f015e2c7a011c0eb054e0024011809984ce0a9c0b34023854e008c00880eb0115008e00484af004600140f180d302821a240f081d704ee004415380eb0276060c18e830f0b7e0c4c0018099017210e40b880850ed20ddc3c740998572149c2534023801212bc00882a7013207840f1820901a6008c01380d5066a058401e409980120044007829909ba09ec066816b161e109a03bc0770ed1022e1fc8003007a0cb41a481af15a101ae08d885880130a9c0758009009b14dc3cc87690f2a1dd4026878e8013022c0808099001e0a9c0758009003f06ec3a586fb0ed21b9403587868013022c148811902220a3404c800f054e03ac008801f135e128420e80d9076e08840ea800303fe002437d401f8022022c148811902220a3404c82a701d6003c087865f00421134110849f0392198c00f8063820604140318528821f05443cc809b02621e3c0878222815f1e6404dccd50f29022e153800301d60a9c04c800f0f321bec3a587690f1e1b9412e84e901162bfc4ca810f040a001204cca550af2065c04c809b041e02bc00a81f682631efc3ce8845109a209c098808b12e5049e09384d0803f001413b865f003d0476274878e809f21440278848823721445478855108a0f14424410f8e6e0b1c3934105848e02f42044059935e0162081c3cb13820c6a014c41d13720b640dc8029002e0eda079c5050966111423b84b30a0a17740b9852e81e320c424140eb8022240c1f7803c81b3107425083af049e10342f080d91a0e048a06ccc3f055e284419880bb054a07dc12040c9883a05241db40b98b320aea055c44513dd0296225850509660c6423a40899876051405c84e4810307ec63a40778f1e098c3ca4059889a092200fc3f10232007c30a402185820084055404f90aa2114026c3271415012e04e80c08073136c1e9402b85760bac010c2bb03260b02008c39b0042055400c82a70022000c0078283005601c41058209040605640828171000a06c417381c1008e04ec0068a5f157a2a5453c89a30456070c0e8803880570e6c0108019054e0044007804d020a12bc025805903c2078c145804f0056141c1884059820a0014027c2e7001a0d0c20f8cab087a05c2025c021027600641538011020a27041fc804a809b008400c82a7022e04141968021022e006415380110006003c02682e7001a249455e835907f22b1a026c10d0226045c00c828d0522003c32f844d0152083c5718103057609fc014840508360514633402180320a9c0088003001e0a0c0108105009a01c4105820904060014173804f008e0d0c00681c11586297c45d89a3152a29e412881c300b20f44113404f85ce020452f88bb13be268c54a8a79157a00fc11580c9038608d40ed858d0aae16ac4bf8b3d04c101360078019054e0044010804d0736013c0f1804f0516141c1888330809f0c740828003000a0b9c00689df0686107c1c0843d134628fc0ae86e10dca186436f404d80320a9c0828019054e00441cd800f009a09dc4e0804b01e60fe2026c2e71382003409f402182b200641468291054e0044007802103fe18d457180030012041402680f107960d0c5088077020616a420f404d95c6013403b82bb0b5204fa026cae3008b))) (q (q (ReplayFast.packedGroup 6 0x23d4018833d0a9e16242a585d10a922e1c0518379021e0ef4184832906e60d844c2813500fa287c0ca83750182029c531808514ca055410e8a4b1491009e539811701da29bc005837b14da2fac535804103322c040138128808300ec4e78a71077a03b453789f101ce01c40438984803b29c45f5808d14d5002e08b8a71001629cc00e811b14d5007608b8a71011a002e03c8a77001629a40bc811714e229cc0768a6f00f600ec4e7810f003a23d401880cb067a03d42a7823d0b120dd40688195130a287c0ab8125011d007603c8a77001629a408b8a7114e603b4537803b139e043c023801d008208dc11e8a6506ea081c0ca8a49143e03a40ab8b0314ea29ac227830916ee0cac2ea856a803b045c539805b14da29c401d89cf17d62c04535801d077a1aaa020c07914ee002c534817901da29bc03d810f0aba160c06889850082304c0bc80ed14de01ec2ae858316b60184217807514c903460bc803b139e057403081a114ca0bbc0034079801629a40bc8a7301da29bc03d803b139e12a4122807914d603444c28037018e057408e80f517d629b402d830b09ae28b4075858300c2299207ac05501e9047603c8a6b022e29c4539811b97d6047453640f5969e0cf2068c079011f32ac5354079822e29c401d89cf063a0ef403c808f07aa1aaa047c117011d021e1b986b680f3045c538808d01da29bc03d811714e2002c5348179048a01e447a8087008f031c023408781da29bc03d8179048a01e447a83090076273c1de803f0ac2174c1948373008d01e602a835901962d3c043400b822e29c453980ed14de00ec4e7810f03360e2c3418a63001629ac01f83bd0612034447a805506b2032c043854b0a9a17441948373130a01f43358a7700f205d40bb8a1f01ea27c2068c03b139e045c538800b14d60ef453980ed14de043c08d8a7701a219ac4c2807f06e61adc0748a1e823700ec4e7800b14d600fc539819b021e0e2c3418a63022e06740768a6f047e046c334807f00fa287c0b481dd130a19641b9853c823729945388a6b14ea0d5c261875a801729cc0cd810f07161a0c531811714e203b45378beb14da0c2c53a800b06a219ac3348a77104a0b5c5328c5d098612b208bca73086e043c58240a1872a10dc1a08bef0142041c1fa405187be014201cc43d007103d607a8b9c822b0d54089cbdd14d9031621e80c5146503e60878be1160a338a076c387021e0e7a062c42f086e068c0bd8a72810b093412c8a6514d201860678bac80a301844f8404780e2261201dc05114da0e241a0805114da0214023803b062e0f34265408f94e202361ab8a74810f00d419e408597ba29b4028c127008f011c0428a6b00a22e8a042c10f0256302447a8085130a10dc539808714de0df41848373011e02342f3408f86ce29ba046c54d17cd021e58c8046810b043c01d8c02808f04ac21b8a7314da0f7c098403b80762f3c4c24043960623d201dc085143e011c519804311ea00ec535812b010e29c41e5832c810f01fc0628155085e043c5ee8a6d06a60e5c2a5854f0aaa16240d1843102f229cc534838b05d219a4531808d14c902160238085025e05b2023c12b022e10ec21e811b14e5010e01d8a6b021e011a01dc03b018a056447a403b8256043c01d8a71010e27c46048155085e23d421e8a3300860612043c03b14e204ac0aa842f021e03b45ce8a73181223d421e8a3302f6068c021c13b0b0d00ee1f1803b13e2023c04388f501f2010a043ca1f025610bc1ac83970a9e16240438bd71465023e089803b87c600ec0aa812b085e0f6c1ec8a6d14e604540b28a33030a16142aa808f06e610a45374115943e04ac0c0803b02aa10bc45b8115011e155c2a985590ade15d42c48b610266061463f873c822b0dcc08a411797ae27c2021c0ed0086045a09dc54d0ada29d2095c13b02560894538413b82560fda093c12714e104c65e989f08257043c095813117c20e74582838d14e630e409d81590742069453083fa827729cc53683d714e104c60878387073904ae08783cb17c229c4536812787b60f5c4f88b9f14e504761a88a74807300e40d583fc807310f41fb80390a2d046e1ec8a7080c3043c67a812a808f011c030820719290466002811e822f00140904115963229ba089c38f13e104461ad8a74821f03740718212821b097457e4105804e340c61f83708207140c1fc40fd81962d6a079c6490ea102ce059858a805707c40e7802a81df123c24287ec80ef01dc002870a80f301e460340eb867203ac100820705ae296c53a863b156903ae48d845b123103661ff842481ab075c0f740d389fa0a7c32985f2819b016c03d837b0ac103260b8816d01de33e2061c1cb000a079202bc057068102e62768288816b0adc62f40b3886a142a057c6810c7902ae02a805b122902961c684c08137343437d409988fa0b0c255814281272fbc18a8345062e102a045c62f0ead0226274852081030c8c16a842a80ef1fc424087ee809f1294193804e80d7031c5fa4021804a00840a94063942233ca02cc59b09221422027c32310c50136002859b009a1e342498508809b1f84246872515ea1be2025c3cf0486342c1e64049891e094a019ca4d0a5900a616684cd0095008615f8020804b06cc2c040218366133c13a401f86761f6a00cc1090bee3392008c38d0716) (ReplayFast.packedGroup 6 0x286c4de8acd16620e140bd8696800710f40574001883a1774004841d0006003c30989b9002212844e88d0700363374060803d01ae140436282c50c661ad424d840b074e0014000865b08fa12c400c85cb09b21c02000c001003a26ca00cc48f090a03bc027803f112600643d2401d80e60e0a004c003000a006c00780090bbe26e420e82ab003a095c1fc8029187e029c581858e803b00242ef841d003a00a605683f905ee30e200ec00500060aac00d80111372029c00e8cc30181007625d801b80221b0c20e85330006180c26d84d114c20014155840b1372002400881930036003c2ef86270d6a0fe403180608037125c12a805f0d7d004620e8387071a185a007c00f00220ebc08c40118022107424d840a80231074001800f01f6056453086030a66001426d84d10326048c17080a9081d003e0ac841d001e136c2808c3b081602740028003083a126c29984c505ca302c12a8442801f107429880030bde2f94301838d073d00264dc841d001e14c429984db09a206240708008801f03840c6800313721074007801b04b20e4c01482e4801f0634162800f00220954170841d0006298400282ab04261074530800500060aac30184db09a20e3c097840b062a083400e856503ae1e5401c8b3f01e1004620e860309b6134400189b900220302007c0031372037c00782fb031a19e40178603187606da017c18d000610741c980298d0e06da007c0df083a14c429984db049a102c1c9800e802302fc219814500b9003e4dc841d0aa2006c5df84d0800726e420e8011000606b434f81b5018212ec29940038022107424a85df0006003c5308603006614cc26d82df0816052c091810507f1003e20e8003092a003c056849b029d003e008839e800710740018b910a6214cc12680e30051000e0aa85df0022107417789b9085e0b7c06d82dd0d6a038c06e80d7001e07b4034806d14c21764049849f007a000c017890f11961674485402f805e069c10d8a42805f00bc01a89a480db126c034c01101b6177c20e80e30bb630e4010c2a907f1004620e8495017e02c405e838700220e34010814e80cf001401dc0230e161c3c01d848f0e0501861d7840d187e2cbc51040238e26008c036870a8047018438180230e1e1c4c1f9870b00ce1c3403484db079a0c7403a406980c2008c1f980670dfe1c34381870f0e16123c3898b3b0e020b2c11940678a060e92030c70f00c21c42011c39b0e261c1c382870b064e1c3c033870d00d2008c3884075891e1642036c70909d22e3c61340238e16140c381802300e900ee0348711007601b203ac3a50e0d01b603487110a02145438480690e22140427483e3059d01a630f870e807701bc01d40618e06139c03086410a2101861f7870280b703cc19d814280ab0b5c23f405197a630c407b404787ca13ac613404382da03945e640218a720084014c4db0051010603880c8807f1214247881880771c2c381870700470f9c011870e8073121c03b402799c2246a00ec039199617ea005c01d001628cc01d804106820c5c01f804314e610ec0508026807f00fc5358039022223d2021c03b139e00e447a803100da03b4537837d008600fc53583090a92173c1b28419033d010e00e80410682005c01f8a6b01da29bc1b98bcd130901061c4801c807f2f7400e4039801628cc01d803f173200e201fc01d17ba00ec1ea89cf14e229ac1de80ed14de01c44c283730ec1009e538803b079e089200ec00b146604b44f88a6d003a002c519843d01f100761ed8a7080170074535800b02f603b4537803b139e010c0138985082a01d2013c01d00aa29b401380710741009e013803b139e0074535803f001605ec0768a6f00a203342a680408087010c01380ed14de007453583090076273c01f800b06fa05ec02d898500aa29b402880cd008e15342f2836506420106034804111e9016e184837312f6259c1b240559602005c5e64047804e03b4537800b06fa05ec03d805b00a2157a021c03b139e0074535803f001603b45378047143e03a40ab84010086042a023c01d14d6002c0bd80ed14de00ec4e7839b085e01d44c280550196011a02ac03b139e03b4537800b02f60074535839b085e01d44c2806113e201c402a407586e625e202ac42f004e00ec4e7801d14d600fc0768a6f00160df40bd841300f623d402a80fd0ac205542a68a0f00d2102c1d083b5160101861cd842f0076273c00e8a6b007e03b4537800b021e039c345808702aa26141ef8a6d1602005c04a4051818e032c4c2804780e223d2021c5690721009e01388f5021e010411c8a6c808301440054027803a29ac088801d00ca009c04f803b139e29ac01f800b021e01a42a78589008229b41c48b01062e0e7406283d302aa00140794041813e08c40768a6f06fa0ce43518459008200f4052404185ae29d2013c8f514d600ec4e78a71077a0d641ea8750803b007458188f5022a29d200ec01d004e287c03f80410322010c0768a6f00160df40bd803b139e043c02a8031019601a42a4854f0b9e03fc2c48231034603041c48a6d061610541b44041801627c41ef8112804f002c0768a6f0076273c20081350085007601d89cf02aa05741c08984801703b45378a7300160dec536801d17d629aa00eca73022e03b4537800b06f629b41bf8a77003a29c401d89cf004e)) (q (ReplayFast.packedGroup 6 0xb2c050803a80330064053807f002e01cc03180a7003200d400b843d00e600fc19780a8807f0064029807f002e029c01a8021087a021426e815500be10bc01f800d01860aea054c07f00be02740f5817d192900fe48889f5124e28d201ac017000a017c011807f00e6040460e803f0421006603f80a702aa02a44e08017086e10bc055801b123200d400c40ab93ee2a841ef8aa4815310f400b40a7802e01c40398005087a032203fc01700e601fa015c093005607aa03acaa119f62452019cb1917de00ca007c00f00e900f61d883cc800300045ff402f805e00f2001c001000500ae000802a814b000415240a38002106a050c00109b10036000800c813f0e9401e409d8002327204dc51500790266289803c812f140c01e409580021cfa049c00105cd02460008744811f00043a4408d80021d0a045c0010e8d021e0008716810b145c01e407980021bba039c3f3007901be5ec803c80170e3c67f800a80d30d0c2e340618b6200f2028c00500761dcc38d800100121cfa022c219007900b601e810713822ab2000c03d005a314c00083f68083041c01e401b80361e3402c87928037006c045402d807a09941cd40278dd6076439040258f0a105c3cb401f883210543c440178a3600f200ac12f0b5a2bb427d85250826106400b400789da001a008c25d0b9a1694008400f801e10fa008cc5715c1003e3478078801730c40084001807a099400089ad0552001400f842f00c205540d982cd0082176c61e82b51a0e01445d78025065a1b1c0a08b8d008a0de403980ab0016276451b891313ee2a9c5438c4b02ee1a94007400b800a01a40908c651896005401681eb00160064482802711da231411486068033006451c897d13f101a6467801913b5018613289ad0552001400f804d823e00864ee802113b20d0c4ed80691606233a010c07b1382276a00fc021000a021402684d500020b0c4d681430552026423e806f010e0b1425882ff04b6131c31086230c0a16bc300865b00de11042bd8a5108c6018400f4087804200140428087009a26b40a1847d00de0004161809909f2135415481b50a4619542a184c704b611940f38c94810f00840428087055226b400080050586050c27c83050602026423e825b058a148c0378624810f00840428005009900860808cc5010e035c04b80150c8601c40428021007a26b4108402180423442043c03d086e314a041c93f010623a2042c265007901b601e806d0a060e941cd4081800a00e401d406d873600f413280050b620e94277800101021d1c3cb810100461c8c3c985a7059601b2040c05900de1e3203fc3f90206145a00cc34f003101f61a9801880f70d3400c407987fe10b2008c40d002101de208801080eb05140084073817a01ca015c1cd005501ce05b80a680cf2b1c1ed8a0480bf000401e404d809a0e8a01ec04d007901662428018809f0ebc0084049987e0042019c40b0021005e4c8801080270c8400c400f847e017a003c53f0a3a0f842e485c10561000600080070bf20fcc0028a191622047c21b8a610a0214c421e8043001e0162003c5f9000e10f40248170800f004c2fc8501086e298425483f3000a00ec18f800708fa13245a384d8800f17e41f98005063e00ec28084370a62298400384a919ba005c2d38033009e1c5c2648724802f00042fc83f3000a0c7c21b8a6109520f8c00885010b6617d41d5877309922d1c39f4013800a17e41f984b10026075c00083e300220eb405c8c4d0f55004e37b80050bf20fcc25880130a0210dc2988b7314c2001c00c820f08e21be424789b2802717e428084370a6229841c68cdd07e60004002813701ba070406080150026005c17183b90502016624c84e4800f0e3407180db000d012621b80d70c3a0e7a008c0490ec6019c3bc8059003226b43be80110ef5019e02c8c5307e61d8c00c8c230ed501263a0804900cd00e6276803880df122400c404980b201243bd86f503b21dfc086871c80b3016401e4061864a006201cc06100710126024877a80db16b42d78aed0b9206a4291406986aa0062031c32f042100e629f851d0ca200e2030c4e90a7e19442db84f9088218a415083dd1379002627685470011017656d8add080228c2027c2db06061a6c02e86a68073286c4de8385059609bc2e685b50a8a0bcc17a8a4f1662033c0bd804e801300e4004405f80722d6a027c0390d2d01263bf804900be001402787ad04ba08ec3a9404f8ea61e04247804f0dea1d4c192848f18f21e02027c0050fca018c3e4404980be01843a9848f000a012442387d90f7a0c940ec86b90c1a16d452787fa80931e040248501000a013c3f24061909600143f3880f04de314c1f1875300be223419289ad1136110427f8362809f013c0bf882e80931d4c4d680490ef9017e3a9877f0f02017c030877880c709740de85e90b92159a030c48f09d20faa02fc06f0f0101760c7869a80b301643bd404f911209c402c888f135a222c04887c8807f13b453e403d800a00ec04d803d149e1c9a01ec0050bfa00ea01cc005066d00ce01d8b27003900be1ca8b1480530cec00c401d8e5e00643998323000a00ec00e86b30dd9007639a87330037123c00cc757000a00ec37881d9159a1c62004c53f0ca2172432285b905962c4c17a825f001100462428080801f064c05a400984de) (q (ReplayFast.packedGroup 4 0x1b4561801b1592007c1ef800b1409006e6218c148033026c26d8097079e01a4036801a802f024c0398017087e0064036807300c2006e5618bd300cd00660398bdd007a00ba00bc073000610ec09c806901650046136801080030264000401395f600141e48b430096059403b8b0700da0174041807d0025000e001806e80272b4c56c8401145d00060008b71010a025c05d8013014a0be2009ccf70003000400980410042005c00c871e802f001401d801709f60c7c1f1826f003602040458441011a02541d4862b14fd006e00280230075004e0108041000200a400d80130e4a1c8c044871e8037022c04780890119004e00080410036008428f800500760b2c0098a9f004a10640518bb7009e00cc015805480530004010800500761c84011c0910f06105c0094021808a0084014879100b200b2010c04500821e5a00cc0470e35004e13782cb1682195c06a80d2800301fc4e0801700e6001400c803500be0b0c010842f002600dc011805b122a2a64018809d000228e44be810900a100de01a8019002e01cc002805b13f1004e00b8073000a006401a802100b6006400b807300be10bc4fc807100ca2a644cd809d006e000403a8a3902ba05dc36e801300d500d6002801700e600640264021800a005c0398019023e017c01082c309aa) (ReplayFast.packedGroup 3 0x4002831f0076000c04880790a3a0764623808680070004001800b000a0c7c01d8007003a0034004879115ea1ca2004c0090c8a147459a80270021003637b86fd00721baa003c03b07c2009c00480070df9000e005800500761e6c392878d0072023a000c00300020e6c02f8073013e10fc26e800d00862784007400d873601cc00680050095000e00180730735000e001800d079a0f3c1a18012801b136c04f839a80030004005c05f07350006000842f0735000600680170e62024c002878900760064000800b002a040402480d9003e2aec564807b15820e2402b401585660054593400b97ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18219 : (runProg 6 (evenMask 217) (s18219,get4 s18219 0) p18219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h91 h100 h104 h107 h110 h116 h117 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have good : Claims4 f s18219 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5441 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1002 84),Z7261,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2310,Z3763⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5715 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1282 u91 91),Z7637,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2667,Z4084⟩,⟨⟨Z440,Z6817,Z440,Z440⟩,(R (R Z1655 u94 94) u128 128),(R u121 Z3045 121),(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z6957 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1995 7),Z3458,(R (R Z4882 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5509 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),Z7332,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2435,Z3827⟩,⟨⟨(R u7 Z306 7),(R (R Z5854 u114 114) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1364 u28 28),(R Z7741 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u117 Z2757 117),(R Z4352 u91 91)⟩,⟨⟨(R Z490 u76 76),Z6852,(R Z490 u76 76),(R Z490 u76 76)⟩,Z1723,(R (R Z3232 u61 61) u64 64),(R (R (R (R Z4807 u12 12) u76 76) u91 91) u114 114)⟩,⟨⟨(R Z779 u12 12),Z7005,(R Z779 u12 12),(R Z779 u12 12)⟩,(R (R u104 (R Z2080 u102 102) 104) u120 120),Z3524,(R (R Z5044 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5596 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R Z7466 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2509 57),Z3874⟩,⟨⟨(R u71 Z333 71),Z6718,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7779,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2876 u120 120),Z4632⟩,⟨⟨Z631,Z6884,Z631,Z631⟩,(R (R Z1813 u100 100) u107 107),Z3333,(R (R Z4830 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),Z7061,(R Z810 u76 76),(R Z810 u76 76)⟩,(R Z2159 u46 46),Z3596,(R Z5246 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5666 u100 100) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1203 u20 20),Z7567,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2632,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z6761,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,Z1594,(R u121 Z2962 121),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6901,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1873,Z3385,(R (R (R Z4849 u12 12) u76 76) u102 102)⟩,⟨⟨(R u84 Z892 84),(R Z7156 u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u43 Z2210 43),Z3658,(R (R Z5360 u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5454 u91 91) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1010 84),Z7293,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2336,Z3780⟩,⟨⟨Z263,(R Z5762 u114 114),Z263,Z263⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z7650 u28 28) u116 116),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2672,(R Z4236 u86 86)⟩,⟨⟨Z459,Z6826,Z459,Z459⟩,(R u1 Z1666 1),Z3071,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),Z6973,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u104 (R u71 Z2010 71) 104),Z3472,(R (R Z4888 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5526 u100 100) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z7354 u28 28),Z1082,Z1082⟩,(R Z2450 u107 107),Z3833⟩,⟨⟨(R u71 Z318 71),(R Z5862 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1438 84),(R Z7750 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2825,Z4416⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6859,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1734,Z3256,(R (R (R Z4812 u12 12) u76 76) u91 91)⟩,⟨⟨Z787,(R Z7032 u116 116),Z787,Z787⟩,(R u57 (R u43 Z2086 43) 57),Z3546,(R (R Z5196 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R Z7491 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2548 121),Z3878⟩,⟨⟨(R u7 Z337 7),Z6728,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1557,(R Z7794 u116 116),Z1557,Z1557⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z4688 u114 114)⟩,⟨⟨Z644,Z6888,Z644,Z644⟩,(R Z1817 u107 107),Z3351,(R (R (R Z4835 u12 12) u76 76) u120 120)⟩,⟨⟨(R u65 Z840 65),Z7075,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2171,Z3615,(R Z5269 u86 86)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5686 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1225 84),(R Z7588 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2652,(R (R (R Z4008 u12 12) u76 76) u102 102)⟩,⟨⟨(R u1 Z392 1),(R Z6777 u116 116),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1602 u91 91),(R u62 (R u57 Z2970 57) 62),(R (R (R Z4768 u12 12) u76 76) u86 86)⟩,⟨⟨(R Z700 u110 110),Z6920,(R Z700 u110 110),(R Z700 u110 110)⟩,(R Z1897 u53 53),Z3415,(R (R (R Z4857 u12 12) u76 76) u102 102)⟩,⟨⟨(R Z938 u20 20),(R Z7178 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u43 Z2245 43),Z3666,(R Z5403 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5494 u91 91) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z7297 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R Z2346 u110 110) u125 125),Z3787⟩,⟨⟨Z270,(R Z5777 u114 114),Z270,Z270⟩,⟨Z1328,(R (R Z7695 u28 28) u116 116),Z1328,Z1328⟩,Z2680,(R Z4271 u102 102)⟩,⟨⟨Z476,(R Z6839 u28 28),Z476,Z476⟩,(R u65 Z1694 65),(R (R Z3097 u28 28) u64 64),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),Z6981,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2018 71),Z3498,(R (R (R Z4893 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5572 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R Z7393 u116 116),Z1129,Z1129⟩,Z2461,Z3858⟩,⟨⟨(R u71 Z322 71),Z6041,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z7764 u28 28) u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2851 u53 53),(R Z4528 u102 102)⟩,⟨⟨Z609,Z6865,Z609,Z609⟩,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R Z3260 u125 125) u128 128),(R (R Z4819 u12 12) u76 76)⟩,⟨⟨Z799,Z7044,Z799,Z799⟩,(R u121 Z2117 121),Z3566,(R (R Z5209 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5641 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),Z7506,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2581 u54 54),Z3882⟩,⟨⟨(R u71 Z361 71),Z6745,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1574,(R Z7813 u116 116),Z1574,Z1574⟩,(R u57 Z2941 57),(R Z4728 u120 120)⟩,⟨⟨Z650,Z6892,Z650,Z650⟩,Z1826,Z3357,(R (R (R Z4839 u12 12) u76 76) u100 100)⟩,⟨⟨(R u65 Z854 65),Z7107,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2186 u122 122),Z3633,(R (R Z5310 u86 86) u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5696 u100 100) u114 114),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u57 Z1242 57),(R Z7593 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2658,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩,⟨⟨(R u65 Z421 65),Z6803,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1614,(R u57 Z3019 57),(R (R (R (R Z4772 u12 12) u76 76) u86 86) u100 100)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6925,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R Z1919 u102 102),Z3427,(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u84 Z944 84),(R Z7217 u28 28),(R u84 Z944 84),(R u84 Z944 84)⟩,Z2254,Z3677,(R Z5415 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5500 u91 91) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1028,Z7309,Z1028,Z1028⟩,(R u43 Z2413 43),Z3823⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5826 u114 114),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7734 u28 28),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u118 (R u117 Z2746 117) 118),(R Z4332 u91 91)⟩,⟨⟨Z486,(R (R Z6846 u28 28) u116 116),Z486,Z486⟩,(R u65 Z1701 65),(R (R Z3120 u122 122) u128 128),(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z6993 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2023 71),Z3505,(R (R (R Z4901 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5578 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R Z7446 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2487,Z3864⟩,⟨⟨(R u71 Z329 71),Z6497,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1487,Z7772,Z1487,Z1487⟩,(R u117 Z2865 117),Z4560⟩,⟨⟨Z625,(R Z6872 u116 116),Z625,Z625⟩,Z1765,Z3322,(R (R Z4825 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),Z7056,(R Z806 u76 76),(R Z806 u76 76)⟩,(R Z2131 u107 107),Z3575,(R Z5234 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5650 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),(R Z7520 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2613,Z3898⟩,⟨⟨(R u71 Z365 71),Z6755,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1582,(R Z7830 u116 116),Z1582,Z1582⟩,(R u121 Z2955 121),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z654,Z6897,Z654,Z654⟩,Z1833,Z3376,(R (R (R Z4844 u12 12) u76 76) u100 100)⟩,⟨⟨Z882,(R Z7129 u28 28),Z882,Z882⟩,(R u43 Z2196 43),Z3644,Z5344⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5705 u100 100) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1270 121),(R Z7603 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2662 u116 116),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R u65 Z428 65),Z6811,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1638,(R u57 Z3029 57),(R (R (R (R Z4781 u12 12) u76 76) u86 86) u120 120)⟩,⟨⟨(R u7 Z713 7),Z6937,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1977,Z3445,(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u84 Z997 84),(R Z7250 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R (R Z2292 u76 76) u100 100) u107 107),Z3722,(R Z5429 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5449 u91 91) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1004 84),Z7262,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R Z2318 u46 46) u61 61),Z3775⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5738 u102 102) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1288,(R Z7641 u116 116),Z1288,Z1288⟩,Z2668,(R Z4100 u114 114)⟩,⟨⟨Z446,Z6818,Z446,Z446⟩,(R (R Z1656 u94 94) u128 128),(R u121 Z3046 121),(R (R (R Z4787 u12 12) u76 76) u100 100)⟩,⟨⟨(R u7 Z722 7),Z6959,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1996 7),Z3469,(R (R (R Z4883 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5515 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),Z7334,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2437,Z3828⟩,⟨⟨(R u7 Z315 7),(R Z5855 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1431 84),(R Z7744 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u117 Z2761 117),(R Z4368 u91 91)⟩,⟨⟨(R Z492 u76 76),Z6853,(R Z492 u76 76),(R Z492 u76 76)⟩,Z1724,(R (R Z3233 u61 61) u64 64),(R (R (R Z4808 u12 12) u76 76) u91 91)⟩,⟨⟨(R Z780 u12 12),(R Z7007 u116 116),(R Z780 u12 12),(R Z780 u12 12)⟩,(R (R u104 (R Z2081 u100 100) 104) u120 120),Z3531,(R Z5045 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5598 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),(R Z7472 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2515 57),Z3875⟩,⟨⟨Z334,Z6719,Z334,Z334⟩,⟨(R Z1499 u125 125),(R Z7780 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2885,Z4644⟩,⟨⟨Z632,Z6885,Z632,Z632⟩,(R Z1814 u100 100),Z3335,(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z7070,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2161 u46 46),Z3606,(R (R Z5248 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5667 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1205 u20 20),(R Z7568 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2634,(R (R (R Z3992 u12 12) u76 76) u91 91)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z6766,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,Z1595,(R u121 Z2963 121),(R (R (R Z4748 u12 12) u76 76) u120 120)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6905,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z1876,Z3388,(R (R (R Z4851 u12 12) u76 76) u102 102)⟩,⟨⟨(R u84 Z904 84),(R Z7170 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2242,Z3661,(R Z5361 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5459 u91 91) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1013 84),Z7294,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R Z2342 u110 110) u125 125),Z3782⟩,⟨⟨Z267,Z5763,Z267,Z267⟩,⟨Z1316,(R Z7658 u116 116),Z1316,Z1316⟩,Z2674,(R Z4248 u86 86)⟩,⟨⟨(R Z462 u12 12),(R Z6827 u116 116),(R Z462 u12 12),(R Z462 u12 12)⟩,(R u1 Z1672 1),(R Z3092 u64 64),(R (R (R Z4793 u12 12) u76 76) u114 114)⟩,⟨⟨(R u71 Z736 71),Z6975,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u104 (R u71 Z2012 71) 104),Z3489,(R (R (R Z4889 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5530 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z7360 u28 28) u116 116),Z1088,Z1088⟩,(R Z2452 u107 107),Z3835⟩,⟨⟨(R u71 Z319 71),(R Z5866 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z7751 u28 28),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,Z2830,(R Z4473 u100 100)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z6860,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,Z1736,Z3257,(R (R Z4813 u12 12) u76 76)⟩,⟨⟨Z788,Z7037,Z788,Z788⟩,(R u57 Z2089 57),Z3547,(R Z5198 u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5629 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),Z7501,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 (R u117 Z2550 117) 121),Z3879⟩,⟨⟨(R u7 Z339 7),(R Z6729 u116 116),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1560,(R Z7796 u116 116),Z1560,Z1560⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z4700 u120 120)⟩,⟨⟨Z646,Z6889,Z646,Z646⟩,Z1820,Z3352,(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),Z7083,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2177,Z3617,(R Z5290 u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5692 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z7589 u28 28),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,Z2655,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),Z6794,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1604 u91 91),(R u62 (R u57 Z2971 57) 62),(R (R (R (R Z4769 u12 12) u76 76) u86 86) u91 91)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6921,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u117 Z1909 117),Z3420,(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R Z940 u20 20),Z7179,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u43 Z2247 43),Z3668,(R (R Z5405 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5496 u91 91) u114 114) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z7298,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2401,Z3799⟩,⟨⟨(R Z294 u86 86),(R Z5780 u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1336 u94 94) u122 122),Z7701,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2683,(R Z4291 u114 114)⟩,⟨⟨Z483,(R Z6840 u28 28),Z483,Z483⟩,(R u65 Z1695 65),Z3107,(R (R Z4798 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),Z6983,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2019 71),Z3500,(R (R (R Z4895 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5574 u114 114) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R Z7413 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3859⟩,⟨⟨(R u71 Z324 71),Z6065,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z7766 u28 28) u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u117 Z2862 117),(R (R Z4531 u102 102) u114 114)⟩,⟨⟨Z620,Z6866,Z620,Z620⟩,(R (R Z1762 u100 100) u114 114),(R (R Z3261 u125 125) u128 128),(R (R (R Z4820 u12 12) u76 76) u114 114)⟩,⟨⟨Z800,(R Z7051 u116 116),Z800,Z800⟩,(R u121 Z2119 121),Z3569,(R (R Z5221 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5642 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),(R Z7510 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2582 u54 54),Z3883⟩,⟨⟨(R u71 Z362 71),Z6748,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1577,(R Z7821 u116 116),Z1577,Z1577⟩,(R u57 Z2945 57),Z4732⟩,⟨⟨Z651,Z6893,Z651,Z651⟩,Z1827,Z3372,(R (R (R Z4841 u12 12) u76 76) u100 100)⟩,⟨⟨(R u65 Z856 65),Z7109,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2187 u110 110) u122 122),Z3635,(R Z5312 u86 86)⟩⟩,⟨⟨⟨Z194,(R (R Z5697 u100 100) u114 114),Z194,Z194⟩,⟨(R u57 Z1245 57),(R Z7594 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2659,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),Z6806,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3020 57),(R (R (R Z4774 u12 12) u76 76) u86 86)⟩,⟨⟨Z705,(R Z6930 u116 116),Z705,Z705⟩,Z1931,Z3428,(R (R (R Z4865 u12 12) u76 76) u120 120)⟩,⟨⟨(R u84 Z947 84),Z7227,(R u84 Z947 84),(R u84 Z947 84)⟩,Z2280,Z3710,(R (R Z5419 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5502 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,(R Z7310 u28 28),Z1044,Z1044⟩,Z2429,Z3824⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5829 u120 120),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z7735 u28 28),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u118 (R u117 Z2748 117) 118),(R Z4340 u91 91)⟩,⟨⟨(R Z487 u76 76),(R Z6847 u28 28),(R Z487 u76 76),(R Z487 u76 76)⟩,Z1706,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z4803 u12 12) u76 76) u91 91)⟩,⟨⟨(R u71 Z751 71),(R Z6994 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),Z3506,(R (R (R Z4902 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5580,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R Z7449 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u104 Z2489 104),Z3866⟩,⟨⟨(R u71 Z330 71),(R Z6593 u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7773,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u117 Z2866 117),Z4564⟩,⟨⟨Z626,Z6878,Z626,Z626⟩,(R u43 Z1773 43),Z3323,(R (R (R Z4826 u12 12) u76 76) u100 100)⟩,⟨⟨(R Z807 u76 76),Z7057,(R Z807 u76 76),(R Z807 u76 76)⟩,Z2136,Z3579,(R (R Z5235 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5652,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R (R Z7529 u28 28) u116 116),Z1182,Z1182⟩,Z2619,(R Z3914 u91 91)⟩,⟨⟨(R u71 Z366 71),Z6756,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1583,(R Z7838 u116 116),Z1583,Z1583⟩,(R u121 Z2956 121),(R (R (R Z4739 u12 12) u76 76) u100 100)⟩,⟨⟨Z657,Z6898,Z657,Z657⟩,Z1834,Z3378,(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120)⟩,⟨⟨(R Z885 u20 20),(R Z7130 u28 28),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u43 Z2198 43),Z3645,(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5706 u100 100) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1271 121),(R Z7628 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2663 u116 116),(R (R Z4048 u12 12) u76 76)⟩,⟨⟨(R u65 Z430 65),Z6812,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1640,(R u57 (R u43 Z3030 43) 57),(R (R (R Z4782 u12 12) u76 76) u86 86)⟩,⟨⟨(R u7 Z714 7),Z6939,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1990 7),Z3446,(R (R (R Z4877 u12 12) u76 76) u114 114)⟩,⟨⟨(R u84 Z998 84),(R Z7253 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3733,(R Z5435 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5452 u91 91) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1007 84),(R Z7263 u116 116),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z2320 u46 46) u61 61),Z3776⟩,⟨⟨Z247,(R (R (R Z5740 u102 102) u114 114) u120 120),Z247,Z247⟩,⟨(R (R Z1310 u28 28) u30 30),Z7642,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2669,Z4116⟩,⟨⟨Z447,(R Z6819 u28 28),Z447,Z447⟩,(R (R Z1658 u94 94) u128 128),(R u121 Z3055 121),(R (R (R Z4788 u12 12) u76 76) u102 102)⟩,⟨⟨(R u7 Z723 7),(R Z6961 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1997 7),Z3470,(R (R Z4884 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5516,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z7343 u28 28),Z1077,Z1077⟩,(R Z2448 u107 107),Z3829⟩,⟨⟨(R u7 Z316 7),(R (R Z5860 u114 114) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1433,(R Z7745 u28 28),Z1433,Z1433⟩,(R u117 Z2764 117),(R Z4376 u100 100)⟩,⟨⟨(R Z514 u12 12),(R Z6854 u116 116),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1726,(R (R Z3234 u61 61) u64 64),(R (R (R (R Z4810 u12 12) u76 76) u91 91) u120 120)⟩,⟨⟨(R Z783 u12 12),(R Z7014 u116 116),(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),Z3534,(R Z5048 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5606 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),(R Z7484 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 (R u117 Z2544 117) 121),Z3876⟩,⟨⟨(R u7 Z335 7),(R Z6721 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,Z7791,Z1553,Z1553⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z4652 u114 114)⟩,⟨⟨Z635,Z6886,Z635,Z635⟩,(R (R Z1815 u100 100) u107 107),Z3339,(R (R (R Z4832 u12 12) u76 76) u114 114)⟩,⟨⟨(R u1 Z817 1),(R Z7072 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2162 u46 46),Z3611,(R (R Z5256 u86 86) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5670 u100 100),Z141,Z141⟩,⟨(R Z1207 u20 20),(R Z7578 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2635,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z387,Z6772,Z387,Z387⟩,(R Z1600 u91 91),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z679,Z6918,Z679,Z679⟩,Z1893,Z3390,(R (R (R (R Z4853 u12 12) u76 76) u102 102) u114 114)⟩,⟨⟨(R (R Z915 u86 86) u114 114),Z7173,(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,(R u43 Z2243 43),Z3663,Z5374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5468 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z7295,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R (R Z2344 u110 110) u125 125),Z3783⟩,⟨⟨Z268,(R Z5765 u120 120),Z268,Z268⟩,⟨Z1317,(R Z7688 u28 28),Z1317,Z1317⟩,Z2677,(R Z4256 u91 91)⟩,⟨⟨Z472,Z6832,Z472,Z472⟩,(R u65 Z1689 65),(R (R Z3093 u28 28) u64 64),(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),Z6976,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u104 (R u71 Z2013 71) 104),Z3491,(R (R (R (R Z4891 u12 12) u76 76) u114 114) u120 120)⟩⟩,⟨⟨⟨Z35,(R Z5532 u102 102),Z35,Z35⟩,⟨(R (R Z1098 u30 30) u54 54),Z7367,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R Z2453 u107 107),Z3840⟩,⟨⟨(R u71 Z320 71),(R Z5872 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1447,(R (R Z7752 u28 28) u116 116),Z1447,Z1447⟩,(R Z2848 u53 53),(R Z4508 u100 100)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z6861 u116 116),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z3258 u125 125) u128 128),(R (R (R Z4814 u12 12) u76 76) u100 100)⟩,⟨⟨Z794,Z7038,Z794,Z794⟩,(R u57 (R u43 Z2095 43) 57),Z3563,(R Z5200 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5630,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),Z7503,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 (R u117 Z2551 117) 121),Z3880⟩,⟨⟨(R u7 Z340 7),Z6731,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1564,Z7799,Z1564,Z1564⟩,(R u57 Z2939 57),Z4704⟩,⟨⟨Z647,Z6890,Z647,Z647⟩,Z1821,Z3353,(R (R Z4837 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z7095,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2183 u110 110) u122 122),Z3619,(R (R (R Z5300 u86 86) u114 114) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5693 u100 100) u114 114),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1235,(R Z7590 u28 28),Z1235,Z1235⟩,Z2656,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R u65 Z415 65),(R Z6796 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1605 u91 91),(R u62 (R u57 Z2972 57) 62),(R (R (R Z4770 u12 12) u76 76) u86 86)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6922 u28 28),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u117 Z1911 117),Z3422,(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R Z942 u20 20),Z7185,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u43 Z2248 43),Z3670,(R Z5409 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5497 u91 91) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z7300,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u43 Z2402 43),Z3800⟩,⟨⟨(R Z295 u102 102),Z5781,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z7703 u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R Z2688 u20 20),Z4308⟩,⟨⟨Z484,(R Z6841 u28 28),Z484,Z484⟩,(R u65 Z1698 65),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z4799 u12 12) u76 76) u91 91)⟩,⟨⟨(R u71 Z746 71),(R Z6990 u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2021 71),Z3501,(R (R Z4896 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5575 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R Z7444 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2477 u46 46) u64 64),Z3861⟩,⟨⟨(R u71 Z325 71),Z6245,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7768 u28 28) u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u117 Z2863 117),(R Z4536 u102 102)⟩,⟨⟨Z621,(R Z6867 u116 116),Z621,Z621⟩,(R (R Z1763 u102 102) u114 114),Z3318,(R (R (R Z4823 u12 12) u76 76) u120 120)⟩,⟨⟨Z804,Z7054,Z804,Z804⟩,(R u121 Z2126 121),Z3570,(R Z5222 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5645,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),Z7511,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2585 u54 54),Z3884⟩,⟨⟨(R u71 Z363 71),Z6751,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1578,Z7827,Z1578,Z1578⟩,(R u57 Z2946 57),(R (R (R Z4734 u12 12) u76 76) u86 86)⟩,⟨⟨Z652,Z6894,Z652,Z652⟩,Z1828,Z3373,(R (R (R Z4842 u12 12) u76 76) u100 100)⟩,⟨⟨Z859,Z7119,Z859,Z859⟩,(R (R Z2188 u110 110) u122 122),Z3641,(R Z5328 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5699 u100 100) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z7595 u28 28) u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2660 u116 116),(R (R Z4032 u12 12) u76 76)⟩,⟨⟨(R u65 Z424 65),(R Z6808 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 (R u43 Z3021 43) 57),(R (R (R Z4776 u12 12) u76 76) u86 86)⟩,⟨⟨(R u7 Z707 7),Z6934,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1948 u40 40) u46 46) u54 54),Z3441,(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R u84 Z950 84),(R Z7248 u28 28),(R u84 Z950 84),(R u84 Z950 84)⟩,(R (R Z2289 u100 100) u107 107),Z3713,(R (R Z5425 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5506 u91 91) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1046 u53 53),Z7320,(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2430,Z3825⟩,⟨⟨(R u7 Z304 7),Z5830,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1358,(R Z7737 u28 28),Z1358,Z1358⟩,(R u118 (R u117 Z2749 117) 118),(R Z4344 u91 91)⟩,⟨⟨(R Z488 u76 76),Z6848,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1712,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R (R Z4805 u12 12) u76 76) u91 91)⟩,⟨⟨Z758,(R (R Z6999 u28 28) u116 116),Z758,Z758⟩,(R u104 (R (R Z2078 u100 100) u102 102) 104),Z3517,Z4989⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5584 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R (R Z7451 u28 28) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u104 Z2498 104),Z3868⟩,⟨⟨(R u71 Z331 71),Z6713,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7774 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2868,Z4584⟩,⟨⟨Z628,(R Z6879 u116 116),Z628,Z628⟩,Z1788,Z3326,(R (R (R Z4827 u12 12) u76 76) u102 102)⟩,⟨⟨Z808,(R Z7058 u28 28),Z808,Z808⟩,Z2151,Z3589,(R Z5239 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5658 u100 100) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1197,Z7535,Z1197,Z1197⟩,Z2620,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z6758,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1588,(R Z7849 u116 116),Z1588,Z1588⟩,(R u121 Z2957 121),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z663,(R Z6899 u116 116),Z663,Z663⟩,Z1838,Z3382,(R (R (R Z4847 u12 12) u76 76) u100 100)⟩,⟨⟨(R Z887 u20 20),(R (R Z7135 u28 28) u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u43 Z2202 43),Z3649,(R (R Z5357 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5707 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),Z7634,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2664 u116 116),Z4060⟩,⟨⟨(R u65 Z431 65),Z6814,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1649,(R u57 Z3031 57),(R (R (R Z4783 u12 12) u76 76) u86 86)⟩,⟨⟨(R u7 Z716 7),Z6947,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1992 7),Z3449,(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R u84 Z999 84),(R (R Z7255 u28 28) u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R Z2294 u76 76) u100 100),Z3756,(R (R Z5437 u91 91) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5453 u91 91) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1008 84),(R Z7288 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2334,Z3778⟩,⟨⟨Z261,(R (R Z5741 u102 102) u114 114),Z261,Z261⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7644 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2671,(R (R Z4211 u86 86) u102 102)⟩,⟨⟨Z458,Z6822,Z458,Z458⟩,(R u1 Z1663 1),(R (R Z3069 u91 91) u107 107),(R (R Z4789 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),Z6971,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u104 (R u71 Z2007 71) 104),Z3471,(R (R Z4887 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,(R Z7353 u28 28),Z1079,Z1079⟩,(R Z2449 u107 107),Z3830⟩,⟨⟨(R u7 Z317 7),(R (R Z5861 u114 114) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1435 84),(R Z7747 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R u117 Z2771 117) u125 125),Z4404⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z6856,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1729,Z3255,(R (R (R Z4811 u12 12) u76 76) u91 91)⟩,⟨⟨(R Z784 u12 12),(R Z7020 u116 116),(R Z784 u12 12),(R Z784 u12 12)⟩,Z2083,Z3545,(R Z5054 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5609,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),Z7489,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2547 121),Z3877⟩,⟨⟨(R u7 Z336 7),Z6724,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1554,(R Z7792 u116 116),Z1554,Z1554⟩,(R (R Z2900 u54 54) u64 64),(R Z4676 u114 114)⟩,⟨⟨Z641,Z6887,Z641,Z641⟩,(R (R Z1816 u100 100) u107 107),Z3341,(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z7073,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2166,Z3613,(R (R Z5258 u86 86) u102 102)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5680 u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1213 84),Z7587,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2651,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨(R u1 Z389 1),Z6776,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1601 u91 91),(R u62 (R u57 Z2966 57) 62),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z683,Z6919,Z683,Z683⟩,(R Z1894 u53 53),Z3413,(R (R (R (R Z4856 u12 12) u76 76) u102 102) u120 120)⟩,⟨⟨Z917,Z7176,Z917,Z917⟩,(R u43 Z2244 43),Z3665,(R Z5394 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5485 u91 91) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z7296,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R (R Z2345 u110 110) u125 125),Z3784⟩,⟨⟨Z269,Z5766,Z269,Z269⟩,⟨Z1322,(R Z7693 u28 28),Z1322,Z1322⟩,Z2678,(R Z4268 u100 100)⟩,⟨⟨Z473,(R Z6837 u116 116),Z473,Z473⟩,(R u65 Z1692 65),(R (R Z3094 u28 28) u64 64),(R (R (R Z4796 u12 12) u76 76) u120 120)⟩,⟨⟨(R u71 Z740 71),(R Z6980 u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u71 Z2016 71),Z3495,(R (R (R Z4892 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5543,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7381 u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2454,Z3854⟩,⟨⟨(R u71 Z321 71),Z6029,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1461,(R Z7753 u28 28),Z1461,Z1461⟩,Z2850,(R Z4516 u102 102)⟩,⟨⟨Z599,Z6863,Z599,Z599⟩,(R (R Z1760 u100 100) u102 102),(R (R Z3259 u125 125) u128 128),(R (R (R Z4815 u12 12) u76 76) u102 102)⟩,⟨⟨Z798,Z7041,Z798,Z798⟩,(R u121 Z2115 121),Z3564,(R (R Z5208 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5640 u114 114) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),Z7505,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2576,Z3881⟩,⟨⟨(R u7 Z342 7),(R Z6738 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1566,(R Z7801 u116 116),Z1566,Z1566⟩,(R u57 Z2940 57),Z4708⟩,⟨⟨Z649,(R Z6891 u28 28),Z649,Z649⟩,Z1822,Z3355,(R (R (R (R Z4838 u12 12) u76 76) u100 100) u102 102)⟩,⟨⟨(R u65 Z851 65),(R Z7097 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2185 u110 110) u122 122),Z3620,(R (R Z5301 u86 86) u114 114)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z5695 u100 100) u114 114) u120 120),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u57 Z1239 57),(R Z7591 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2657,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R u65 Z418 65),Z6799,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1606,Z3018,(R (R (R Z4771 u12 12) u76 76) u86 86)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6923,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u117 Z1914 117),Z3425,(R (R (R Z4862 u12 12) u76 76) u114 114)⟩,⟨⟨Z943,Z7203,Z943,Z943⟩,(R u43 Z2250 43),Z3675,Z5410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5498 u91 91) u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z7308,Z1023,Z1023⟩,(R u43 Z2407 43),Z3821⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5786 u120 120),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1338 u122 122),(R Z7728 u116 116),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2689 u20 20),(R (R Z4328 u91 91) u102 102)⟩,⟨⟨Z485,(R Z6844 u28 28),Z485,Z485⟩,(R u65 Z1700 65),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z4800 u12 12) u76 76) u91 91)⟩,⟨⟨(R u71 Z748 71),(R Z6992 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2022 71),Z3503,(R (R Z4897 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5576 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R Z7445 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u104 Z2485 104),Z3862⟩,⟨⟨(R u71 Z326 71),(R Z6409 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1485,Z7769,Z1485,Z1485⟩,(R u117 Z2864 117),(R Z4548 u102 102)⟩,⟨⟨Z623,Z6871,Z623,Z623⟩,(R (R (R Z1764 u100 100) u102 102) u114 114),Z3319,(R (R Z4824 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),Z7055,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u121 Z2128 121),Z3574,(R (R Z5223 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5646,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),Z7513,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2586 u54 54),Z3886⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z6752,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1581,(R Z7828 u116 116),Z1581,Z1581⟩,(R (R u57 Z2948 57) u61 61),(R (R (R Z4736 u12 12) u76 76) u91 91)⟩,⟨⟨Z653,Z6895,Z653,Z653⟩,Z1832,Z3375,(R (R (R (R Z4843 u12 12) u76 76) u100 100) u114 114)⟩,⟨⟨Z864,(R Z7128 u28 28),Z864,Z864⟩,(R u43 Z2194 43),Z3642,(R Z5340 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5700 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1268 121),(R Z7596 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2661 u116 116),(R (R (R Z4040 u12 12) u76 76) u120 120)⟩,⟨⟨(R u65 Z427 65),Z6809,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1637,(R u57 Z3022 57),(R (R (R (R Z4778 u12 12) u76 76) u86 86) u114 114)⟩,⟨⟨(R u7 Z710 7),(R Z6936 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1950 u40 40) u46 46) u54 54),Z3443,(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R Z969 u91 91),(R Z7249 u28 28),(R Z969 u91 91),(R Z969 u91 91)⟩,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3715,(R Z5426 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5508 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R Z7322 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2431,Z3826⟩,⟨⟨(R u7 Z305 7),(R Z5835 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1363 u28 28),(R (R Z7739 u28 28) u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u118 (R u117 Z2755 117) 118),(R Z4350 u91 91)⟩,⟨⟨(R Z489 u76 76),Z6849,(R Z489 u76 76),(R Z489 u76 76)⟩,Z1718,Z3211,(R (R (R Z4806 u12 12) u76 76) u91 91)⟩,⟨⟨Z774,Z7001,Z774,Z774⟩,(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),Z3519,(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5586,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),(R Z7459 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2503 u110 110) u128 128),Z3873⟩,⟨⟨(R u71 Z332 71),Z6714,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7778,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2869,Z4588⟩,⟨⟨Z629,(R Z6881 u116 116),Z629,Z629⟩,Z1803,Z3331,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),Z7059,(R Z809 u76 76),(R Z809 u76 76)⟩,(R Z2157 u46 46),Z3593,(R Z5245 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5661 u100 100) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1202,(R Z7537 u116 116),Z1202,Z1202⟩,Z2623,(R (R (R Z3984 u12 12) u76 76) u86 86)⟩,⟨⟨(R u71 Z368 71),Z6760,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1589,(R Z7851 u116 116),Z1589,Z1589⟩,(R u121 Z2961 121),(R (R (R Z4745 u12 12) u76 76) u114 114)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6900,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R Z1839 u40 40),Z3384,(R (R (R Z4848 u12 12) u76 76) u100 100)⟩,⟨⟨Z889,(R Z7143 u116 116),Z889,Z889⟩,(R u43 Z2207 43),Z3651,(R Z5358 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5712 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),Z7636,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2665,(R Z4064 u91 91)⟩,⟨⟨Z436,Z6815,Z436,Z436⟩,(R (R Z1654 u94 94) u128 128),(R u57 Z3033 57),(R (R (R Z4784 u12 12) u76 76) u91 91)⟩,⟨⟨(R u7 Z719 7),Z6950,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1993 7),Z3455,(R (R (R Z4880 u12 12) u76 76) u120 120)⟩,⟨⟨(R u84 Z1001 84),Z7258,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2295,Z3759,(R Z5438 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18219 ok18219)
