import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s21160 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150503889449974857772) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 828755799320117260) (lf 15369281669) (lf 15369281669)) (lf 8412670172895966150788) (lf 1648379043718479918)) (node (node (lf 1187975) (lf 8265060181606887161914) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 792721500716531744) (lf 4228243495) (lf 4228243495)) (lf 112713499443340) (lf 1153058410180837560)) (node (node (lf 10256777031044682629126) (lf 9150666041026793046100) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 107764488405060) (lf 1499191) (lf 1499191)) (lf 6510288983) (lf 3162431)) (node (node (lf 4228128799) (lf 882790193923571720) (lf 4228128799) (lf 4228128799)) (lf 35738356244527) (lf 1013431976714764448) (lf 126452897726550))) (node (node (node (lf 872488965) (lf 100067638165556) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 891789699013197836) (lf 127005875298467) (lf 127005875298467)) (lf 5973270597) (lf 62129386946608)) (node (node (lf 5435957257) (lf 131953878499386) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 855774094523088932) (lf 35737416605713) (lf 35737416605713)) (lf 16040845519) (lf 3227907)) (node (node (lf 972878685320429716) (lf 8855464095949909688410) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12416639157) (lf 7305793463174249873470) (lf 12416639157) (lf 12416639157)) (lf 50033282596890) (lf 9060401163)) (node (node (lf 14966841503) (lf 891806189405683720) (lf 14966841503) (lf 14966841503)) (lf 35738356162593) (lf 57731139264549) (lf 1117018060974129252))) (node (node (node (lf 73735) (lf 9150620987438333214772) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 7305703369191469744150) (lf 102815948431523) (lf 102815948431523)) (lf 5973352457) (lf 2023635)) (node (node (lf 12013723795) (lf 8855392030659290234956) (lf 12013723795) (lf 12013723795)) (node (lf 16174817457) (lf 999890383721447462) (lf 16174817457) (lf 16174817457)) (lf 14295916739) (lf 3293455)) (node (node (lf 120409073868947) (lf 9150666049822886068324) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711688377) (lf 7969885260326791331908) (lf 16711688377) (lf 16711688377)) (lf 15101305037) (lf 11543085067)) (node (node (lf 106113677893777) (lf 107757508788232) (lf 106113677893777) (lf 106113677893777)) (lf 9445602264933327044768) (lf 61029808136231) (lf 8264979100320919928860))) (node (node (node (lf 95118293082253) (lf 1008906378532274230) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 828759098794573850) (lf 97318390292621) (lf 97318390292621)) (lf 14698537163) (lf 16712130791)) (node (node (lf 14295408787) (lf 136353133035596) (lf 14295408787) (lf 14295408787)) (node (lf 12550824099) (lf 7305793455477668479024) (lf 12550824099) (lf 12550824099)) (lf 9003002018649834406036) (lf 3178785)) (node (node (lf 88521223397517) (lf 1103490773510832196) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844155546) (lf 8781650087062056714310) (lf 855787295844155546) (lf 855787295844155546)) (lf 123160269373598) (lf 1116992772206690358)) (node (node (lf 15235113123) (lf 118754235842568) (lf 15235113123) (lf 15235113123)) (lf 5704884293) (lf 7047274597) (lf 123155772080156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080958476085805100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 891813890684928012) (lf 125906229436549) (lf 125906229436549)) (lf 6912794691) (lf 16175194287)) (node (node (lf 1302663) (lf 116560715481146) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 909828290536620064) (lf 11879702695) (lf 11879702695)) (lf 5436465227) (lf 2007229)) (node (node (lf 100615985488019) (lf 14630469718) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957927) (lf 108864000032838) (lf 101717107957927) (lf 101717107957927)) (lf 66526963769429) (lf 3342663)) (node (node (lf 6375596059) (lf 84669374873608) (lf 6375596059) (lf 6375596059)) (lf 106115691405487) (lf 1859683) (lf 704523))) (node (node (node (lf 1409392645) (lf 8855355988668131672116) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 76972793921548) (lf 12416589991) (lf 12416589991)) (lf 7047094343) (lf 16175186096)) (node (node (lf 10805715085) (lf 9150539929242110165056) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 891813892429758502) (lf 11879702701) (lf 11879702701)) (lf 6510223437) (lf 3178761)) (node (node (lf 1269787) (lf 131956025983066) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 7453376422963449479230) (lf 12953526455) (lf 12953526455)) (lf 122610245001371) (lf 954848891969896476)) (node (node (lf 53330676293661) (lf 107764488110088) (lf 53330676293661) (lf 53330676293661)) (lf 106115691421881) (lf 57181383442468) (lf 15435874315))) (node (node (node (lf 1237127) (lf 136351522422836) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 891795194960723990) (lf 12550791339) (lf 12550791339)) (lf 1663051) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 1117004865827684428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 101166478917674) (lf 3691421747) (lf 3691421747)) (lf 981901281160872082) (lf 3227925)) (node (node (lf 981886983818403986) (lf 131956831289446) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34088820293674) (lf 909834883848290372) (lf 34088820293674) (lf 34088820293674)) (lf 14832738461) (lf 918833285130780683)) (node (node (lf 15100813457) (lf 909835981346619400) (lf 15100813457) (lf 15100813457)) (lf 13356277955) (lf 135805726941383) (lf 102265050841116))) (node (node (node (lf 112710479093893) (lf 119858981978166) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511141) (lf 999900282681540634) (lf 103915728511141) (lf 103915728511141)) (lf 44535388921925) (lf 2039929)) (node (node (lf 10537312389) (lf 1117009263874195540) (lf 10537312389) (lf 10537312389)) (node (lf 3557179428) (lf 972874283515314224) (lf 3557179428) (lf 3557179428)) (lf 52232775720983) (lf 3326241)) (node (node (lf 121506572230797) (lf 134703462809670) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685107381) (lf 1071975465952673872) (lf 12685107381) (lf 12685107381)) (lf 1843297) (lf 1116994971229945914)) (node (node (lf 55528894341157) (lf 6272586616372495335436) (lf 55528894341157) (lf 55528894341157)) (lf 55531042021381) (lf 7584161893) (lf 9150620974244193681436)))) (node (node (node (node (lf 1597573) (lf 9150593961442522431532) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 101164465848332) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 56630687948871) (lf 1974385)) (node (node (lf 1695903) (lf 8412697184591615311930) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 882793493264105504) (lf 12819226795) (lf 12819226795)) (lf 6375989323) (lf 17249018081)) (node (node (lf 14563860629) (lf 15033172054) (lf 14563860629) (lf 14563860629)) (node (lf 135801968320663) (lf 118759604551760) (lf 135801968320663) (lf 135801968320663)) (lf 15101272277) (lf 3318163)) (node (node (lf 10805829787) (lf 87967909806088) (lf 10805829787) (lf 10805829787)) (lf 105015911309471) (lf 15369789635) (lf 1026943867054456843))) (node (node (node (lf 4630683653) (lf 1080962874132316212) (lf 4630683653) (lf 4630683653)) (node (lf 12349391012) (lf 7231979442191768993812) (lf 12349391012) (lf 12349391012)) (lf 7047012361) (lf 974931)) (node (node (lf 1543675923) (lf 119859653066816) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 1071957877524906022) (lf 16174686383) (lf 16174686383)) (lf 7584096337) (lf 3293449)) (node (node (lf 85232590957989897477251082) (lf 125359358771296) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622839) (lf 891817186803892286) (lf 16711622839) (lf 16711622839)) (lf 999920078253801626) (lf 1008892087498440732)) (node (node (lf 10805829789) (lf 122058139484168) (lf 10805829789) (lf 10805829789)) (lf 106115557171377) (lf 134155788370116) (lf 16643981323))) (node (node (node (lf 106507) (lf 8412634131997808754742) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 7305631313796454940698) (lf 26941055131661) (lf 26941055131661)) (lf 12175202411205714526218) (lf 2007253)) (node (node (lf 29139004465157) (lf 9150593979034708475980) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959873587) (lf 891806191687614506) (lf 3959873587) (lf 3959873587)) (lf 48384216547396) (lf 3227927)) (node (node (lf 18143888236557) (lf 134703462531080) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 972885278631592004) (lf 105016045559963) (lf 105016045559963)) (lf 53332690001999) (lf 1008905281637974068)) (node (node (lf 2885984291) (lf 108858631045128) (lf 2885984291) (lf 2885984291)) (lf 13624729795) (lf 1108016365720846534) (lf 8855355975473992138780))) (node (node (node (lf 918820095555379332) (lf 8855464076158700388406) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 846773498580123812) (lf 7305793443383040573466) (lf 846773498580123812) (lf 846773498580123812)) (lf 43985633099844) (lf 8121024600)) (node (node (lf 14295408773) (lf 8855446078252865290324) (lf 14295408773) (lf 14295408773)) (node (lf 103915996995749) (lf 909831590682116158) (lf 103915996995749) (lf 103915996995749)) (lf 65427317907479) (lf 3260711)) (node (node (lf 8117288054694580748428) (lf 76971182751752) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953559213) (lf 53332622901328) (lf 12885426187)) (node (node (lf 12148056227) (lf 7305631306099873546252) (lf 12148056227) (lf 12148056227)) (lf 125908377247941) (lf 16040681643) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 126455380754476) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 882782498147827724) (lf 15503515811) (lf 15503515811)) (lf 126457193447558) (lf 62129454063665)) (node (node (lf 2214731789) (lf 9150611983537613340730) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 1071944679627030560) (lf 16040583343) (lf 16040583343)) (lf 14966972619) (lf 17248821441)) (node (node (lf 14564139157) (lf 1117024657037197398) (lf 14564139157) (lf 14564139157)) (node (lf 9076626847213796245654) (lf 999917876880851032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1794139) (lf 3342703)) (node (node (lf 12819095707) (lf 101166210138120) (lf 12819095707) (lf 12819095707)) (lf 864796144299262110) (lf 15504007331) (lf 1117015861950873696))) (node (node (node (lf 11074183301) (lf 8855446060660679245876) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 81370840432660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7047159877) (lf 679987)) (node (node (lf 10403094675) (lf 125357211287616) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 891803992664358950) (lf 106114751766673) (lf 106114751766673)) (lf 5839167571) (lf 3162383)) (node (node (lf 120407060603027) (lf 136354475212896) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 8191327250706466537534) (lf 16711622837) (lf 16711622837)) (lf 14832853205) (lf 918828887084204043)) (node (node (lf 15100813471) (lf 104458973855752) (lf 15100813471) (lf 15100813471)) (lf 7121298999747529801888) (lf 1892455) (lf 7527082315773431414812))) (node (node (node (lf 1155085) (lf 112162400469046) (lf 1155085) (lf 1155085)) (node (lf 26391299309580) (lf 7305676349792728727578) (lf 26391299309580) (lf 26391299309580)) (lf 120410282221763) (lf 8121147479)) (node (node (lf 10182836931262867980292) (lf 9150621000632472748108) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 999900284157935664) (lf 12148170899) (lf 12148170899)) (lf 119311307530437) (lf 3162395)) (node (node (lf 17594132414476) (lf 16443179088) (lf 17594132414476) (lf 17594132414476)) (node (lf 105015911211163) (lf 108858631127110) (lf 105015911211163) (lf 105015911211163)) (lf 123710025195727) (lf 100061329932299)) (node (node (lf 11476967587) (lf 118753162035208) (lf 11476967587) (lf 11476967587)) (lf 15235375299) (lf 1108016365720617126) (lf 1116978477548617756))) (node (node (node (lf 385035) (lf 136351656640566) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 891797393983979546) (lf 3288719399) (lf 3288719399)) (lf 121509793849541) (lf 1153058410315284696)) (node (node (lf 117110136348821) (lf 9150611997831264501844) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 891820490707484740) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1777753) (lf 3244331)) (node (node (lf 8117414157133615890572) (lf 81370839941128) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12684992669) (lf 123710025212121) (lf 1117009263874179083)) (node (node (lf 11611185285) (lf 7305658327697637818380) (lf 11611185285) (lf 11611185285)) (lf 1026937276964839618) (lf 15973564586) (lf 8264979109117012951084))))) (node (node (node (node (node (lf 286725) (lf 954857684774584364) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 7305676342096147333132) (lf 99517413499013) (lf 99517413499013)) (lf 1026937276964839556) (lf 13503521126143398363182)) (node (node (lf 1302673) (lf 8412634134196832010298) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 792721502327144480) (lf 7449468967) (lf 7449468967)) (lf 120960038027404) (lf 2105565)) (node (node (lf 84023517546408279781031942) (lf 131955623329876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 108863999836230) (lf 30239992635415) (lf 30239992635415)) (lf 66526963769431) (lf 3309887)) (node (node (lf 6375612447) (lf 891797393312530440) (lf 6375612447) (lf 6375612447)) (lf 35738356244511) (lf 1153045214564941984) (lf 136347495612423))) (node (node (node (lf 1409359877) (lf 9150449850652492824628) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 8781541968785162420236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7047012421) (lf 141303419363505)) (node (node (lf 3288604689) (lf 136351925076026) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 891802891542118436) (lf 62126769446957) (lf 62126769446957)) (lf 1071978770998051014) (lf 3318163)) (node (node (lf 118759605059732) (lf 9150612001129799385178) (lf 118759605059732) (lf 118759605059732)) (node (lf 12416639157) (lf 882809985938522174) (lf 12416639157) (lf 12416639157)) (lf 122610379350219) (lf 123154362793995)) (node (node (lf 8191210140627843104918) (lf 93463857414152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362584112) (lf 55531981545509) (lf 15301640203))) (node (node (node (lf 188423) (lf 126455917625396) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 891813891356016662) (lf 11611234467) (lf 11611234467)) (lf 7047094281) (lf 2023603)) (node (node (lf 14161207443) (lf 9150539935839179931724) (lf 14161207443) (lf 14161207443)) (node (lf 16174686353) (lf 8781650069469870669862) (lf 16174686353) (lf 16174686353)) (lf 14295916691) (lf 3326223)) (node (node (lf 837756402579759250) (lf 131956697071716) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2039993) (lf 8191246189211708604484) (lf 2039993) (lf 2039993)) (lf 15101304989) (lf 819754091852234763)) (node (node (lf 123705863938193) (lf 972885277557686280) (lf 123705863938193) (lf 123705863938193)) (lf 9445602263833815416992) (lf 4353927054535982596166) (lf 8412553052910864777244))) (node (node (node (lf 112710479126669) (lf 1026920777310191670) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460059301) (lf 855785094605422618) (lf 103915460059301) (lf 103915460059301)) (lf 14698504387) (lf 16712130743)) (node (node (lf 99516339626131) (lf 1008922871206690900) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 891809488611885104) (lf 12550824083) (lf 12550824083)) (lf 9002984002601856041108) (lf 3211553)) (node (node (lf 121506840682651) (lf 134703328395332) (lf 121506840682651) (lf 121506840682651)) (node (lf 846779546229620890) (lf 111057654382666) (lf 846779546229620890) (lf 846779546229620890)) (lf 1008928926708908190) (lf 12214255627)) (node (node (lf 8338730055520019054755) (lf 122052770775048) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6778626117) (lf 7584161895) (lf 8855464061865049227292)))) (node (node (node (node (lf 1106053) (lf 1116987273641639980) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 909828289194442764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5839118407) (lf 16040911055)) (node (node (lf 1433735) (lf 1026922976333447226) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 101165807829024) (lf 12819243183) (lf 12819243183)) (lf 5436465223) (lf 1810621)) (node (node (lf 819742003734659206) (lf 1026943867054456918) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841239) (lf 1071965575314260038) (lf 105015642841239) (lf 105015642841239)) (lf 8120901717) (lf 3162443)) (node (node (lf 4228112407) (lf 101165807435784) (lf 4228112407) (lf 4228112407)) (lf 106115691405471) (lf 6913040483) (lf 1008926169741606923))) (node (node (node (lf 2483134469) (lf 9150503893848021368884) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 1071933684510949388) (lf 12416589989) (lf 12416589989)) (lf 5436399625) (lf 140753663541424)) (node (node (lf 11879456909) (lf 116561118134336) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 101166210482214) (lf 106114751783085) (lf 106114751783085)) (lf 7583965261) (lf 3211529)) (node (node (lf 50031738724379) (lf 136354072559706) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184567) (lf 891817185193279550) (lf 136902151184567) (lf 136902151184567)) (lf 120410684874907) (lf 954848888546885643)) (node (node (lf 10625612834976808796176) (lf 108863999754248) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115691421873) (lf 55531914428452) (lf 16107044875))) (node (node (node (lf 1368199) (lf 9150422830154240180278) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 891795196571336726) (lf 12550758563) (lf 12550758563)) (lf 50033081294923) (lf 1108019663920054450)) (node (node (lf 1220629) (lf 13690912844) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 999900283755282474) (lf 3959857203) (lf 3959857203)) (lf 1744981) (lf 3293461)) (node (node (lf 981886983952621714) (lf 136354877866086) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34088820293658) (lf 972885277557784644) (lf 34088820293658) (lf 34088820293658)) (lf 8265136760400524181660) (lf 954862086109429812)) (node (node (lf 15101075617) (lf 108857020432392) (lf 15101075617) (lf 15101075617)) (lf 13624713411) (lf 135805726941351) (lf 9150449837458353291292))) (node (node (node (lf 112711552835717) (lf 8855446061760190873654) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 1071957876719599642) (lf 97318390243469) (lf 97318390243469)) (lf 44535388921869) (lf 66528373178456)) (node (node (lf 12147990677) (lf 14227783764) (lf 12147990677) (lf 12147990677)) (node (lf 3557179412) (lf 8781623053369664536624) (lf 3557179412) (lf 3557179412)) (lf 48934106488855) (lf 3309861)) (node (node (lf 103914654638221) (lf 16442523728) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107373) (lf 122052770775120) (lf 12685107373) (lf 12685107373)) (lf 53332690018385) (lf 12482723851)) (node (node (lf 55528894275589) (lf 828747003226963980) (lf 55528894275589) (lf 55528894275589)) (lf 117111747289283) (lf 8121032805) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 123156845821996) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 7231979437793722482700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 98531217821735768159698950) (lf 62129856913489)) (node (node (lf 1695919) (lf 8412724206189379584058) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 891800692518862880) (lf 16040452267) (lf 16040452267)) (lf 6375989319) (lf 17249018049)) (node (node (lf 14563942551) (lf 1117018059967332438) (lf 14563942551) (lf 14563942551)) (node (lf 7010591510958326464662) (lf 122058139484240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16711885013) (lf 3342687)) (node (node (lf 12819112095) (lf 101166075904008) (lf 12819112095) (lf 12819112095)) (lf 7084410014100092207262) (lf 15369789603) (lf 1035951068658057312))) (node (node (node (lf 10000375941) (lf 1116991671688151092) (lf 10000375941) (lf 10000375941)) (node (lf 12349472934) (lf 8191210134026410508308) (lf 12349472934) (lf 12349472934)) (lf 5973352517) (lf 974899)) (node (node (lf 1812111379) (lf 8855446067257749012544) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 882796791798988838) (lf 12953460909) (lf 12953460909)) (lf 6510223377) (lf 3178765)) (node (node (lf 87421711769747) (lf 126458870415456) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526453) (lf 972881979022901310) (lf 12953526453) (lf 12953526453)) (lf 990912328639266970) (lf 1116978478555529244)) (node (node (lf 106113677910173) (lf 12348882952) (lf 106113677910173) (lf 106113677910173)) (lf 106115557105825) (lf 134155788370084) (lf 8855211860285916020764))) (node (node (node (lf 221195) (lf 8486421108292781178934) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 7305649328194964455450) (lf 24741897609229) (lf 24741897609229)) (lf 12175256455500754599946) (lf 2007221)) (node (node (lf 46731190509573) (lf 123158993305676) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282405043) (lf 93465468338218) (lf 12282405043) (lf 12282405043)) (lf 48384216547348) (lf 3277079)) (node (node (lf 15944730714125) (lf 16442327048) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 999906876395864132) (lf 103916399583387) (lf 103916399583387)) (lf 53332690001951) (lf 1116991671687872523)) (node (node (lf 2886000675) (lf 111056043720712) (lf 2886000675) (lf 2886000675)) (lf 14161600707) (lf 1108016365720846502) (lf 8486457122796149047324))) (node (node (node (lf 918828891648401540) (lf 125356540198966) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 846773498580123788) (lf 882790194729222170) (lf 846773498580123788) (lf 846773498580123788)) (lf 43985633099788) (lf 141303956299993)) (node (node (lf 14295670933) (lf 9150593983432754987092) (lf 14295670933) (lf 14295670933)) (node (lf 103915996995733) (lf 104465953325118) (lf 103915996995733) (lf 103915996995733)) (lf 65426780905495) (lf 3309863)) (node (node (lf 8117414157133615939732) (lf 76972793364488) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953559197) (lf 53332622901280) (lf 112159246434380)) (node (node (lf 15369281699) (lf 738667310071709708) (lf 15369281699) (lf 15369281699)) (lf 117111747289221) (lf 15235375275) (lf 9150395803058917769260)))) (node (node (node (node (lf 1597587) (lf 9150666019036560490540) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 882782499758440460) (lf 12282355879) (lf 12282355879)) (lf 126457663250566) (lf 62129789796432)) (node (node (lf 5435957261) (lf 125356808634426) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1071944679627227168) (lf 1450033) (lf 1450033)) (lf 16040714443) (lf 1157561459784024256)) (node (node (lf 14564139169) (lf 16107044950) (lf 14564139169) (lf 14564139169)) (node (lf 9076653869361651826838) (lf 118759604682840) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 52232909840411) (lf 3252619)) (node (node (lf 14966579355) (lf 891803990382395400) (lf 14966579355) (lf 14966579355)) (lf 864796144030826654) (lf 1859779) (lf 1117015860944044043))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 7305604289999667413014) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 5973254153) (lf 64877763379250)) (node (node (lf 12013707411) (lf 126456722931776) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 909818389563260966) (lf 132504104607917) (lf 132504104607917)) (lf 6107603027) (lf 3211535)) (node (node (lf 120409073885339) (lf 8855473108646722584676) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622837) (lf 999903577860980798) (lf 16711622837) (lf 16711622837)) (lf 14832853197) (lf 1008900883591462956)) (node (node (lf 10805813393) (lf 104460584468488) (lf 10805813393) (lf 10805813393)) (lf 9445602264933595545776) (lf 61029942616135) (lf 9150395794262824747036))) (node (node (node (lf 42334217805837) (lf 8265096208204882935862) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741830492172) (lf 765696604417376282) (lf 24741830492172) (lf 24741830492172)) (lf 13758980291) (lf 8121147447)) (node (node (lf 10182981046450943836164) (lf 126457528238156) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550856883) (lf 101166881767472) (lf 12550856883) (lf 12550856883)) (lf 121510599237829) (lf 3195163)) (node (node (lf 15944663597068) (lf 134705074077790) (lf 15944663597068) (lf 15944663597068)) (node (lf 102816351084699) (lf 8191327255104513048646) (lf 102816351084699) (lf 102816351084699)) (lf 123710025195679) (lf 1008906381149601846)) (node (node (lf 15235063971) (lf 122052099571720) (lf 15235063971) (lf 15235063971)) (lf 8338874188302428700867) (lf 9076870067985174806694) (lf 10469687324))) (node (node (node (lf 385055) (lf 9150449853951027707962) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 891797395594592282) (lf 4228259887) (lf 4228259887)) (lf 112713566560397) (lf 1153058410315284664)) (node (node (lf 117110136283269) (lf 125358553464916) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 909834889216999492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332287348821) (lf 3260715)) (node (node (lf 1302559) (lf 891795194289242120) (lf 1302559) (lf 1302559)) (lf 7084401006900703232156) (lf 141302345490649) (lf 14227767307)) (node (node (lf 15369347237) (lf 7453232280287582666764) (lf 15369347237) (lf 15369347237)) (lf 954875284410613892) (lf 15168258218) (lf 8412553061706957799468))))) (node (node (node (node (node (lf 286731) (lf 9150539918246993887276) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 765688909446594572) (lf 125906229502117) (lf 125906229502117)) (lf 1630279) (lf 16175194343)) (node (node (lf 1433745) (lf 9150503897146556252218) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 8781442900588476366880) (lf 7449600047) (lf 7449600047)) (lf 990904631520952460) (lf 2105533)) (node (node (lf 12282159251) (lf 136353669906516) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 972886383511928902) (lf 34638307581975) (lf 34638307581975)) (lf 8120901719) (lf 3326271)) (node (node (lf 2080595991) (lf 909811792090447880) (lf 2080595991) (lf 2080595991)) (lf 11732412989545260630046) (lf 1153045214564909216) (lf 136348502523990))) (node (node (node (lf 2483101701) (lf 7822338320538517733428) (lf 2483101701) (lf 2483101701)) (node (lf 11879637157) (lf 909804097522712588) (lf 11879637157) (lf 11879637157)) (lf 4765294601) (lf 17181843694)) (node (node (lf 5436088337) (lf 7822338327135587500096) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446929) (lf 891802893152731172) (lf 62126769446929) (lf 62126769446929)) (lf 6510223439) (lf 3326211)) (node (node (lf 118759605141654) (lf 125358956118106) (lf 118759605141654) (lf 118759605141654)) (node (lf 136901614297269) (lf 7969876249829001691198) (lf 136901614297269) (lf 136901614297269)) (lf 122610379350171) (lf 810733698323546123)) (node (node (lf 1318945) (lf 891809487940616200) (lf 1318945) (lf 1318945)) (lf 4362584096) (lf 57731139018789) (lf 1080990363466727526))) (node (node (node (lf 319495) (lf 9150666023434607001652) (lf 319495) (lf 319495)) (node (lf 12550774955) (lf 999900282413105174) (lf 12550774955) (lf 12550774955)) (lf 7047159817) (lf 1859795)) (node (node (lf 12013756563) (lf 116561923440716) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 7305703380186586021930) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14698569923) (lf 3178773)) (node (node (lf 981871590655615122) (lf 136354743648356) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1531963) (lf 891820485338775620) (lf 1531963) (lf 1531963)) (lf 14832804045) (lf 837768490630152203)) (node (node (lf 123708011454621) (lf 999906875724562440) (lf 123708011454621) (lf 123708011454621)) (lf 1597507) (lf 131407143526599) (lf 8855274910680699322396))) (node (node (node (lf 112711552868493) (lf 1080963973643943990) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 909828290133966874) (lf 95119232770189) (lf 95119232770189)) (lf 981897982156300482) (lf 16577781943)) (node (node (lf 117108525670547) (lf 1026937269984608340) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 972874282441506864) (lf 1482805) (lf 1482805)) (lf 9003002017000365523092) (lf 3244321)) (node (node (lf 86322065875085) (lf 134703328591940) (lf 86322065875085) (lf 86322065875085)) (node (lf 855786745484361882) (lf 999917870841004112) (lf 855786745484361882) (lf 855786745484361882)) (lf 123160269275294) (lf 864793387331960843)) (node (node (lf 1351717) (lf 7305577262904345001996) (lf 1351717) (lf 1351717)) (lf 6778691653) (lf 8121032807) (lf 9150611967044938924060)))) (node (node (node (node (lf 1204357) (lf 11543429164) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 101164465651724) (lf 1368103) (lf 1368103)) (lf 6912925767) (lf 16040911023)) (node (node (lf 1695879) (lf 1116994970223034426) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 101165808025632) (lf 16040468655) (lf 16040468655)) (lf 6376005711) (lf 140753864720572)) (node (node (lf 10805764245) (lf 1080987063388209238) (lf 10805764245) (lf 10805764245)) (node (lf 100617327796375) (lf 111063023091786) (lf 100617327796375) (lf 100617327796375)) (lf 8120967257) (lf 3260747)) (node (node (lf 6375596055) (lf 891800691847462920) (lf 6375596055) (lf 6375596055)) (lf 106115691372703) (lf 15504023779) (lf 1117012562409111563))) (node (node (node (lf 4630618117) (lf 8855392017465150701620) (lf 4630618117) (lf 4630618117)) (node (lf 101166882275492) (lf 7305604288900155785236) (lf 101166882275492) (lf 101166882275492)) (lf 7047159879) (lf 17181843632)) (node (node (lf 11879587985) (lf 1080969471202082880) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 999900283486847014) (lf 132503030849709) (lf 132503030849709)) (lf 62128917192781) (lf 3227913)) (node (node (lf 85231410240267290920763402) (lf 8486529217773582450784) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515703) (lf 7969885257028256448574) (lf 1515703) (lf 1515703)) (lf 999920078253867210) (lf 85770967367708)) (node (node (lf 10625756950164884652048) (lf 12348686344) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 141300197744825) (lf 57181383196708) (lf 16643981319))) (node (node (node (lf 1630343) (lf 7822338321638029361206) (lf 1630343) (lf 1630343)) (node (lf 837765199746654370) (lf 82470352060438) (lf 837765199746654370) (lf 837765199746654370)) (lf 50032947060803) (lf 2040053)) (node (node (lf 29139004465171) (lf 119860458373196) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187619) (lf 7453376411968333201450) (lf 3557187619) (lf 3557187619)) (lf 48933972369477) (lf 3162391)) (node (node (lf 1286173) (lf 136355548954736) (lf 1286173) (lf 1286173)) (node (lf 34088820228122) (lf 999906875724660804) (lf 34088820228122) (lf 34088820228122)) (lf 1826911) (lf 954862082686615563)) (node (node (lf 8265006124671624773776) (lf 972886377069330440) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14161584323) (lf 131407143297191) (lf 105563585773596))) (node (node (node (lf 112711552966797) (lf 9150593966940080570422) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511117) (lf 7231979445490303877146) (lf 103915728511117) (lf 103915728511117)) (lf 42336231399437) (lf 8121139304)) (node (node (lf 14295474325) (lf 119860995244116) (lf 14295474325) (lf 14295474325)) (node (lf 29140413874196) (lf 882809992917844030) (lf 29140413874196) (lf 29140413874196)) (lf 47834326425623) (lf 3162407)) (node (node (lf 121506840682637) (lf 101164465094664) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107357) (lf 1071975465952804952) (lf 12685107357) (lf 12685107357)) (lf 53332690018337) (lf 1008911878707740736)) (node (node (lf 10773348923200854310916) (lf 7305604284502109274124) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125907840311491) (lf 8121098345) (lf 9150666010240467468316)))) (node (node (node (node (lf 1335431) (lf 9150611975841031946284) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109417990) (lf 855760900383555596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 127007486173379) (lf 62129856913457)) (node (node (lf 927837191354318982) (lf 9150593969139103825978) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226791) (lf 891800694129475616) (lf 12819226791) (lf 12819226791)) (lf 7449862223) (lf 17248952545)) (node (node (lf 12416458901) (lf 15301640278) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925158) (lf 12348883024) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16711950553) (lf 3285391)) (node (node (lf 14966595743) (lf 882795691481792520) (lf 14966595743) (lf 14966595743)) (lf 864796144299327662) (lf 1892579) (lf 1080987064931844192))) (node (node (node (lf 11074117765) (lf 12080300084) (lf 11074117765) (lf 11074117765)) (node (lf 12349472932) (lf 891794095449096212) (lf 12349472932) (lf 12349472932)) (lf 7047094341) (lf 811091)) (node (node (lf 1812127763) (lf 9150593972437638709312) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 891803991053746214) (lf 11879686289) (lf 11879686289)) (lf 101553901350691461298487312) (lf 3195149)) (node (node (lf 102815008792731) (lf 9150666047623862812768) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 999903577189777470) (lf 12953526453) (lf 12953526453)) (lf 999919527894007962) (lf 1116978477548142603)) (node (node (lf 123705863954589) (lf 882809985133166600) (lf 123705863954589) (lf 123705863954589)) (lf 141300197695665) (lf 1099004218327990436) (lf 9150359765465805717532))) (node (node (node (lf 352267) (lf 8855355989767643299894) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 7305658335394219212826) (lf 26941055082509) (lf 26941055082509)) (lf 120410416455883) (lf 2023543)) (node (node (lf 46732801187861) (lf 8855464088253328293964) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 909828291610361904) (lf 12550840499) (lf 12550840499)) (lf 46734747664404) (lf 3293463)) (node (node (lf 18143888187405) (lf 16442523656) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276715) (lf 909835983359918150) (lf 105015911276715) (lf 105015911276715)) (lf 52232909938767) (lf 12080021515)) (node (node (lf 6644097059) (lf 999910174259494920) (lf 6644097059) (lf 6644097059)) (lf 15235342531) (lf 1071983720075411622) (lf 8855392004271011168284))) (node (node (node (lf 918828892453732493) (lf 126456051843126) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 846771849111306380) (lf 882790196339834906) (lf 846771849111306380) (lf 846771849111306380)) (lf 42336164282380) (lf 136905775325369)) (node (node (lf 99516339626117) (lf 123159530176596) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 972881985465417790) (lf 99517816152213) (lf 99517816152213)) (lf 4353854988144777773126) (lf 3162411)) (node (node (lf 8117414157133615939724) (lf 891794094777597960) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12685058221) (lf 53332622835744) (lf 13690830859)) (node (node (lf 125905692565667) (lf 738667311682322444) (lf 125905692565667) (lf 125905692565667)) (lf 125907840311429) (lf 15973761226) (lf 819749695953223724)))) (node (node (node (node (lf 1597603) (lf 131952938975276) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 7453376395475658784780) (lf 15503581351) (lf 15503581351)) (lf 1035941177349128326) (lf 62129789796400)) (node (node (lf 2214731785) (lf 126456320278586) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 891813892295540772) (lf 35737416622125) (lf 35737416622125)) (lf 14966972615) (lf 3162371)) (node (node (lf 101165808402580) (lf 16643981398) (lf 101165808402580) (lf 101165808402580)) (node (lf 9076653868811560468630) (lf 122058139566174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 51683154083914) (lf 3187075)) (node (node (lf 12819095703) (lf 91264834125832) (lf 12819095703) (lf 12819095703)) (lf 860289795624386718) (lf 1859747) (lf 15033491552))) (node (node (node (lf 13221798021) (lf 8855464075059188760628) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702000933650442) (lf 7305649325995941199894) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 7046995977) (lf 2007267)) (node (node (lf 14161191059) (lf 136352327729216) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 999890383050244134) (lf 132503030833297) (lf 132503030833297)) (lf 6107619411) (lf 3244303)) (node (node (lf 120407194820755) (lf 9150621013826612281444) (lf 120407194820755) (lf 120407194820755)) (node (lf 1581241) (lf 7453376426261984362564) (lf 1581241) (lf 1581241)) (lf 14832853149) (lf 1008900880973791243)) (node (node (lf 12953329821) (lf 891820483057057800) (lf 12953329821) (lf 12953329821)) (lf 9445602264933595545760) (lf 61029942616103) (lf 819740899860201500))) (node (node (node (lf 81000833945388945089052676) (lf 9150539923744552026166) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26391299260428) (lf 7969759136447480545306) (lf 26391299260428) (lf 26391299260428)) (lf 14698520779) (lf 7986798679)) (node (node (lf 10537312403) (lf 9150666036628746534988) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 1071957878195994672) (lf 12282388643) (lf 12282388643)) (lf 119311307415701) (lf 3244315)) (node (node (lf 17594132365324) (lf 16443179112) (lf 17594132365324) (lf 17594132365324)) (node (lf 855787295844221098) (lf 972886378143219782) (lf 855787295844221098) (lf 855787295844221098)) (lf 123160269373646) (lf 1008906378532012043)) (node (node (lf 11476983971) (lf 6979977224) (lf 11476983971) (lf 11476983971)) (lf 1613893) (lf 62129454243941) (lf 119857237147676))) (node (node (node (lf 647215) (lf 7822338323837052616762) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 84669375315994) (lf 3154468903) (lf 3154468903)) (lf 121509793800333) (lf 9445854497302812229816)) (node (node (lf 7822230220957683957892) (lf 9150621005030519259220) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 107764488208452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 5973401685) (lf 3178801)) (node (node (lf 2214846491) (lf 82468740972552) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 123710025179297) (lf 123154362794070)) (node (node (lf 12148056197) (lf 747674510937079820) (lf 12148056197) (lf 12148056197)) (lf 1026932878448541828) (lf 130857051963562) (lf 9150422824656682041388))))) (node (node (node (node (node (lf 286739) (lf 116559775957036) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 882806691430170636) (lf 125905692565637) (lf 125905692565637)) (lf 5839052867) (lf 16175194319)) (node (node (lf 1695889) (lf 9150539925943575281722) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 882806692772347936) (lf 11879702699) (lf 11879702699)) (lf 120960037978252) (lf 2007261)) (node (node (lf 12282224791) (lf 1117012562409111638) (lf 12282224791) (lf 12282224791)) (node (lf 531458844581576726) (lf 999907981276201030) (lf 531458844581576726) (lf 531458844581576726)) (lf 6510288981) (lf 3350935)) (node (node (lf 4228112411) (lf 84667764260872) (lf 4228112411) (lf 4228112411)) (lf 106115691405495) (lf 1153045214430691488) (lf 136347495612427))) (node (node (node (lf 4630585349) (lf 918833285802065972) (lf 4630585349) (lf 4630585349)) (node (lf 12416508069) (lf 999876089399083020) (lf 12416508069) (lf 12416508069)) (lf 5973352519) (lf 140753663541424)) (node (node (lf 5436219409) (lf 9150503900445091135552) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 90166933454884) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7583965263) (lf 3350935)) (node (node (lf 118759605141652) (lf 126458467762266) (lf 118759605141652) (lf 118759605141652)) (node (lf 12953526455) (lf 882809987549134910) (lf 12953526455) (lf 12953526455)) (lf 121510733373595) (lf 918820090991050763)) (node (node (lf 35736342732817) (lf 96762392346632) (lf 35736342732817) (lf 35736342732817)) (lf 4362469408) (lf 57181383442500) (lf 15436144742))) (node (node (node (lf 581639) (lf 131953475846196) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 101165136936982) (lf 11745452195) (lf 11745452195)) (lf 468422745127436356) (lf 1859763)) (node (node (lf 14161240211) (lf 1080976068271849548) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 909828291207708714) (lf 1466419) (lf 1466419)) (lf 14698569875) (lf 3195157)) (node (node (lf 981886983952629915) (lf 9150666050922397696102) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638576050203) (lf 909834882237677636) (lf 34638576050203) (lf 34638576050203)) (lf 14832803997) (lf 864790088797028363)) (node (node (lf 12953329809) (lf 107759119400968) (lf 12953329809) (lf 12953329809)) (lf 5033746499) (lf 127008828350631) (lf 9150422815860589019164))) (node (node (node (lf 95118293049477) (lf 12214517814) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059277) (lf 101165405175834) (lf 103915460059277) (lf 103915460059277)) (lf 1679437) (lf 136356019617974)) (node (node (lf 117110136283283) (lf 1080980466318360660) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140413874196) (lf 96764003221552) (lf 29140413874196) (lf 29140413874196)) (lf 9003002018649834291348) (lf 3277089)) (node (node (lf 103914386186381) (lf 134703462613062) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559227) (lf 118754235842640) (lf 12953559227) (lf 12953559227)) (lf 122610177917086) (lf 1008908580172857402)) (node (node (lf 55528894275619) (lf 7305586270103599759372) (lf 55528894275619) (lf 55528894275619)) (lf 55531042086981) (lf 66528037642341) (lf 125354795368476)))) (node (node (node (node (lf 1335429) (lf 119858310889516) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 999900281742016524) (lf 30239724199971) (lf 30239724199971)) (lf 56630687883331) (lf 1080995317645164718)) (node (node (lf 1433759) (lf 12482953274) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 8191210140623480274976) (lf 11745452199) (lf 11745452199)) (lf 5302214727) (lf 17249018097)) (node (node (lf 12416376981) (lf 1117015860944044118) (lf 12416376981) (lf 12416376981)) (node (lf 135802505322647) (lf 999910180299456586) (lf 135802505322647) (lf 135802505322647)) (lf 136904298930389) (lf 3342673)) (node (node (lf 6375858207) (lf 87966299193352) (lf 6375858207) (lf 6375858207)) (lf 105015911309487) (lf 1876195) (lf 14630469643))) (node (node (node (lf 2483200005) (lf 116560312827956) (lf 2483200005) (lf 2483200005)) (node (lf 101166882275492) (lf 7305631310497920057364) (lf 101166882275492) (lf 101166882275492)) (lf 5973270537) (lf 974947)) (node (node (lf 96767761850508) (lf 12885606464) (lf 96767761850508) (lf 96767761850508)) (node (lf 12953460911) (lf 101166210678822) (lf 12953460911) (lf 12953460911)) (lf 62127843418129) (lf 3260681)) (node (node (lf 85232590831888008332066826) (lf 9150612004428334268512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 8191246185913173721150) (lf 16711622839) (lf 16711622839)) (lf 999920078253867162) (lf 85767678558219)) (node (node (lf 10625756967207516225552) (lf 118759604551688) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 141300197744817) (lf 125909316706469) (lf 16644104312))) (node (node (node (lf 1188959098322862084) (lf 918834385313693750) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417261) (lf 6272613645666841002010) (lf 1417261) (lf 1417261)) (lf 99739700883462732043010058) (lf 2007269)) (node (node (lf 46732801122323) (lf 8412724216084984234060) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187603) (lf 891806190077001770) (lf 3557187603) (lf 3557187603)) (lf 48933972254741) (lf 3211543)) (node (node (lf 18143888236565) (lf 134703328296968) (lf 18143888236565) (lf 18143888236565)) (node (lf 32438948806682) (lf 107759119499332) (lf 32438948806682) (lf 32438948806682)) (lf 53332690034775) (lf 98961818288139)) (node (node (lf 2617548835) (lf 999907975236206600) (lf 2617548835) (lf 2617548835)) (lf 15235326147) (lf 135805189808295) (lf 7822338307344378200092))) (node (node (node (lf 774704907479523460) (lf 123157516910646) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915460010125) (lf 8191210137324945391642) (lf 103915460010125) (lf 103915460010125)) (lf 44535388872717) (lf 8121139288)) (node (node (lf 12147925125) (lf 8412724220483030745172) (lf 12147925125) (lf 12147925125)) (node (lf 3557064724) (lf 891817192172601406) (lf 3557064724) (lf 3557064724)) (lf 52232641372183) (lf 3227943)) (node (node (lf 6936696433977169445004) (lf 891789696731021320) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559221) (lf 1071978764487688286) (lf 12953559221) (lf 12953559221)) (lf 53332689952801) (lf 1116998268757737483)) (node (node (lf 11611185315) (lf 828750301761896460) (lf 11611185315) (lf 11611185315)) (lf 125908377182403) (lf 16040878283) (lf 131951865233436)))) (node (node (node (node (lf 1597575) (lf 9150620983040286703660) (lf 1597575) (lf 1597575)) (node (lf 12282290339) (lf 8191210129628363997196) (lf 12282290339) (lf 12282290339)) (lf 113263053914246) (lf 62129856716849)) (node (node (lf 1140957193) (lf 123157785346106) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 87967910199328) (lf 16040452263) (lf 16040452263)) (lf 13893198023) (lf 17248952513)) (node (node (lf 14563942549) (lf 15435874390) (lf 14563942549) (lf 14563942549)) (node (lf 9076653869361651925142) (lf 130854232637520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 136354476007636) (lf 3309935)) (node (node (lf 10671579287) (lf 891802890870751240) (lf 10671579287) (lf 10671579287)) (lf 864796144299327646) (lf 15504007363) (lf 1080987063388209163))) (node (node (node (lf 13221601413) (lf 119858847760436) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 891794097059708948) (lf 1400875) (lf 1400875)) (lf 5436383241) (lf 811059)) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 8191246172719034187814) (lf 16174686381) (lf 16174686381)) (lf 1728595) (lf 3244301)) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515701) (lf 104460584615998) (lf 1515701) (lf 1515701)) (lf 15101305051) (lf 10469212171)) (node (node (lf 12953329823) (lf 891817184522125320) (lf 12953329823) (lf 12953329823)) (lf 141300197630113) (lf 134155788124324) (lf 94568469331996))) (node (node (node (lf 614411) (lf 9150503894947532996662) (lf 614411) (lf 614411)) (node (lf 26391299309604) (lf 828755800259641370) (lf 26391299309604) (lf 26391299309604)) (lf 13893214411) (lf 8121147495)) (node (node (lf 46732801122309) (lf 9150611993433217990732) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170915) (lf 101166881570864) (lf 12148170915) (lf 12148170915)) (lf 48384216432660) (lf 3326231)) (node (node (lf 17594132414484) (lf 134702926594110) (lf 17594132414484) (lf 17594132414484)) (node (lf 105015911276699) (lf 972886377069412422) (lf 105015911276699) (lf 105015911276699)) (lf 105784551419033653416149022) (lf 100064618528822)) (node (node (lf 11208532131) (lf 111057654333448) (lf 11208532131) (lf 11208532131)) (lf 14161633475) (lf 1108012517094375590) (lf 116558702215196))) (node (node (node (lf 918828892453707908) (lf 131953610063926) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 846773498580074636) (lf 7453376403172240179226) (lf 846773498580074636) (lf 846773498580074636)) (lf 43985633050636) (lf 141303956054201)) (node (node (lf 117108525670533) (lf 8855464092651374805076) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996881045) (lf 104465953521726) (lf 103915996881045) (lf 103915996881045)) (lf 4353827965996922093590) (lf 3195179)) (node (node (lf 8117414155484147122316) (lf 81369229328392) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12685058205) (lf 53332220182560) (lf 116554004594699)) (node (node (lf 12148121765) (lf 6272640659568023879692) (lf 12148121765) (lf 12148121765)) (lf 125908377182341) (lf 15973761194) (lf 100067101294636)))) (node (node (node (node (lf 873787397950718084) (lf 136350985551916) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503646887) (lf 891789697402585100) (lf 15503646887) (lf 15503646887)) (lf 5436399685) (lf 62129789599792)) (node (node (lf 3288473609) (lf 9150666026733141884986) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 999900283352629284) (lf 62126769446959) (lf 62126769446959)) (lf 16040714439) (lf 3195139)) (node (node (lf 118757994446996) (lf 123159932829786) (lf 118757994446996) (lf 118757994446996)) (node (lf 106115288719541) (lf 130854232637544) (lf 106115288719541) (lf 106115288719541)) (lf 51683154083866) (lf 3219847)) (node (node (lf 14966579351) (lf 91266444738568) (lf 14966579351) (lf 14966579351)) (lf 1581121) (lf 1876069) (lf 15033171979))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 7305676347593705472022) (lf 11745468587) (lf 11745468587)) (lf 7047159889) (lf 2023651)) (node (node (lf 10403111059) (lf 954875276960628812) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 91266445082662) (lf 12953460881) (lf 12953460881)) (lf 14698586323) (lf 3260687)) (node (node (lf 120409073901723) (lf 126459138850916) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 891820483728162884) (lf 16711688377) (lf 16711688377)) (lf 15101305045) (lf 1080958476085461003)) (node (node (lf 15100813469) (lf 909834881834975240) (lf 15100813469) (lf 15100813469)) (lf 9445602264933595480224) (lf 57731273252903) (lf 100066027552796))) (node (node (node (lf 95117487743109) (lf 116560447045686) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292645) (lf 8191120065332397817882) (lf 97318390292645) (lf 97318390292645)) (lf 13893198019) (lf 7986798647)) (node (node (lf 12147925139) (lf 131955086458956) (lf 12147925139) (lf 12147925139)) (node (lf 12282388627) (lf 7305766433879904206896) (lf 12282388627) (lf 12282388627)) (lf 9003002018649834406084) (lf 3277083)) (node (node (lf 88521223397525) (lf 134706147819630) (lf 88521223397525) (lf 88521223397525)) (node (lf 855787295844221082) (lf 999907975907491910) (lf 855787295844221082) (lf 855787295844221082)) (lf 1008928926708908190) (lf 1080963975187660854)) (node (node (lf 12013887651) (lf 999917870841004040) (lf 12013887651) (lf 12013887651)) (lf 55531042021443) (lf 66527500755045) (lf 9150593952646429409308))) (node (node (node (lf 81605370723245044590002182) (lf 918836584336949306) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 828755800662294560) (lf 4228243499) (lf 4228243499)) (lf 120960038027460) (lf 1121531563521802424)) (node (node (lf 10256632915856606773254) (lf 126458065109076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857885867424645268) (lf 999906881764573252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 66526426882133) (lf 3309873)) (node (node (lf 2214846487) (lf 82470351585288) (lf 2214846487) (lf 2214846487)) (lf 35738356244535) (lf 141302345490593) (lf 123151745466379)) (node (node (lf 15369412773) (lf 8781397853597086302220) (lf 15369412773) (lf 15369412773)) (lf 1026937276495052932) (lf 1957999) (lf 9150449846254446313516))))))
set_option maxRecDepth 524288 in
private def p21160 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fae2ce8bea8b8b17142e4864a98bb151c3464c5b87aa0f4c3254bd586ee0be2369c30501622f5436980fe98b32f5c1fd43b3876e0ecc3464c578976147262ac63f0cf5314e16982f887630ec43464c4f8b1e16c21a3c39907360db4627423d8b1616aa0c3c5450d19001e1a3827f0db21bd40c380070479061e1a38187025931461cd8c4f85b60d8a1c5c38b01292e7e0d08b9e989b183c2ca85fa9897181c04a4c49816e042a623c03d07f531160d6805d0d6a1b8a621cbd707fd31062508c28973f0a645cf4c3f893a106a61ec58f0bf530ee2ca85d697db2fb40d64c39879230de24e8416986b11bc02e4a2586020e4a50eca1d0b7e28921a4c2cb069130ce042808307310eb61d6868c98630f2420b4c2f87920fea616c01d07f930ae168834a98530a643074c078202301c0974c278342157a612c3450725308e24f8c218792107260fc2990731306e35b8bdf8d5a304a5eec17d029e008c0274bd987920ffa5ebc3cf079a192a5d5cc1317b22f7238fc29907351c7616482e88e371a3c5cb431b895611c2189c3130c860c6a379c0450de50856022821481fb00ec07e471982fe2f7a36fc27f0dbd040e14081028e2f05fc60d471582fe2f5a358c17f0d611c4e2208baa825b014c096423b80aa08ea097c053025d114602b84508827011c209413180a604c2080c043020103fe02180fe889f015c227405d80a2017211ec0550479114e02b84528d431c6c35046c98e361b2235cc71d0d711a7638e869c8e171c7438547078e0e1c62388c7070e251c3e383870e8dd71c4438b46e78e221baa352c7150dcd1a7e38f869e80131a9400446a18d42002234fc69f00111a7634e8008809f0274020804e97ab01145ea4bdd816a010c5ee4bbd82fa307a5d3c36917791a063268680973319345cc4b9b8c9a2e6a2d9c64f0b650bf632982fc921b012c48642238096088a270c65109c1042e024810a8b6f193c2db45b58c9e16d2273c65109cd138e32884e289bf194426f44e58ca2139217dc65305f50bfe32982fe85f3194c17c467b8c9a19ea33fc64d0cfd19f6326867c8833013420c441b809a106a5d1c653174d2dde1e88ba28357012c5bb404f8356013a60fc0530166053c0964beb8b36007a37cc09f17d505c634a862c82df05c4345816e8dbf01540c383470dbe04b2368c053068e0a040e9823d0df21c6c3688bff830e01141828bfe883b013420e46df8dbe08f22bec57d17f306542b246df97f21b7a381c7110e050f06341868b07750ee61e086850771307635986d98e3a1b6260dc0b101fd306600d84008d7f04140644213808a084a03fc6bf00fd305e1578094982b0ac404a4c138082013a10ac21500fd2f5613e8bd498230af404a4be380fe2f8c0804c0f8156303602582890129040e0c380530205302e1828002820702d4182810298131ab437c4bdb806e01ba5ebc04102011ae635c807e8de72f5c1094211860a0842377c041004a013a358c09d04f2000a108c2810007010400087110de60844003800317b5000602086b10daa000210ac6ef0429301e5f286dc8e1b002403f870d0d3d30160ce83148e131c1c38446bb8d7601fa601c28d0c4906ae5f681aa98031ab435b4bff816a03fa5fec4bd0a9e147a5fdc28b073108e602a823897f31c5437d4be9815609ac5f44bf78396161a353c6a70e1d1b06360807e97eb0b2c1754bf3865a0c525f8c2cb06950e5e041839697df0b2c17446f7847601fc38686f68deb1c7437a4bed8dca1ab638d86ac97d701145f54103808601fc5f1810297d7008c02746b58e3e1ad237ec6fd054d2fa601a806e97c31c7c37b46ef97c21bba5f3c3e30b591b0e01b80728d4f01fc35386c28d7b1af403f4001809e000407f46ff8dfe01fa5f2c71b0da12f8e3688be18e361af237fc6bf175203fa351c6a30dfd1b3638e86cc97bf010c012809d17a7013c03f8bd30d512f760c280fe8ddb1c7437646db8e3e1b6a386c71f0d751bc636f87150e191b4e36987150de12f6e07f804f17b31b3438e86a88d8f1c7c3634bd78de601fc35186c097ab074c10846fd80fe1bf45e9c71d0d710e5e019806e872b0e5c047839497a30b043164bcf8bda19aa173c0cb03ca0b9a5e6c063090d2f163298bc497970a6c1d14bc98a0619ba5e3c4b909a52f1616982fa97871934347867a97831934198867e977f06a41d24bbd8ca20b5407982fa8cf3193433c4bbb86e61a325dcc291049916c632785b0976f13f45dac4b909a1098e0ec826304992e361e88b8c9767194c199836f05f12ec65d889d908522732340c6910d012ec65d589dd085a272a5d7c36b06c51c0638e8700975b0dc43464bab887e109c4e84417809a105a5d4c7150da52e9e1b482d505f12e96046801e9747013424b841697431894316828d173f128404a4b9d8a82120a5cdc6930d012e66330867e81fb006c1e683cf01fa0bd43254b978c9a1a025cac08f03992e4e1d98b91815a0b125c7c28d0c1d2e3624b84648ac3194c0ff85b68abb1584048855c971715245c4c3790d192e1e2a4868c83bb07741264b858a821a32486c5cd16ed23c6063814491cf239c47884ff1219239e281850911cd2e0e32d866e97031304261801e96ff19bc5bec63305d12dee151862096f30b441bf834896ef0774147822296eb153c5b9c4bd0a392dc625584b111a1) (ReplayFast.packedGroup 6 0x331427244e9809a272c4d5804912f613a44e6811b131a35bc2b7804b009a266c024897b1356022c044832d067a0e6c3ad8d9b860a26da274c4e90a02141427587989af701346cd8d7b1379366e6bb89c7083e27726bdc9cb086a27426bbc4291aed2fb65f68c12968b35ec59f43b5809a2d121d8c3b507611a9e35384b49b3314441fd4d978bd619c26cac3430a2d36063388784948b36545228d81135929166ca842b148936560268d93935635f66be8b029b1f06a42bb4c018116022434c839a96af30043774b4196ae2d042228b4496af10ec5ab4d8b884a10c42178b5092c3259c21b89609b0b01346c287131b1636244e54d8b885a10bc4ee4d859b0a363c6c44d85809a2ec44f041199b0a04646c54d9183d20bba6c7c43108562d9a6c6c2111571362e6c38d89809a25e26c3c42b086210bc5b34d85823201345d889d1009a2ec44f0804d1762109c4ee4d838a820fea6bfc9831af30dac0a14977939a270c21189e08bb3005c00586510c9e0ffa08cc9771afe35e42ec81191365176621485d89af335fc6bc89769aff25dc02681191afe2c0c6c0c431162935fe026842b1afb110c5844d7b88862d125aecb5d139935e6026811913552d765a08b57886e2d5a51cc63305d525e64bc844108862d724bccb57088a2d624bbc04d12ee25d451a8443146d25de4bb842b086228e24bbc97912ed35de21189c09aeb16342d945d9823226b22eac5d90c7e175260dc02117a5294606d84cb0a2d27c60108c1b00b927b64f68a5102a627c24f6c155029e27b26b9c6390c6613d26b8c45d0be935be0268ac1139d35b6294856296df01b42434b6189761342561c08b01120ea41cd4aad83d216b2390c72117c5291602689ab085226ca4bcc04d12f210a44ba47a7809a01244bf842912f51e06026899108522632275c4eb0cff2b0433f432b8cc60cac694467f809a19fc5af8443139d19fe215842913c513ae1a187a715820124026804b16322c1c5228aad09d619fc33087810b7e2c72560c08d0112159255bcb6115822adc2dd8ac296c32dbc5af85bd16c12dbe2df85c116dd1e9e1a18d71011202342b284f91ada1e9c2068d6e9ae301340258661187535be2b8877c9adb01345834ce386f2338a65bc53d0d1908161028cb705f135ae026804b186b16342eb46f384f21bca60ec36b06bd062604d818902a6146c61a8c1d1abd35a60088017003a2e042714d67893e10726b2c60b0b2a17426b1c47b1ac30f2c2324d5f8166054c0974d5d80de01cc5c3c36d170d356e0c782850709301e1ec864a830b061405a814f180d33961b38ce49ab304ac28f4d5786ce1a326aac6570cd52eb634c8bac9aa7198c6a8c32f0cf918c631884d299db0c8c6764d4f87c617ac2d34d4d8b5218bc3364d4b832633fa6a4c17502e600cc0394d478b1a16c26a2c5e11a87162c2d34cb98b6616c401e8cb89a830de403682729833003460c4d3f8a2232d269ec6611a5134ee0fb82fe9a731a4c289867c9a6f14545cd4d3583d2095a699c4ab0c3534c6330867a9a5f0f1c3864d2d867a34a2695c4ad0ae134a6349867a9a4f145433e4d2583960f0a691c1cb077934862a484828dd7196c33646c185920baa301c6030dd61b02226c1e917dd112e225844d0e1932262848c889a3f032c17543078cb60c1a652c6531949334e1b88cd29a3b12ec2694d1b8c5e18d427a4d1983be07843254045808a073c34e4d1781de0bfa68ac0ab04c201ca689c19906b2050a688c1930129343e0568d0d832a0252685c49f0835097e143825f1a1307641264d078976147a682c2a30745340e2e682229a03061405a812c99ff0a4404a4cfd8d3e1aaa5f1c04317c53026604823899f7074c11c4cf9807a007a67bc59719eb19943254cf385720dc4678c06504e533be0cb80bf0215330624b8cc099db0b4c1bb82fa99d70d645dc4ce980b611da673c37d046e0d72672c38705b60d72671c54900da05e2670c4a1171d337e234857099bb14543404cdb839614fc2c34cd9897213ec2694cd78b1618ea66ac58b0b51334e15983c297370cfc5cd4cd181d60bea667c1f705f13336079833505f5332e349868c999314fc26f4cc78172050a662c6450b61330e148839a99830f4420e4cbf8d1e1a3265ec1e904b5100e31b85aa87f30fe40088402997700dc23d8cb987960fea33cc6790c7e16ca65bc6470b6932d629c84bf09c132ce25f84e49963014402a8c78995f07fc17e4cad8d2e0b043134cab8a1219ba654c6950d19329e32285b30b6200f41e683fa994b0dbc3464ca385a60bf2650c3f10b69327e1228bae993b13fc2694c9b8b1e17d264cc1c50779325e29d845d0a5932562c9801e99271a143124c9180a6015c35e4c8f8c720d3a646c69705820f0a645c2910731322626986310cdd321e31785a6990b03dc2724c838b26164400f4c11897e14b2156c2ad1821320632c866e98ff070c0da809498fb13e43374c7b81da138263cc2a304b131de06a815a98eb09142fb4c73823205ca638c58f0b6531be122835c98db0b2c1a74c6b80ae01442394c6986660bfa633c6550cdd11ce256847282b3014c02881a902b11af625d8520800b1af4002821298cb14ec2994c638b2a17d22c2c5370a82051400680708b031614341858098c3031416a81428317062c18280fe98bf050c0a380c70a59)) (q (ReplayFast.packedGroup 6 0xcf404f8569086210ac011811b0162012c60986a90d9a00c455f8a9712d62dac0c5817f0d622fb42bd868d166e0c040a784a514f903fe0148051016205fc3b080990d6e1acc5f286a10d72083c07f41ed8102005c00583fd00e601fc2cf824f0d961b9c0f6418d802e002c23e826e806306342778100800700c40268d7d00063624018407f8102005c005807107f6053403f40038236000a1a9c2a3074d0a9e5a28437087a2d6213ec22b0b65094e0b5868c800700c4001804d152601342218a9480ff132c06d400380fe08e401884430006046404e8023054e094a11cc5690471094e0268049149501fe0018031023201345818049009a29240bf80b1013a008c6c28c1317da1aac2b486c701b6132c6ca40038062046404e80890102013402580490026002c0a68155029e000c55a8a49143e29e40bf806f0286093c1a2807f17d209845518acf0dde073c13e8c0880ff004c0448143068a01240268a4900962ad457182530df2302c3548b2b0dea344c67d8ace800700c402680490886292c0188443009a012c55c8119029a00c4221807f02aa01340018a2084df136c1fd412d8a76120a001c08900260514001803102320204005807100de04b45f48261088610dc0268353076a11ec1378aa515a2015c18343b5888610dc1da4353809a1234244826f08f614a45a1426f809a2d52096c17f002602240a18443013a0134129835304de04b42448b5486a7094c040800b00e2022400981450a7605fc21b809d009a11ec294896115c22d0c34686b10ade12346058301025a2c84600872284df015402b8acd06b2302c5944253809a004c13c828104fa2b7c6898ac4825b05fc04e8023007e2f4a03fc14f009a29ea001c03102320134040804b0092002c001807f029a053c1298437088604b44f68a5514e201c4037847b04ce09bc53b8a5914a6015c2448a3b060f09f438c4253809a287c1288a7880ff01fc2b4803102320274011804d0092094c52482a782fe2fb2129c031023201fc0018569013a008c0268049088604b460986af0d4a06b40bf817d147504b602682511441000e345868500fe160c2a68587006204640658089002e004c005805902aa04b41b6816f029614a45ce8003086e36640aa809d009a2cf423589f0800701340248003149104b627c85110a2a1ca439687330972196427a407f8062046404e802301160224026804b06a60a9c096805902aa01fc1298239156a29e419e832d18262eac35483050db22cac6128d00825b0d4c153803102320274011808b011201340258049007e304c35486af0d9a1b6435284a7025a2ad45248a790e2e053c6808bdd17fe0c041a2839f07262caa096c031023202740118c130d521b64026804904720cf419b832d06861db43a8875b0f320b242ab8a3b060e05f4059814f06fe04b22abc09d0046304c35486cd01020134025800b016205fc5f6814d029e01bc52a836b03162fc43b344a7854e00c408c809d009a01fc4f68a1f02fe08e40d642a78062013412882a7143e110c51044a5811602241a8839286a70464065804902390a9e08c815504a201fc0bf8031013a008c044804d0096004c1298239156a000c0a1835306a22b3c595827d1815000e025804d156a05fc04e808b011200541b6837906e60934567827d1816000c5128b2a84a705fc04e8bec80ff04640268049148629244f3823900fd094604480810026002c0b38d7900dd01fe045804d009200540aa873106da0de4126873b147e09441298a41045628f2018c04d023226ac01886e3139a1d7c4c6807f139615a4026804912f605fc058810117ca1b9436b871112a202240408013014a06b436d814d02aa053c4b78983028a161428c868d0af6273c246855680ff0134024897b023226ac018875f131a05fc058810117ca1b944e580a5047206b40a6815500fe25ba11cc56f0cfd01fe052804d009225ec0bf80b102021b543518ba90096266c040803f001601bc127823913420a9c13084b1094e2694391827900fd08e6052804d009225ec0bf80b102022f9437286cf17c2012c4cd80890026015413e81d317c608e42528345035a050c0a78982854f0204005806f049e012c026899b04c2269413c80a3054d1d860aa87608f4b00a43b0c09900b91d7e02686e302362732371c04d0e26272a018c04d139600c438989cc8d9300a40a980da89e3036c274c6c90db9062600b800b0a7e360a018c04d139613a44d58119011a022404080170026002c2888515023613c437185790a6e15042a189cf028a0fec2328071130626f44e4896f00620622278c04d09d201244bd851509f215ec4e784f10cde1eba371c119009a26ac2748ac30ebd1b6e026804912f605fc058804b1336022c044803f0ec206b437286e317ca1b6c38b818b060226dc1d48393068a0d445de89828ec301346bf475f809601344cd804912f602244e887610bca17b43d2832d067a17543af871f1b352b0e02689cb131a0294024897b02fe15a44a886951586150434686250c5a0ec46d08be50dca06b46bfc1551afe25ba6d0c04d009225ec058804b1336022401f871703160c0438f89b69aff0224040804d0026002c0a6814f1afe01ba6cfc15518892b0e00b800b07f635ea3b0c04d0096266c024897b12a20cb43b0868d060a2b0c4db4d9d8c8a13926b7c54507e2) (q (ReplayFast.packedGroup 6 0x1b9e18b86e5832e02fc0a246e38a9e15ca370c3cb0b611b6e51c866c82bb06a40ae46d98b1617742d346d7844608c206cc2b70c55034e06980d88dab24ac4a5891d081a153c5ad46d3835215ca356c4b90d591b3e347862c8d9b193465f46cb8d0618b2364c6950b050aee34b82bb0c5906260c481248d8f193466546bb8cb22f2235cc65910691ade1f28bb68d6b0acc13b46b181aa3222357c4ff19011ab606a8c9c8d5700f424346a981aa1b02351c3f5040e16d2350c63509a11a7e0c880948d3b1794496468981aa0bba33fc1fb0b69187619483128bb307ec2db458583f616ca2afc1a90aaf12c42bb44f58352055a279c4b10c4113be06a84d689db0adc31644eb856a09da25ac4d3094f18e417544a58cb62082246cb83104111f60cf810a889f177c009441387c63512205c0b30d9110262188d76880f362c5a043c78a861612141c53d050501fe0cd807e876b0ddc668402980521d821d8c54916dd0d061a08d3887270dbc666433b8bba3352183c2971a050c0e0d0871e839f0b540e7428f81d633b20eec28f03b90a0e09d853084f304ec137c52f0c920d8a128c05300aa31b211cc4a105260252109c0ed09c9083e32c866a840b0b6c18a41ed86862e5a0ebc3430cf507563308d2c839f0da41ae41af8c8e175a0c6c6490631062e16a836906bd06266248126830b128461341198a7e1382080c5e90bc617b449e40ff88560a9a069c0d31761036606989dd0e262782069cd8712f1034647e83e711b1023625f852e8117166400f407f893235b203ec375040901ee19d867a80f3166c22d85f4809b150c1bc8ca8808b06741cd403f83ae088a018c24504e1004e32b866c800b15240bc40038092001400187a712f9000e0018005009210ac2188a4c80171514272400982c201c2002c003023229146c28005002600c402284290096267c08c8003148a361400280130062011408d87810026005c0058d85009a14441fd8119000629140028031008a062424185150ad210a42ec84f91b02103427784f309da002403c803f00ae014c4ea89850af60944346403f814a05fc24580b1007e1bfc18186f303aa18ea03cc119000629146c28005002600c402280a502fe10a424580b1007e275c02b807b0dfe06bc18283a28013000c08c80b11b0a13e45228005002600c40228429009a145400b800b0a220fec6c08407014a05fc2b4803f00f209e4141807d0dae1ba438b81ad041e002406980d1066e1d2a03ec003014a119c2b4842909161c3c30e84b4809b000c08c8a451b0a00140098031008a046c3c08119000629146c28005002600c402282390efa13bc2798003023229146c28005002600c4022842909f208e4275866b0f31011608d80b1009600fc00b800b009a014401489d3133a263c24783c702fe055404c804508ce0fec26585110a26036c03f86c50d9a1a741078716808b00a402880b102fe02640228760809b046c058804b13a626744c78971091e0f1c0bf804d134e01f408086d70e12104c2df89dc80fb13bc4ed8ac1031a046c4c7817f009626742ec808b011200542bd868d076209b40c2832d049a0e4c4d186d3137101360c6817f13a6123c02b804b133a1764058803f014609e406c807b0dfe13bc180830513b626e45608569180206b40d7814f073e1a3425289868063004c0028d85148a046c08c80b10006032c04680810096005c005807d07f6119426584db0a2201344ce898f02fe03fc4d3803104f2028c4b8807300e20de40b9852913b6124c277872081ff01f40058013002e0ff42c7827d14890136001804d0ee613bc33f404d809a012c25484ab0efa1e542068793013718142ea403180521464058898f02fe055406d86c50d9a1b64018812f13b614a44c3407d9b0a004c0028a45023604640588003009600fc233847b039e062c04d899d131e05fc0aa80990f4a011635b86b517ca0114080807d080e03fa04dc119005200146c28a450236026c3c0817f0472367a0c5c0050316000a0e7c051031725c42148972830b1a24342808100160dac6ae40d982fe028c5f140458d9e011435d407f81621ae43628a5080f71b943708be50d7201162058100802735ec002c0030232008c6c28a450236004c03d809d008a0014609842b084a012c55980230162023404486a90d561b3438586c700621c5403f8abd080e102c233847b0abe2aec28c844e800b001404e84310856109401180b1007e2d3c5538c13039e1aa435581ed0d9a11ec38a8b63080e015c34f4005807e0014215843104562b9a002c17f013a02c437c82790d521ab436686ed0e2a10342058004808b10ac2188045145210c4215804b157e079404e802301b1011604e84310856008c058804b007e061455f8045154d061604e842b011a02244f986ef0d521b340188565144d03666098155004602c401f86a90d561b34363871701b20c0c174404580a2011203dc42b08622a5a022c1cf008a1bbc2038cfc808b073c02880970dde1aa436686ed008a0404204807b0425004e21584250236023404480170026062c29b85410312150c2bc814508ca2a445a68a73168e13bc28d8184831714442b48425085610c408d818b15ce2d3c21584310102012c0058abf152e09bc0a68155145232ec037822b16c609845538057091e0c1c569426f82fe02740118bec8317) (ReplayFast.packedGroup 6 0x238c3378dc490b7216c42e414b897e130c0a54db78a8e2e046db801e9bbb06440a54d9991c636646d94dbb9b7622f26edc01f026e2ffa6ecc0dd0d7d375e0c98c249bab0b4c67b4dd38c1217da6cdc36d1b3537462f288429b9f103448e4dbf8c0a17da1eccdb91b7e0f640ec87049587077456147118e2209324f7ca0d0ade27ba6e6c56300fe372e0d0835e8cff04e433f4287850e0a342fb4dc98b1e193c6e4868d0c4632e464d4dc986da37066e08c709b8f0a1c1264dc59b3224145b0892a9b870b5417d4dc18b1e32e46dc47078796007a382c0930499180630087070e0936fe2c785f70bf6181c1ecc3d908c936666cc88e09b7b0f5c232485b8a1a216a689c0831a2536ee451837f10f136e62c78c9b0bf607646d346d58aba1b526dbcd9f01ca0db409b80c9022605ca6dac60519350b7633282dd0c9536ce26b89049b6311f408e4daf8632030c3254dad8852110c4d54dab8272302a6d4c5b30c8e0be26d3c5fb0c120932071c0e3003d369616b82d9003d368e601866e85bb0b746d148059022141c4024da385be007a6d0c319062a0a440ce8398935f2c1421889ae826704cc06e81b102dd367e2a38b81003e03942704d9b8a8632a236ac6d5127136661f089049b2b01b46904d8b81d60bfa436c64906292176436885c91bf12a446f4d6b8a861c3a05dc0bb017a192a37cc1bb0df12f4e2a48484975b163c2c24ac189522eb233fc4c70a5d0e2e570866c84df0de42c782450bee19fc1c5813b0a7a09bc1b0829903420d1a1c5cac107152eb61f0850716952b06122837900da07ec13a467f8b1e09142fb864f175a2b041c5864f048a163c2fd85f7093636245e986430d46350422d8cc317da35ac5c7438b848a163c2fd85f7093619fc232438987120e2a560cd8906f204ec29e826f06c22b045cf4bad8a862eb25e9c379175e0d7409a813b0712025400b846517a60ebc6a04d8986f2018415c82729b0f00d40394d85977a23aa6c1c66f1b03196c43b4d7f99de05ca6bdc13b0a6535e60428083073535de23f80729adb06fc2c346a789121a9a6aac3c90831251e2f0894697072e0c4344d4585160e6a65fccbf0cd534e666682f8908b206c0f488449a27021c2b34d038d762452680c54719a1022e2cb808a99fb07a42d44c138b32304a67dc3eb09c933d61938a438d2e290a676c37d139d200e2818509100533460f482ef05d2032c31b8c8909c933360f881fd003d207643b89a51039332e28188ea99871a5c5c3470b8cb2196c431445188a21c2c3594cbf8c5e16a2002c069000932760f4833a992b04a40b94c91895a15da644c3dd0b5518e631c851e990b178466a4c81980214ca639c1ff066e2e8a628c3370769312601b8176984f190c33d4c2586c6330c1af411b823631ca60ac3e1176d304e10c85d6981705cc0bb80a900e53026007801d07f5301e327858d19e923a610085b690db141c436485b8a16216a471c8e30a0e143447448f397da0d72471c8e30a16301a090ccef0241238e471850511e5301e27e890e91d314044744c038cb6195c43a4c01893215925ffc35f17db0b84171801e90c3196432d88609753151c5d44a7b81da29ea5f2c4f909cd2f8e32c8a54939f19944e74be18bae174c5eec49f082d2f4e3278b869753144c5d44a45854629125e6c4cf0ce12f262c685b4978309541774bbd8cb219b25d8c15f02892ea607684e696df17ac3354b558a262e6a5a2c4a919d12d0e1f885b0968313e42b94b3d806602ac03742138a8e084a594c5930b612b9e2a280690e312b8e5c1887295c3195c32c891695bf13e43354ad38c8e0d72568c5eb0dd52b362c981f30b65236e32b88da958b164c0fa85b295872ddc2ea4abd85b60e3c1ae4abb83ca24b41d14ab98d822e0c0658ab389f21382552c64d05b6198c32549f1853627c254ac3e30b4d241e25d84b9120d2a462a48bcc94f706f40bc440388060ba253bc03d07fd081610f820494e313fc4884a59815201ba2e8c6430c8e17423b3c1450ece0d8252ac5050cdd294e161862c948b0e9c522825c94a316dc2d983f5192929160aa82ee94870b041dd4a418d2e2f4251fc1a9074d28f6601862c9477199418c4a3983ca16ca3d7c6650f5d28a6295864a944f0b0c04a4a2583d21a224f9c68f13a927c60d283a693cf0b0c60a49d58cc60cbc33d49cf843e2fca4e6c1e905d1269e01a8076934b07a438e42798a7a0db413c49a387ae301a4c7c3670d8d2616341862492f31a3c312497386ce0b6c1c3835e840b1994102425b80b6096a23ac05b08e925c601a807092c30adc138492d853609c2410c5df1aa91ebe10f85d68f4f1a5427647a583ca16da3ccc0d5094d1e5632c88ae8f271a3c276478183ca0ba2253c4a709a91df61f384d68ee706a425485768edb2ccc596841f164919fe1e5867e8ecf0514628476191622dd4457475f85b60e441ae475b975e1d461ae819902891d2e14c86288e77014c0288c768e671dec648878e8d6b0dc435a47318cd61cb632c865b10cd1b8e0d486e28e53198c5e0472381220e6a390c54507e6321238cc3f3090d1c5e148871583320e62389c0cb17e91c4600c814a8e1f1934348868c8c7318e41744709856e09da37cc1b101291bd634a86248de70f741d846e1825631b21ecc3d90dc11bbe2f6866c8ddb1344374c3dd0b61)))) (q (q (ReplayFast.packedGroup 6 0x2944de80230d9a00a42ae85690a1e344c2b38e3f173e05ec0cf819b133626dc021897b13060a04029802f135608ac3688c7113420fe42f88482805f09b46b1803700e6272423386a680531a3c3168625147a181c30280031a1e263428c80b30052266c1128e3f132e132c26e856512ea05ec0cf819b005e25ec4c180b5029e13c409740b38d1e18b4001855b016500a6347862d0c4a28f430389cb0006343c4c680230052066c059c2c3174100a64c1802908ba17bc2f889a103a6036c26e856512ea0684059814f0dbe26da06dccb907f100a6299864103ad008e26d857900462724244855d0a3214f429d852507f2260c6388c3d02fa00f45f4825f07f625bc1a283c502a2114c3788130800f000c34786250c0e28f43168d0f0c0a1934153844315260274003868d09b615e471f8ab50052158c0c2817b033e2cac1088a488053008c04e85190a7a14ec29283f914f231c461e817d17d2097c50f8345004205440988bdf0db9008e23c85231c1d001e001868f0c4a181c51e862d1a1e110c54982a70d16145401484cb09ba13642b2855d146a067c0d0819b00462924595853314f202c42f8814f159e036c00386c480531a2c001868f0c4a181c51e862d1a1e2a4c72083f908ce09a4551802907fe0f3c1e58483003a17ec1338d5c8053027401d8037146a287c5ab80289abb0fe4347864d07fe0f3c1e584831b4e02ac6ae4269807a09a41ff801d079e0f2c70083691b4d3906347862d18e208ac5814e3f844a31c44ea82230c77003c00e83fe8b43168431d4e3d843e08ca71dc21f0461313662685f89a5f1a1433d49ed88620a9a247c48f1a5d27964f689e4835f190c0d74e098cca087c2eb8647062936761b38360991312dc31a8c8918a5362e0fb8d8a994315141f88d9d1941319600d84c518ca3824296428b86d609841458363033202525ffc01f02822ffa71cc58f003609141718c75187a2ebc24d814108c938de122836b00620bae13a80ab00e10b3e2c981f51941033616780cd05d538d60c1804e92d325544b4896a9c670a642fb4e318396145a4b4c42b12d138be60685d29c5b18dc1744e2b827625ca714c24519c9389e03282769c4b088c1164e2391f2141c4974e218c9e19445ec4e1f83ca2fba70ec0ab02f124b61bf8b79074608dc4964e1b80c209da62ec65106f2317270cc1e91a9930b60078c2c9c2f15141f884de850711741414e15894212646314dcb8336372a021c0410086011c4bd4015803a0054007836d11e5384e32885390d1928a651483629b7f16546df4c538a8e1392517c32118a528b63028c6290db190443649e593ca28bc0a88a2c9c230dcc0ba4d199a320932707c4991ac1383628c81449c1734645dc4e05801a3812704c19b028527a602a805313d1381e2d78e009c0b006c1fe4d6b86f235aa701c0f305fd380601e820a98ab0ce40ff8e0105f21a1462a85b29c03191c2d94dff9b4a007c06f82fa873b08741ce4cbf8bce32fa6fec53d0d9937563298dd49bf716542e9431f86de0c7a6fcc4630a5937de19481bd07710c7e18f8c529beb00f43834df380922ffc05f801e9be317042de8b0884a706440a1416d82da094a6f7c1650289078612681e10be937b62c785f6811b14e40464de38092378a6f5c381074537a62ca8c749bcf19241af4de5889217d263dc54718f5378e0de80ed023937860958bfc9bbf10945a74dc98a8e2eea6e2c4f91b45370e19e81249b83191c31f831898df0dac63741cf848a073a6dccc75048a2b4a5e9c06d17a5362e1bb8d8a9af714f46bd403186d600c233fc53d0cfd349e1b48dc299b7198c34883311a4d112e02b844a8dff010c37f4bc18d32336a15ccbc1074d0aae15c82ab0129352e0fd8d74999f0dd4667497780760fea384c511023104ce2fb81dd0bb5005e00b813306f201b40fd8708880f101c4bb431d862e089c18e4cbb820a0c625a1c21b0e2923a63208643019104ce00b858f168604ca158c3f511d104ce00b8d4b159a163c2d885b307ea36e465d84570562000c3838133012a1be416180ae85630ac430486289a97005c2c785b1159a000c1f683f506da15246ed8bed003e037409b836302ee05cc031847b1a96181c64d4017975a005a6dbc58d1b6b199410f8be09b5716441f785b090bb247427e8904832b16dc2d9859107f5005e0ca801707b31a14316401790ba005c1ec4d9f87ee23a21ecc5470b1e16c42d983ef07ee07cc1ec80031b3e007c26e8daa9b330c4c11285b31a2b191c31f8316832b0ac4161885d002e163c2d885b307de0fdc36181f307b236e423080030a8e367c383809509ba19fc09c819502dd26be677811c90bb005c6e046d5865a08d21adcd750b1a087c1ad8201185d19560d0839886b719942eb40178b1e16c42d9820103e6005c1f7831180062fb46db40178c9e366c2c78cb90b66080400b80730b6217ec68a80a906b60cb416d8517046604941888c5886b7193c6cd858f197216cc1008017194e16c42fd8d150c5a1a0c6bd8db5035608cc47183fb07920db41ad811b1b461b521adc64f06b5005e327858f197217ec64d82930c0e16c42d9820107f6005c6da86551b920db437c8175026a02bc04a46559b3617ec1fd83c9002e1be432a851711c626bc58d46558a7a366c196835b02de032c4718da31b310d6e1ad8c590caa) (q (ReplayFast.packedGroup 6 0x225403e803d003e0fbc44985eb07ba16b203ec335174e0e4c32480f305b21e7444e864306822254101801f18f622040f2820900fa224c3e0c3e30b8d082619a8ba70f3a03cc44e83930c92190c1a0889504060b6462987c1003e31ec44087f900ee016c1048dab112508262f583e31435080e4548209040600f401a888111261fe462983e30f82016c5034e0185ae0e4a61fc663187d37ee2a384e69be3088c14b82890c512bae309861915d537be2e68b7718c5227e2f4889e9bdb145c186c8e316350c161868daf0609376e1b5835c9bab2e042724dcd87ce11da0a3c14701910f5e1eb83229b5f192c6c5c4c71b1536360df85431111362e262801e87af0f5c6ea4d7f866a0ee26b1c579093631d26afc8e7126a246427d89008d6324dc4a688470d62240a6aec0870106159269dc59d048617da3e6c36b048a09ca1abc3751a7502ce0cc835701651f263e687c8830f19440c34b69963e37c455744ff906a13fc4174ae596d218545724d5188c214c42998b9f0c8a17f26a7c6450be9280e02a80511405344634a85411a1f18b424180ab17b534361228dec99f7190c32385d297b7120c5ed847e99f314443898118998f0df45df4ca58c0a18925b0c5eb16c1326624d8464950b183463141ef83de07e400f47cd950a1f320abc15712092a661bf8c2a950b0dfc3df4a81950a2a0430a8a98950b18643098a84992b03041e2402d805a14ca632c0c5029103c65bb8bdd0c8e17d2070c0e101e2007a4d0c33d134100a6214802888b3116463249478c7a251a63dc54519f5304619b8d8a83b7076c703499d8a7230420afc15f133927a602889e898d312646e64bc186da376a5aec2df1b5d2cfe33085d28c0714445e044e996ee120a01fc03f0465102e6af84e908150026054800887570eac1d7868c831b19040c6442f831e180a134cb3f04d210bc213842113812cfe5ae8b3f087610cc4e54b3f967e11044de49478c7e191c4a34c4b89fe2ed25b0c66b0c5e353a28ec4bb16c2337c28e4c3f8a263542619c3e51769306e1bc86cc97bf1a4433d4bb18a2231ea5d7c0cb19292eae5bb847e974314541a1868096af06640a3435b86b6351a567c29704652afe34a85410b05055e06a8156812f0144020809718350c8e1918dff01de2f1255ac05b04b9266e34586830672266a553c5fb0bea0a4c3074aa38d323292549c54509bd1bde02a86f694ff0a541114a79895a1882529ce2d0b5129461f284d6949b2fac2fd499587ca0f8c46046238c461a3206cc68f01b100b60a18149033614b2010c021005600b44ca4a4b98b6105a524c019003a302452883fe946b00ec6214a27815201d250fc037188527260ba803302e5123e02b848e9343071c0924025866e14fc07984e10c92130426180248eb70dac1228e3904de1d6a4cfc0b90289267605c81910289266e61382fa864b0c945e2494798b6106249dc5fb04ea126c6b141018202167c2f585e51275167e08089410b3e04044a34997803a093414980789323320c2da498d848a0dac13a497f8d2a2e124bec4c11b6925ee3028de8927b182462548a987e6002a44ec36f18d1223e169832301de0bf2444c37902e5200e1ba81f7145d1c4628586708dff206c40884ad10011bc624c8d0c8dbf153c48d46dd86ce0ef2368c69906e63262362c2c90f0231c2353cd7f0239171e2f585ac8af309142fd456388ba17ea291c68308fd143e0c887111a4e02e45d844f18532344226ec0b91bdd0efe1b983be89b700dc383448b8c1e126c2fd448988ae318a23cc47b0d85119e2e385cf0c95114e2ca85f10ba50f160ce810a86a30dd45e2430580960c343258bd701862e0426442a797ae33e2140c0ed198d09b62708c7b198d09a613489c308562d2a134c41f084a2762133c56f14fd085645d889d06fe21d2108c87311720dfc44d403f807e08d20e9c8031025036e1b580da830b22a43e580d5104505fe2a4847e82fb034449e40b181621bfa0bdc199019104c601b8e20825f04fc0c541038c0a37ea06dcbaf03320d7205ac3e319d102ce0628142814b217c444837f11550286447886706fe22ba021c68f03d900be1a88c32804b333417e40078d1e18943028c3f01a6144c34786250c0a30fc0038043034200940508431085226e43168a3d005e38fc4ce85bf060a27cc43a40438d1e18943168607147a000c513402580861a3c3128605187e001c0128431085225f2012c0430d1e18943028c3f000e0094215897e80871a3c3128607147a000c0cf804301290286001868f0c4a18b43028c3f000e009421580a113760b0c5cf40a18d1e18943028c3f000e0094215862d01420c144cf82291365028634786250c0a30fc0038025085626cc001868f0c4a181c51e862d0c0a30fc0038d0f004a10ac4c8817f014a122c16182291742267c0cd89890502014c081840d04290096001868f0c4a181c51e862d1a1e277454b809d162a02845d08b9f033e066c59b8a4d14fa02cc1158aa7004a2eaa059c62d060a08a455f40a18d1e294a021cd1301661592017c68f0c4a181461f8007081200a45a7842513b900a6215841f138d001e001868f0c4a181c51e862d144e001c5ac89d101421a3c316817b033e06845258b31161208a46c640238a2a1572003c0030d1e18943038a3d0c5a343c302861101a6001c4e5898d086a) (ReplayFast.packedGroup 6 0xe33488b3002e351c6ba8df5007a163433280031b562f841108de2800700f42c686650c9e30241fd8ca70a2e0f2461a8c0701fa000c18481229beb37d44594e21810e02440e64df59a8e16341f68db4916717ac4598df48d3b17ac34e4e0f856e00c2703cc170a69380615b82451a8137fe570866e99eb0d9c1c38cf494f70dcc53d4df98bd637d62f2893e83c307842fc4df1805a02e42994de38ca22a8c16e4ddf848209c26d7c38f0722025207dc0fb1b5d0fce2a283f309c2137c1f580e087e715142608aa301c20fcc2734dd58aca066c2994a1f88fe287c2414dc98df203a408e4db9906a1aec41d48b38412040e10f86650205052605c81488dcf0b6c1c386e712e520e641c86bb106122b645986bb115913c60e484f09b5f039c3fc4da58bda250a6c5c327057e0ee236ec3870db932ee16f8cba9a07340c4984205870e0c9c1024d6d842e07c41184d6583fa223a6a8c36b1b7134e622d85229a4b118c2bc4d23895a33a267fc33d190d32b63028cac99c7072c66fc6950a82161a666c4630be933261bc896099670de4036854902e9314e34a8c52991b06944444c878d323492641c60b0c1a025263fc10115ed3186396866e97cb182c6b2849718c52e56094834e961b19446e4412b897a04ac2904147820a051a012c51100492bee1ee80cb17c9002e079800a88df0aa415a809488db02145ca42ab826a0aaa234c46d08de11ac2348a0688df2bec2378a0a88db2834586846d15f9317e2a7857484eb0de413a497d8c8a25f2629c5470a2235b25e3c2bf178d0c1605580748007000c1824c498006375211cc00304711a7e001869e9883000c6d74c178006362a1ebc00307ad07be00181ee81c3000c0704bff80063542191c0030645279e00189e6949b000c5264025800600924c8c00313211bc600186f09493000c524408b8006022a49ec0031279136e00184da854f000c1534bed800637d2278c00309e10a2e001828a85bb000c16e4beb80062ffa5f3c00319052f1e0018c1691e7000c47942ab80060aaa5e0c0031bfd2e7e0018bc08df3000c37c470780061c1a1c4c00307112e060018da496a7000c6664b4980062fb25a2c00319fd0ab600182ac95bf000c63f4ad380062e7a04ac00301292a8e0018b808113194c0444a9385aa0cdc66749f184ee27c46714a7590fe31d2521c0d5178d286e62f85309433194c1698a4a93a304a411b8c6c8267165409946c786e6152436349af83d2294a13ac06d04e9260e643866c92eb01640b7496f91c619aa491cb531692146c53a404986d6012244cc64705b60c0c2fb4893848a2b4c2bc4891850e02ac162488b88ba158c2fc85951881220e2508564803f000c6c58df9003d2206325887f80062faa430c0df109f000c69c47fb800607c4666859b1b5d1fd60e681888f8701843e647c187d62a4a071c00301ea038a3dec33506de1e8634c8d228f3b15045514785931626c42b789ac8ed3192408c47578a6e32a22a9c5391965102e28c8464873b1924272439383fe31c21a0c37904e109de1bc806d04ed083e0758d2681f303e41bb8c530407192417d40ff8a223322044c36912fd02061258362809700ec6244049848a327c1b0864705b6068438f8c7480170cf4265836f0726227407f81fd178a0d5c321864705b2079427c85110a26002c66680f10092012c04080891bc61e7408e806f18c20694101820f0f421e142bb85730b5a107c21b85530a9e260c4ba840b12dd083e02582030cd6196432d8756840708cc2eb82c10201002e07f8513067a0dbc5e28e01041e080c1ce800b041317b42f589428017083c19e836f1c022f1407f85130a220e4c3248c7b04060e7444e81fd06ae082400587690bd223741f183408ed317a449a439d867a0dbc5e28ba70582323452181b7073a08ca1a0c5130952207c67487f08017002c19e835701fe144c44e81fd0726192463d82090a221da2107c33d06ae22740fe83930c9231ec10480ff0a261444005820f06821da649788d7122620543f28b4507ba139429c8de112450d0607f8513113a0e4c3248c7b03ca2f9c470420f913a07f419e83570726192463d820901fe14441b78bc5041e196432d886110c6213c3fa87bd095202d2107cadf01fd080e0808df1058208ca014c02913ba377c5ac40ff81e60cd407f8049024503fe079889d072619242718335174e0b6470086511bea0d5c32386430c9201f62fa85fb05263462005c6030726190c1a0864901e6227419a8ba700fa080c629800b06ae07fc0fe807701fe226444287c70ffa0f8c254805b143103fe079889d03fe0cd41ab83930c92080c272853909c613e40058c5300fa2e9c0f280ff041e1da42f584a90f86222c3fd8b7519d2153c66f47698bd6220a107cba703ca1924079800b09c613e40ff820e81ff22442f580fe841f03fc107888a81ff083c3e0887e805303fc01489d084070cd4079835701e6227401e807d07260b6470082030ed21fe6001801e8ed303cc44e803d07ba0e4c3248335174e31ec1f7888304121fec2548ce90f85080e079889d007a0f7403e8335174e0e4c321834105b2192470082030ffa1da400f8c7b041222145a287c6840703cc101889c84130dbc0798335178a151c60581bd135d080e1ee81e50b8d01f619a8ba701e60e4c3218341113a079416c8e010f3a))) (q (ReplayFast.packedGroup 6 0x207c470825b0fe11e76126848a8dbb0eec11283128bfb116c2fd45dd893217e22e7cc810a5d171647b8d1d1241159e34183b71c21117e2ee85e71295111649c892b0a9e2472220c8d511ed10ee47783e1119d10961fc8028883f146c4eb4407883e101c2228439087e2702093c43b024e109421b8b2a88772c8c4da842b1641107e203841f087610cc4ee441f938e11045a7440980360ffa203c9c3080e10d421b89e0880f276421e8b66875f2f743124127936e107c4dc400b8016049a1b7cd090bf50bd66cf83cb05e90cce2ca865307b6119c2e7833505aa34642fe430f96ee390a185cb771a16326a17acb811c0d080e10184e28397116c4f6418b831616f42df8b0a83172aa42dd8ab0824f049c1998235113a049c18f8bb305ae0b64323833317460acc1578dc7031608c41118def005106de2db87071879062e38385fa824f29040f8889d06660dbc0938c870466062c28b88e303962fcc0e381b713da006c12f803f03560a5c5a5425f99060874631845f0129072e1b7833303e2062c0ff8e3d061d062e349832b03aa1022093c1ff113a0dbc560825f024e072c0db88e313da0afc0698be11aaa04046bf412784be2b04157822503ee22741998dc3024e338c17a830b0d320ebc471840719de21fc0c58d0901a62ddc2fd440783fe29fc187c10116350c2e199825f19c6370c15781f703e222741b783bd1ade067436e8bb906162fdc2c0853716962d44305856686170ccc12f812705ea194c0ff8dc306de0ef46b7830f146a07c444e8ce314322b04471840684bf07fc5608225057e07c444e836f0ca6145c718879d0d321ef418583f901be0bd44f6887f04be00a45bb8e3e84bf21fc525864100522ddc2e284150bfa0e2412f4e439a1617f2720c3db1c7f342c2fa4ac1866607545b68d5515d124d65b888dd12022b0449a454b88c6152a70dc5f108b60baa6d6ce1b1a15122e24585f690a336b4428429385260932716c48b16952d465a58b8f0916166c5d24b4b90fe17da4e1cb511696110c4e145cd80760ffa19ac5cd1a150c2e19a836f06160ef270dcbdd0b92316a6ffcd0b07b52c6e1998b1a9aff2d444f0843716cd2fce19a836f190e35fc28b8d6e97c30abc04a841501a5292e52585d694ff19945f94a4b98b62e945254a1985a6194c50c8c5b17490c2e17d830b023910261198a7f077500a6204802896db37fc5b68443086a26a25b6c9b3086e2c02574cbe11c2d2b965728b6d15d2185c5b34e1793662c542158b088dbf1b7c49b4e0781f60bea36fc6df1251272e5f089ca9bff2c544d6843d15f9377e1f286a18d42169a03dc66100f52b7e56f89c8994318c43354593980619b21f8c5110b250b3e65083f1059e081c6244d6d855a386c04a4caf866e32ba315c9e70c55325600e82b703de0dac6ef4c8d87621c1c6ca4c7b82523232144c2890445292620c83d309bd218616a886091270c846b6400b86de002a2c8c36b1125116629d845886131644184430b8616325249dc4c118f5201649d85f6891f011c247426d801e29220a5c14b04d9074e0e9880493972c04584841f1629002e19989cb001513ae03284ea9beb0f6c32085d69bc72cc44dd8425164d374610e82a9045d36de5eb803b0801130e32484c309822d4c17e4dad87ca213243ec3e507c621f26d5c5050a1623aa6cfc1fd00760bfa454c64918f622a26ccc0fb16a60bfa454c2d701f622a45c049ed866e2e044f64aeb8e5a19b2572caeb15c934ae2a68d2a93db2f0400c884e90d727b44354d6f824a338c1e24861866e0da44308d26913b07f4077889c99ff0f743cc4bf78d322fda1b8c371056633fa671c127016e0492665c64118262a8a662c1990e3d29c62ef821492ef25dc2848a7097ab04fc7034873827e21cc29886491b9521ce09f85328ab7000c43985df10e903d62ad89e681c703d40fe81f101c503d61bb8bd505fe03d45c040e386ee038c5c082fa885f12542174ca790de1aec4334c7d867a08d25f3cbe704e1301e0f283dd0b6d27b635d8864939707fc70149bd8a8e0dcc07681bd0d4d10264f68409137a10d44e54be19b5a26b42188b029777144467148e58a0a142c47248d587c2235226cc64f0b5e13624a4c087058922ce146822e8fa700d401c81788bcb1be40bc43ad8b1a30d41e48be08233279c31640038bda179400188b3189e0eb46d58acd023225221fdcc4b10610eb62f683ac87ef313c2c78665043e30d41e48db48753150c1d443ad8006240c00186af12350ea634c8bba86b707fc5174201959a08043fc422187520eb208cc58d07ee378a001c8b3000608846d58d9f159a2a8c6db8ae101c231f408c422180061a5427688b3000619a400b835b07f6301c0f28221194e1f4c6e886890bca23fa3e9c5e50a161f4a653c8b306b637fa603cc7111652f4634a8bd087f72b3434a864f0dea18b42a08d1105620b04161849b07f631c4654893d03fe08ac1bd81091b5e36621adc6651a8e163410f835b07da2f821c6c10707220c4a194c329071a041c1894977999623d2110cacd06420b4c0ff85610b660bf42c880fb12ed000e4598acd065a08846d58d9f01c21fe4082812309f2000c6ff42218cd2088226cc4d90c952f9e4b882728b270fc46628e1687f71fe45f3830987da16c2110c00311c637fa07ecdab07e235bc2d8859301c1) (q (ReplayFast.packedGroup 6 0x35ba011c0d1199e191c2c280228293145c3fa402389ea034417589ed06ae333c16b81f7045e10ec0a484eb00160e541448b9904be045c088802303450bd610880a5042a10741f28d42845f002c06881f71c060d5c0658ccf05d613d44f6815300f2191c2fe81cb00160e5466784f503ee27b470186470c9208bc5ec89b485d703440fb8e03199e0b5c27a89ed051208d4323864905d6318c1e885d085d70bac1fc8e1b07b6243411842eb85d609c2130c51711c615742228b38845f0f6c240890d04c208ba0a9c211014a134452841518b4a216c47c40d182a233744eb815302a2194c4bf815105ea034422c894511f6142c6d140d18016054422c83f905ea13d403b839508260bfc0f280d10bd617842d282fa85ff116432982f90c92190c323807d08920bfc2f585e10b4a236440b84750fd10bfe20983f9072a164c2d28d4305f7284c46c881700b61fa217ac15102a6080e30286f482a7054c27a8653040607fc17f82f901be1924321864705ae1fb2101c15119ba080c0a8845911f60bd4571894485eb13f4285891281a316b42d48cd50c5e18dc068866b0ed213341f382f519ae0344375885285eb236c068865f10ad080e21281510d02054422c820302020bd40f282fa89a336ec28580a485eb002c101810102a211641fc842509ea0e5417f82f90196191c17a869d08262c9c2198b14884b054422c820309a2251c21244598a2219f2101c1510a9619f45cc84f50ca60fe447381f1040611644f642fb8b5a24044dc42f58c92190c410420383ca002c27a8077072a080c44a863105f63194461850b07ca16b45098a3114da17a417a463183ca270c31a80cb0c620f9426a463190be18c4480c5ad0dd61692473c00b0a962e640a8867d0b2a13d417f82f90196192432188210d3a230c28583e5120e1352461c85f118618c62f5863091871bac48248959b7617ac28587698dd6217a34ec3f9072a17146dd85a5164919f607987688a971654268c1510a2a144427c854b03ca080e10189c30b4a18d42d684d10c6317a4480454b82a2145428884f909ea0bfc17c80cb0c92190c41085c50b4a36ca27ac1fd1a2d0cce6858624851308d4144823082a305440a9c89505fe0be407786490c86191c318415182a2152c17f82f901be03bc16b87f882a305441998c5502a60fe4005801d0b3613d4382850d872a049a199c15118aa054c1fc83330a1a152e0f881fd1781143617f82f901be03bc16b8ba5082e00a2199c15102a6194c199850d0b36007434789410a961a32286c1e50016315410883f909ea08542c589c289eb194c33080290b362ddc1e9807c8667166c0a8800b18aa054c1fc82f90c92104c014823504622ddc143833288b3166c2318c17049a199c03e424d8b2a118c126443b88b22f020a8c43b02a207f40f8850d02a207fc0a983f9087626dc00584f51b760e5433e859b03c2049a33ec4f50016054c0a881ff07f210ec4db8dbb03e20e5446144f5887605440fe81f109ea14360e5869d128113d621d800b136e300c0a881ff02a60e541fc84f50a1a239c2cd81e111c619f2473c1ff07f226dc0f888c392823304093450d887626dc6e244f5980610744b7443b801610ec6dd815103fe054c1ca889507f213d449a8b3316461694711443b801605440ff81e502a60e54286889509ea0d2e1fc834b164a2ccc1018441096210ea44ac1fd03e2072c149869d8b362f02149c5fb052617d2286c2110bd6238c0e9ccbf1b0219aa0a8c15105f20b5c32386430c920bfc07780df02a6074c2d9850d0d39216e1f083e511ad1a760058dbb01de037c1ca89410c621c1c4a285a511c62c922d2c3e307ca230a286c00b0b660e544a089b70c6220845c687071806169433e885b0a1a1a74375467d965a19ac2118b248b4b238c33e41d382a20be416b86470c86192417f80ef01be032c0a98653112a1fb40058dbb072a18c41fc8077128a24d45508b33142a2c8c2d281d304aa18844ca48958ca618c43f688210b8a0d2e42d88e70bda1baa0a8c2f905fe03bc06584f9022e191c32182c70c923184318800b1b760e5403b834b104211142ae8a17151e05443f848218ca601f423189ec89eb054c28b434b869622543e384f510f51fb62db870700f919f610182108c63194c0e5807c8b8b080c2e28bcf0c6223ea101c5eb16c2377c462415380160e540798e0305f607c4324864305b2080c33e8dbb1b3224ec49089a718ca11142ae8a6f1466285c0a987f08cfb144c27086830cf90bd60a987ec840703cc17d86471c0607fc0f8800b072a080c27c8209136e250417a8b77024e0844410821484070bec32386430c92194c10182f500f9276627c82098e5a082433549d783fe36a24e3c21114e236ea426c42908462c8a209c211042a10742c585a708260f9443e884d06fe22923b4c76905f509362fd8a850499270e2d485e9132a16aa4e0c211083a16b24a4c093129126e61f18850883b08542f0821083c310746b38cc1012607824dbcdbf145a181456149b595ee2bbc2148af2830f0fac69c81869283369c2fa4921803614e4016c463005923be0478083058923760a28c248daf023c1268dbf0dad23561628e24919f0774116470588361c14187425f9906097c67d477d9abe24044a0877d11b922762d689448a1f0b541ae835f049233bc28781248f7b) (ReplayFast.packedGroup 6 0x8be2f7862483a7008c050836906ea26da012c0a101e6083c011868b06ea0ddc1b4800b0ca608bc6168e05098600942708513136e199c0e9864705e201f4129824d0239094e710857d04a602346b0424d8dae042a117c0f30411083e0ff85b30c8e0bf20e9c653054e0bf201fc627159e00fa092c1ff03fa0fe41ff83cb1a2103e60528dbb01f2142418140f9814a271c6508dba81d7268c3fc40a1824a008c07582f103fa07fc0f880f900160da41ba86850ca6098c0a981d3172e002c011836901d60dd40f880f904c6194c0ff81fd05e204940a980a10a2a074e0f2839503a6049a0a9cc4304c20fe2075c0a101d6008c3428515172d03ae0a98c71041e03e4011837506d20fe407582fd07b61732107c0f901d603cc17e4153841e03e4011837506d2002c2b0810101d60bf40a981e1003a098a075c02306ea0da4005864705ae03aa0a9c3950196054c6f1420f80461a2c079839d05f9082626184e481f302841e7800b00460da41ca83750b2a0e4c092820903ca07f407c8b7703a6083c1cb83ff024d083e0f281d316ee0e541ea41d3842236ec26885eb03a508260118369014216541ba868b0d0a194c10482fd0c92190c16c807d045e115c12681b90392083a126cdb10b0508be011836906ea082417e82d70726049400580a1079e0e541fc8189045e16540ee85f7060e049a117c65306d20dd42ca86490c8601f45bb85d684130e4c092802306d216541ba83770d1608241cb85cd01be03bc3fc8219026704cc11642098016008c1b480a1079e0e4c09280cb02a60e541fc8aed06d2002c1ba83cf0726032c07780df05e616540a882090432078c11b822f088217b44728730845f0f8c43e83e510a22de445242098ff2093410488e50b8908261f183e51189049601280a081f31654542836e8143049401180a105e207f40ff81f106ea0da40058653041203e41178c4304c30ffc31f8396845f079411782630a1908be10880a507ca270207cc02306d202840f8812504121a2c0fe81ff05ee07940058aa3189213841ee80f90a2608ba07cc51301f108260ff81f100160da41ca83750d0a01ec2ca829308ba0a5c47181890412098214bc55d16ee002c1b481ff0d1607f40f882f703ca0e546248aa307ba138414b82ff13b2111217fcb35165e10a459d42978422171c6dd412580460dd405081ff03fa07c417b800b06d20e54345812502923124209812704c707842cd870482930ff470287070b360bfa092c1ff03fa07c417b800b06d20e54345868500f6165421d834b1892381438385fb150a098a050c12505fa0b5c323802306ea0da400580a101d703ac3ce85f7050e233a050c02306ee0dd4050812505fa22a4005868500f60522107c095050e08d20c4cdbb042213446cb4125804602840c4800b0d160da41bb837501e603bc06f820f10fe08b4477828702161e740998b93024a00742e68c550a2d083e0d5887f16960a5c24541898016008c1b4868500f603cc1ca88e30a2e35d4065820e8293145c20e8149031202b411a441d91de08d2099cb3d090d028601181330d0a028461382fc814304cc62a80f307f2002c011836906ee0dd4342807b01420e5406f841d003a106409344218eda10845918427164110862108433165510760998c5501e60fe4011837700160da41ba868500f602841ca80ef10fe1c1409340a18f92028410a840d083a0bf432382d705b21c143ce8085011e11b403a814313c9107607982f48267107417e82d905ae191c32186490016008c1b483750ca601f41448b770266183422c434b91c6145c1a54459846a2e4c477810b023910ee6dd80a10e5a14145b78210884b2dc44a6441d98e2032c005802306d20e5407988e30a2e054c1a5c3f90696054459243d587f2049a117c39518fd03ae17d822f11aa0a5c11640d188b605fa011c0d10046150c07581bf0d4d0f3e348807a841f054c57a40d18046083c06843b581261c8a1abc58b0b85038e4268b21086a2caa068c02301c6008c608865301a20d5c1ea83d3076a190c03e435787a2038a068c35701a2008c20e8d9f01c6007400d83cf191a0a4a20ecbd301c60f6e2cd8397932e17f21abc0d10046116c0714303912e22dc1bf886e85ff2a9c049879c85f70214043860e81a3034401183b50c8e190c3248c110ca601f2175c59b1281097e2cb8df481f3271c07c422f851a0b1207cc5ad0421034601180d101d6304407180111336302c677801b08c6377408e40d18046038c1e582690046038c1e580f90a2d008e329802310c208bc12f80d10792148c5c2800b00462a4c12f822f10c203441e48d2705f60e5c24040d184be08bc011886100360b5400580d10a820bac46e810b098a14b417f835700f20c0c11c835c86af072409242ff845e03442a0825f00462184005801b05aa0bac46e84c50a5a194c2bd868c85d7008c12f80d1045e349c54983971739034612f822f0046218400e8a9305aa13d400582fb1b962f5417580d085f7006c16a88dd0a7613142968565094201e2175c0231a4e13e412f80cb10c200746398ba705aa13d46e58bd50b360bac32083db07ba145c33084d711fe23ac47a88fb11da10342f0854f16bd0bae0118861152608bc12f82d51a4e0e5c3298bd70901097e11784f5039508be0118c73174e0fe45b641f78a2e09a2068c50f0326))))) (q (q (q (ReplayFast.packedGroup 6 0x145c58c407d80460b546288023024a061c1b4835b100628bc0fe81e5003e21840e5807905f601bc24083dd02a100be122807c8047008c06481250642200c00f8199005e007c064812510060b4c51780df01de091c43f821704a6078a017c01f0192049419088030016328c0f881fd005e089413140c9803e049440182d30642194c06480f301ce037c077887f04120e5c4f68b530d16054c09940e7819203cc00f812505a60c844018187001607fc1ad85610b1e1a1434583dd07ea082406f80f901ce032c18140e78412039c477822c81cf322c189810d0222161a064c1250642200c00f8ca303e2032422e82930c7e049a064c1250642328c0fe82d30192191431f887f01ce051a064c1250642328c00f82d3100608241cb8b53020a0322073c10902f60c72016c0eb0a45007e00f8023866e0a3c01140298cc62f7a00fc02d00520cdc011812f174607f40f88d2706d2194c073875701be083c30389e70aca1b2c00f40e7866e008c0168ba303fa07c40148c1705aa0da432980e70232198c55287fb0b3605045f5839113aa1a0c2e7411981ce04640148337005a349c0658ba303fe079416a8ccf030e218409e8237025504f6231859b0bf5039e19b802d174607f40f880291a4e14dc43080df0b36118c00f8559154d00a601682d5066e349c09e80230cc62e8c0f8886103fa039c3298c5b03fe36dc01440e781ce2a8c43f8aa5024904f60c38337005a0b546678ba31a4e0da403e823703ca1ef2095c12b0efa05f419d82f282570bc446b87e504b6205208cc337174e00b619b8023005a198c09582d30ca6046409e81fd01be1fea09ec0230cc627cc1698803001628bc0e986850d16086c1048d530c8a0934088831682330cdc011802d05f22f12016c02d01be061c19b8023100604ac0a481e11aca04640f281f104c2083c3048d090445046601680df066e008c0958d650016200c1698653145e1a2c0ca82fc805b061c19b8023025605240f08ca303ca09840118ca303e22f143458d6505a6002c0168c170d7e041408c863f1a2a2d0c65d411980462f143458ca31aca00b416981f1182e1afc09e868510062504230811883c33594169865303fe32bc06f899105ea31620a8c101113904ae12c83370046200c0f081f103fa0bdc09589f301be054410d81dd10fe38b20a8c0df0cc60b4c329831517720c8c43f89a30bf504ae19b8023030e200c1c9814903c2079413081f104b20bdc19182eb0892032c0a882f10255078619b8023111e0cdc0118803072605241fc82ff03c200a2181c8e31b650bfe19b802304b2200c06f82fd90fe08241184259866e008c4018ca303e20bf41c9814903fa078412c802885fb052419b802307262f1465182f903ca061c13042f98d0a2752130c101113a05f466a8944829303cc0a44209842e086c3ce4149866e008c4018393178a328c34581f103fa0824130814885eb1904321863f05f21a2c2da8df118121c1a179c91311f2336449742f18b5618d42c584d511f90b5e322859b07fa13920c6ce3700662632095c7e7113624540958924819306340648b5706250a5e2f88628833307f40f8800b05ae0a5c017cbc5048e041465d88e9062618fc017819919d60b6649e85f685af07f40f8822504c60a5e06f824684c70f645e2426187fa381438382ea825f0e440974259983210045f682ea83a70b4c18c8c0503a5094e3458685192617c4687424790fe0e5c3fc419590fe06543208df108c611843fc821703c6091c1268313020e279c116424d8e2a195429742238ff2118c526420f90fe33343fc41b78a0a24220cec0030cd9061e0928337033a061c27c80f3178a1a2c26184e0833b061c0928337036e087c33286530b2a2d7416983151476067427c86691aca074c5a987fb18b6238c2ed860b1906344c278858083a70b4c18a800b17462fec11641b7824a06ae001838a805b07c460b802d16a5065662082171b42078a0c4c4a1154d061e09280030ce1049e22e81f10526359416986530ff6305c0828d15192e382c44540fb86d2061c07d407d86c601f44cf4125866e008a07cc58f03c606da050c05b04b1024e1ae839b00fb0d740cc8362807f330461185f4804b024c11140238726028401f8cdd03a6199c005802306d20ddc1ba802503120e543428333024e0fe4092807d0ca60bcc51a407b927a18aa01fc02306d2028407c8bc30c86065417e81fd00160ddc342807b18aa009417a83950d16194c01f8be90356083c1ff83cb0905083e0938cc1090906ae1fc81271b5a324a0cac00b00460da434280f900f6315401282f501420e5417b8289003a09b41d780e381c62bda07cc00b00460da41ba80a1004a03e41078189032a0e5432989b703c201f40fe82f1049901f632982fd0c92190c32382d700fa115c36b89e7045a06ac6e9822281f3008c17b81d301f22b3414440f983a6002c011836906ea028401280cb05ee03e407782f3072a194c0f0824d82a6145c21040f9936e31c407c4195832a008c05081d306d20dd4107800b004a06241fc839504990656011802505ee03bc0ca81d300460dd40658025001602841b4839507f203e4126c24d0842078666081e1003a0baa126c517004b0284012822f8a261c6a012c023014203cc012868b06ea0ddc342865303a6199c26188a90c9608bc01f82c317b5) (ReplayFast.packedGroup 6 0x88a18dc33d19a50c661b5858f1a1a0914351814511e62d2414c8092862f28e412b43079b562172181cdd718390bfe006840884f728244b6842b1419025e57b8adb13662c2458e8a1104f6124c0c7809685fb2a0454b8a9b0c2e2a0a17cccc11aaa05fa17bc03514b1013e1d68c4e804f009c02742f58cc6351c6ba858d0c9a087c61a8b5d07920802179c7e7107e035447d42f18e0e120a175c28716a100be2cd8d25005d0b7649e862485570b6c15b87cd18de327c122806107220aac16c42d385b631bc64f838f0556043415a87c28557166c09b887f03de019c4c640af80ca02ba153c5731271057e080815e8527021c22b8bda85171c84188426586e606f40fe426385b631ba130c42504bf04045b54079898201e212dcc950ff109666e7894a849b144c5cc415f849a057c1268cd504b20f8c400424d849a350c40b425983d2168c54a882a84a7144c394424d955a350c420415f87c62362091c6e51b86057c0914247990617da120c2c51722387200ac241002901e61f5807908b637fa0e1c545028a0fac22d8265090906d615b87cc831b02b434f416b86da2b9c068818c80f706d40e1807a81a30fac068400587fe1734002407b8d0a05ac690845700f508be2a480690d5500ae01580991889088e5ce85f50bf6018c11c421b826e0d8a0c4c1890be9085e22d87f883c70db40f8864503c5085609b80dd02e5083e22b817e841303dc00240a79546220204fc0a7013e26b208cc1190f9907fe03c85f704961fe20fec0e9000907c622e8d7a83c7152422e8d71050621cc44141e19b120e22082c373067a04120e9cbf5175e2fc20e5cc2d1c0a136a0c6c18d173d07264fe85c11441054e1b58245024e054c0a28198837317ac575419985c607ba0cac4570bf1049e1b58245006226340a2806b169223cc1da812681270914049418d849623ca0bec24518de358c679838882a709146f4860d012503e663880f902a6000c5de891482a731c407c81530e1629520a9cc7101f224520a8c0030db503e600f815101f2234c35d88ca81f305440a9853f01f2000c0be867113062bec36d417d80062ef44134153803e054407c80031306054c0be86db01aa19b432c88be82fb2094357882682a71ee43e78bcd0db5054600f815301f205f40a841878b2a0b720bec00313061b6c1ee80cb02fa19b4338865909f2139c271853f0c92244457087db198e273a0bec00313060f9c6c2415381f2000c35c866c82a3004c07c80030f2a19b20a4c519171903e607c8153003e05442f3817d030e06340ca8199134a05240dc807d0bce2efc1bf88a083731aec40441498cb6179c3d9807d0f8a24b434581488333179c0ca865b0cd21ac465587d4832b179c49b418d8bce21aa0c3c0130bce22b20bec5e71071054e0a885df002603e4638815302fa063432d85df0cde26940ca8605030e25da0cac66912661fac40c8bbf1c1e271a0c6c0130cb619bc36084f9019622ec516844912ee22dc65a8760830f26140a4417d81f2329a0a9c01f1b71054607c86eb194d03e607c801f02a605442f388290bce21543e8817d118214fc6c0814882fb1ab4463415182a2054e00f81530bce36040be853f030e05242f38876830f179c423417d8bce05f448183e70fde1aa4625886482fb20b41f383fa82a70f8c4c1414985922ae425b85a10e3903e60a48695194a177c0a9817d1c1e03e443a417d8bbe004c0b888bb042a2f2a0a9c01f1085054637588588293080c2c940f3811e0a4416c40ef8b1633f2009c0ef18e2340c00985df0bce03cc0a4800318e20544656881c82a3177c2ad80f9934a2062009c0f901de054c0098149856631f2009c01302a203bc00f833d18fa08c414d8305043e05f437587f702921efa0bec84714f220ea0a9c8d30a06232a009c0f902a6140c009891682f7007c41a415381de004c4994151858231f207cc6710006179c5208d8281e7007c4238cad108503be079831f18e203e430180ee81f303cc1b8831f0c06000c0a884ff0ce103ce00f860317a231c407985eb0bda20f447b87e30d5221c2079c60318e20dc4079815111f603e43f341519c321b6c40380d50f6d03ce00f80f2829307a402d89f4828f0d0c11741458b3617f209ec4c10f8104ce142842e825f0d5444c412b810e2ffa093c0ab051501f61228e3701be063400680110aa60494323807d193d04962bc8d6308c9046612285911b3a354424d82aa821b091463a80db1906122a077c7e7107e000c47d88e501dd04261b98cb6820f34cc18d85ff1bc904160de83c281f7151c53d40f981aa1b6a079c4a50cd903be06a8ca081d711746b8853b0af22a9c25080911435039e1b582451009037e71b8037131903260dc81c9127902de22e8d7101170bec5ed40898a6e14ba016ccc1005901f606d8144805b359c2fc40239016016c464401f8ca6007c011836905aa04941908665043e28ec5e28a2f016e07c4153884f07ae316c12f4023803e002c19b812505a6199410f8a3b14fe359465d81070732022c14c85d2803f008c62a801f0ca60494169866300fa03cc6b280df13aa28d4449802c80fb008c0928663067234bc5e24023824a008c03e801f01120da451781fd03e2218403c8607019204bc60b8565192d032603e801f00460da40928a2f064202240f88bc501f6238c0c3855d088a)) (q (ReplayFast.packedGroup 6 0x148425e878682130b0408482c30f1a015c5ba878685871e3c5cd851300a6015c35e8b750eed0b06084805300ae1e2c15fc77f097a1482084c7b1057e007c349864d0582263c084853b05861c9c60a872e858714f429c872a85830d9c349898f1c2614ec160873b0ef50b063a68749182a1d3a0aec7a900a201540ae82c313ee27e42f885bb13fd05763d482c100a2015450285f102b90b0e02885bd0b7e288c2f88a028583015c0288a1d13f50afe00f876b057309443aa42b1803e1d4a111c2450b22088c66285f8855f14246cb42a78bd61c4210bc54902fe121c0348216851b05643924243803a167412185f7193217ea142c38906bd09f620c8d551ad109e60698d55080d009620c841b003a009213ac01f108d09060f28240829f2fc40a78bf484cb04dc0a2887f11e633142fb41f583ca07d2130c6610cea0c2c574412386f2048a12ac541052508561b6821484830cb471d423985be376201ec657007908b63058488840f163c16b41f586f235b20edc1e518e1074e2c7857917da0c6471c4107952a0f8c2c48106839336bc131409386d6024a0e3c32f05e906ae3428683048106860f48a44833f0acc018412d825a037a0cdc545059d06462f5898282bb0724515402380461f62044c2b902b901ee34b8b0c807b197448e40078d2a18b415b8007015a00f42a0864f0766163c34a868d003e16c4158862500f60fb416e8d0f06f6064c0c88088800f163c01e864f0a821a543468abf02e2007c15b85b10562189416082c307da001c16e8ad3002e066c687837b011317c4044403d82e200f45168c9b0b1e09f4303858f0b623084574418b83162da20c4c8bd127206a43f841638d3631720afcc831bd1055e29588f0825b163c2bc81f5040e38e423187f8813b15241bc806d013a09d2091c06704e5044e042828d1c5d03e66ea855c80df00341718c9f00dd03ae3478d30816f26645558443155d028622e8d94813b27440bb40498276091402482788117022c1d2409797de07941d18349053608dc1a0408b834a074a03ac71302e5016e02d833d15d1016e02d81bd067a0dcc15982bf055e12745e381a10336067c1de8dc90d06159c61c8d7680b712645e3819b03420acc19e81bd0da20dcc1de868313920afc2b3807308ba157201dc5190ab9004e5e3822c80030d9c1c383270f42081467a8ce504960e1c1958013000200ec1328b9f0612040201dc00100260c9c1c3832b02d637b2000c973002604dc7158367065633d40008327040a38a41c3805b077a362c341803b07160cac1b3838712e638a467a8205064e00040098e2b026e016c6c583bd0d0600ec222855d163900ee01d8c4f020100ee00186c302f200ec43f8189012d016e0de8013840a06ac1c3832700260ee41e0807512e606440d2832b19ea0004102801f0252339404582fb0472016c4ce8097888a1094589408b865638a4193838700260ee41e08075144e007c00085f511c211a40ed823480eb0004193820519ea38a404585f50c7e1b9c09680a917b5004e1958001064e007c67282371c5225cc1c3829b0026025c04e80a100ea1b9430e822518e20952050cb0f060a283c470846b16250276714832b003e025c15f8cf5000208144b98ce10aba326c2928bdb02be251204bc013064e0d9c16d80971b962f1c24e8ae8812f000c1938b1c80270004193836712e60e1c195854d00260894189886d0dca14b44ce8683077a025c08980030619004e10280130356025a03ac001064e081467a8074812f25cc0d2854d0002007c094832b088a267402d40758a7601d4075405b8fe2055c42440138a9a0afc14d8001064e0d9c67a8ce5046e38a41c3832b077a1a0c03a85f50bfe2f6c182801300b6206c37f861e80b7007c04b89ef11c2016c3dd8d3518e21f9204bc7df0142234203ac6450c7e14b43734001864e081467a8ce5046e38a44b9838706560d142f985f102c61a0c34c807f012e048c03a83b7038e0a6c00f830118e2095400180f9163e2bdc54689b3016e063c6ad809d0dca1c0c0008a4684ab21244a28d35103d071e6388b1d0006167a03ac123012e25cc0b1869900fe0c9c67a8ce5049238a41c3832b0772071c34f845708c201d40098445153e2c4c56c8a0f04aa1bfa091c3871bee25cc09a8bc7092e0c9c574409782c61a0c672824b1c5225cc1b38097026e2fb409183b70fa607c662781f08247025c1c38df6812f25cc0b1869900fe0c9c1028ce5049238a41c3832b04c20ee40d282f71982071c34f84610246025c27c8003088a0a9a130c32712e60e1c1128313071a1b942308bc682c733941b385f1064e09244b98387077a0eec0c882bf178e1bc423081630dca1b74130416386ce0c9c1c383bd12e60d1418081631aae257c4ad895912ae2574309828484c30e1c1b38327077a25cc1dd8191178e118422b8ce504920afc378820519ea0cac00987a118e211141304285850a12543008d5a8383070404a428381ee2a8a126c1a11689039e5be866c81bf163c13782450b6e039c2b180de83e734146738256831b0d0c12640f589f22ed2044cb4906c900f634a862d0c4a28f424d85ef0b6216cc6b0803d011214dc294818d0d91022607a808903e6305a0f8c1d9003e082a0f1c1f103c503ae29d80eb016d088e64f86470af107c61b6853d08ba07c414188730c8a) (q (ReplayFast.packedGroup 6 0x9840eb40e78cf208ac5cb40b186d611b4710869f039a0c0c1c8835e814f0af471340438b1e091465c8c3c8007067432c817b0006067432c8657122e010c48a82411a99010e63881e50085005600a80b081430054099409d802a1c3203fc0150df9015e04e80a11256029c02b892501ce2e844848929123e12c403f8927081a0c2c5ac407f868634f46a588b116f6203a02bc0a1125601fc0c681d511da015c458407f822a01fc08488b080ff0284495886919b6247c0838929013a015c03f88ed07ba2ea40904115924e02844958343003e20dc04e82c9021222c402b88ed0a26045448441218abe1f7208ac40d160a347c13e4109814224ac5cd851312121adc4764107814224ac04e814711da30cc48440a7814224ac1a180a7124a17a42f0892901d6249a053c0a11256242404e80e71252178c493818d0b1a029c47640e792120d0c0a38bc311da18fc053c4b90dd9028604e80a100062e0a050c671013b13e40db892b06861a0448f8501121101fe02b88ed00fe21a40508c3f0d1e0272050c191125501fe180807f037224aa03fc05711da01fc04ec929031a1b64493407f80ae051c476405780ae028404e868f003e20dc0f4807e8143028404ec09d1255028602b801f13e620dc38e8868813b0274157891e813b015c34a81b90006007c41b8e1900ff13b44074057803e01fc49589290bce132c41b80571c32353440781e513061b6c1f380cb13e2233203fc07f003e20da03fc92907ca17a42d681e503d2203c04e807f020e233204ec7990fb901fe2f48277053613cc6b5891e80af23b43ee883701aa24ac0a881b880a7014c56e8619162d014e309861515ad0146065809c802b005402b805300a22eb43a0405380a600543b1865b0cda179c3d1405180a232c4029c763002a014c3d4844f0f461b1405340538f56014c4bd8741014e269436287a280af067432c878880ab037c0f282ef05d2032c163819b025a1d6a028c05500a21eaa02ac0150dde029c00a86590cb61d6412880150cae1ea43b882050ed5014e00f805300aa015c3a1874505a20d3a02bc2510ed5014652087708087000c0734015802a04243b840158242015c00a80a102b21cf200ac05100aa31e4050801f002a010c146883a808701fc1a180a1024205743cb8115028e010c5e189a511ea13e431f84ef0dd21e420aec159024104563cb89f30eb902865d0807e80af02843c7805300ae148425e878881430484084877102b21e7c08a876b06d6028403f4121802a1cda08ac251014f007c3aa40a18a6e1c3a03fc2c102121dbc00a873500a601440ad815901961e6c69f877918ee0ac200ac7b102122e841a180a10f1e01fc00a80a10aba029c02980510f12153c5078a6902ca058409040a780a6015c15f407f8a2602843994015814201fc326866305b604540538167002a268c0b6401580ae0144121811500fe05dc1ac815d04921dc400a836d0c9a015c0b481610d1a1b340d5832f15e22a241d08ad482ef014c02b818b02ce193403f82db0cc6268c05380a1022a05b62f984c91549059e03f811501420054029805700a204dc2ae81670c8a0cc453289eb14d217c45358a6712f2224436f861714c1059e09b8238814f01fc08a824b05b6198c32681670622006c053416782ce00dc5d4416780ae01440c6832f1416330413d415d80fe02840ae832f00a6015c0288a65141604d426e415d80fe045412582db0cc6028432689a30be62a9405d82830991045603f80a1065e0b6c1b6836300ae014402a8ac7140231a40b08acb00aa05dc3cf40a180fe00540f1877106da1e7c6fe80a10e7231ac39f40a19bfa014402a815c80ff0454197816d022a01fc029805700a2282c532816702ca0c94050416d822a198c03f801500ae014402a816d06fa099c1978a0b158e05840ee8a89062a0e840ef8dc715a9099e0298057031505b6029805702da062e1988a6482db015c02a816d0e2e0cbc563416d80ae0cc457841158ed61dc40298a990ec502863b282510e8d01fe00a80a100fe1dc43a0811500a201544f9815d98f21eaa08ac76b0ee20e543b1837f00a60d0c53140a18142014c02a834d0ed5028608a80a102ba059c0b2816c82ef099c564416d8ee21dac1bf8763064a0ae20aec2df0ee21dac1bf8762822b00542f881dd0be6045459f87a919822ada08ac015022a17cc2f881dd167e0774660815c822b17cc00a85f1014219340b3816912f21a343cf8891022a058417e87aa822b17cc2f88979112207742b687ab15ca19dc339845316ee062c3d440a1814217c400a816d022a18943d5416d8d1e1eac08ac74119621dc2050c05300aa297c3cf805300aa27a452d864d0ade15ac5278a5d02da014c02a867714ad005600a80a105b900561618015026a06c46594015859e0b0c1bc8549002a32cc0bb805300a204544f5401585860b3c00a83591a820b7c6a24015802a04dc16782c3191a08bc4c642c385d6151c16142eb81421cca16fc05100aa0cc45004243865e282a050c0a104850b0e60d82c284871e7c29e8c1b04850b3e1bc82cf0d1e31746fe873285bb1e3c029805700aa1484647876a85af21fc2bc42cf80da0b0e3cf824380ae01443d584730ee900c6030806700da012409a8137048a00c40af824310fe0baa084c1091a6e1ec20f0c24503c10b063c6805300ae) (ReplayFast.packedGroup 6 0x2224065826f0006007c13b834b094e0afa030c649193d0126030804906da091464f8361058e0b541be810702b62aec16f406180920db409a82450b2a057c6b1806108de09ca024c36d048a01b4024802d18de35441b082c70c0e182409a81f502b501b6137806d05a60b0c16e837702020914057861b14f217fc14d8119824629d2036c24500da15240b68e011a821a6c0dc811886ef0b7425682c286eb04ec092824086e306fc659436f803e09dc1ad800306e2364413d436985ba0b7c1928d0486cf0f94001435b9a6e0d6c0e9801f06cb09dc06a829e86b7180c15f4305908e12ac182433993c6107c4c443098226089a165cce905d50abe01f811309c10aa61a685e100050a162158b1484d70b0c2a782ce84c30c144d7830884b7350c1a642518a32132202bc52f00ad09062988056844714cc02b421b8a6a015a103c45500ad073e22e8056839b118402b413f827e015a0e4c46300ad06d629380568333156402b413b8276015a0cac4c500ad05062638056824b14f402b41138a72015a084c547021103ce1b38284811f023c08940798b3601e206fc0e7002d034e04280f2815f0db40574005800a0fe2017c36b005d029e15f86a9058101f628883f280cf007c13b4049805a073a021c2cb05920aba01ac30503d20c22016c7a7048a36fc1a68049072200d43e6898d057a0ab411280d305b224f42cd85f9005a118419c8ab6806b1e9c1228043014e012416d836b06c6019c03e8153006a357406f899d0282118c12d40df80860914053804900ce01f401a826b05b60dac1b1839105761374092862d0d06081a024c2450086029c15d83b51af206d40a980490446037c232415392e201f206fcd79002213041e5821300e1029e15d8dbf069a0dac053815304a2079406f8c85000501be1b5813300d611ec3fc8261017201ba053c2bd19e1010e122836b12c2029c12280431b7e0d34001858b03ca0d2c2d5415b85d209da057c2e3043502a61be82db06c60e8c09482a9030a056a053c24506d60aec05480a7024e0e440ca81c8815309140a280a9057606641b58363056e02bc31482411989054e1b580a704a2049a054c2b703260aec0548c1f0c5102a60b881930576054c0e680a90f99054e3a582bb0df2054c1da41398272015a028c05104ed0d3e4d78002811306a40444003800625120b0c00302c1008e00180228313000c0c4434d8006252a12cc00304b10d2e00185a4868b000c42243418006373a19dc00308490ce60018444866f000c44f4325800636ea0c2c00303090c8e00187828643000c3d6431f8006246218ec00311190c6e001890e8633000c4194315800621ea189c00311690c3600188568613000c4004305800620aa181c00311910c0600188a685fb000c46842fb80061f7a17bc0030f690bd6001882285d7000c40842e180061ffa16fc00311790b76001894c85a7000c47042d18006228a167c00312390b0e00189388583000c43c42bf8006241215cc00311090ac600187fc855f000c42542ab8006221a154c0030f950a9e00187c6853f000c3f8428d8006202a143c0030fe509f600187d884f7000c40f427780062122123c3590e2d04b633f8056807f12fc02b4003800600fc09641c585560b4a096c12d1b5631c40f28b7f038904b6001812c838b000c0e2801f091906462ca8085011e0924123418782ca358c2bc8dbd06d615e4122819082d305a40c342678aa6015a130c545189109464bd82450392034c0a2802d0487115c30384a2848307243038628847f0adc36a4195927a065211cc5450e3108be0a281ee844f14b402b408d811a015a110c29f1bd5071600f84fe82571a640e2831a809304ec29e8245009236746c4812b071108164c0851b137d078e0368245131a1f34169814503f20aa45a4809280a32fbc5fa81e500a104860908b88830f04840c341e1824222020efc121143d0776090822083a704841d4404d824201320dcc121075506de0908ca8833b0484311419b8242119a0c8c1211451062e0908b8a82f704846cd40bb824202ea0bbc121198505b60908b8682d3048467b416782421a320b2c1210c95058642482cb114503c66d78bb881a7098c12281c915a6177201fc16102ca059c01f84f918ce13e41f784d901e22ba41138c351b4500fe0b0816502ce0fbc2d780d3007e05a45f28c3082d3105c2e484971935059e627816082cb31c40b0412d825a2b44153885e82c306e4096c12d17c6218a0a9c0670f9904560a98d6318ea0454307415d83d2100a0acc05117e9054667f85d8828f12c42808576824b0dac1318245024a0e441c7801b0ecd04ce2ce801904960b8404085630ea104c62ce8019001e34ec0ff837a825b04b42dc865b1bf219b2096c30103721bac0968da50c0a1bd4681412d860206e449f4121824204cc0a38131093e30c4096894e826304844a88147024204c20a3c12112a904ce090863d0bea25540908b7712a204c62148952824304cc5bb8687024204c427441218c9e19441fc8121088604b44b14121824225aa099c969088610c44b34131826211fa096c43d086a254a090c43712c9045611f828704e5019e030806704c60b6c6d78c9f1ac604dc43f410981da1792083c1e10b2a358a06fc2bb158a037c0e98c4e81030b840404105845e082a02dc05b0209039e367868f01ce)))) (q (q (ReplayFast.packedGroup 6 0x44c15784e509f20f7419d847708e2055422482fb1a56089a016c4ad1922317c0164039866201544d98e1713aa1a0c198825316ee2c5421b8039160101564ea86830662094c0198055135626b45bb8435135200e61e480391aa901564ea86830662094c21e844315fa2c0c1e4841916ee00e601c8483006e071c5ec4039988e35d41fc4033806610c421489ac80670a144d9402f833e0022016c03f02262aca004c009005a00c41b5824504c616446a88c6f06c20b8c0178033010608bc15b8be680673544303893d055a021c3e6402f8c0e09141b58271024e263415e819d00e206d2004c031010a0b6c64f8009131a00bc05c8039006500be00487cd131a08ac00487cd048a0dac0428abd131a0b6c017811d015a04341128dc0805f00244c6808505b6327c01880bf03f200ca004c085048a0dac131803100b2024c0178351001201ac02f815317ce0a6c054400980620214017809305b6327c122836b157a1d7c13180550066031c05f8169091618fc00480651b5e115c08e80b10e120f1c0ef400980120472019c2db193e09141b58abd0ebe21fc16b848b02ae05a2017c2db193e09141b58abd017200bc01987f910fe04cc2458665030d024e19680858062021400f8277014e0a7a038c0710022102a043c2451bb60b8c1b5836101661642042c24506d6021432382e30bf602bc1b08093010e02ce041805f1c1a07245a44093848a191c2fb8d6306d626343e68225171e0ad408a8647048a17ec0af8093027d02be12280850c8e17dc6b185fb06d635e4059812f18520234043898d0f9a089408a8093829206ba043c06f02a50216122836b012631bc06d80851a8a0a645f387cd0bf201be22d806e80ab019c02a8031053e054415f4055803e015413b403585ca0c3401a871c81030d9415f407987c6350a036ca7d16d6146c5b1406393a6146c4ed4057889a000a026c2cb05f9012615380d5055500760928543003a012402682c30a3a13ec167404d8a8e0afa024c54905a500762a1826b0249005600a800b0582007c3628276802f005c0054015803e005415f800b010e005c000801d06fa09dc03682de802b002c0ed801f002a074c2a3800b01be015c094804d04d618e441d80490631005600580df010e0db413b82df05ba1c7416082db019d002e043836d000602f400a804d003e002c03182c301ee322413580f70a8e147c09489c9009606945a08dfa80c7018c001406183d2019a00ec2dd1a0a0b7a005c01f00150056030801f009a007403c800b8016000c13b801505bd007600c801d0b3a02ba03cc003010e09dc5518d0080d33344423406383d209da030c0bd00c2002c05e816d0d36013401d80d105f2090c05e800b02da1a6c1b68069001e1674040824b026a099455e82d900c60422034c0bd01a201e4005816d0d360db414583110c8a01a40b580d30211034600580bd02da1a6c1b6822d032236fc516824b08b60c4437c8208801700041608003010e26940058276817b021c00180bd0582269403340bd85b6007c05e40cf854607ca05ec17b03a6021c001827705be0b744d789a51a0a040467682c0815f1fe41258b4b0bf6126c20540a3854617a4310409598e2000a00ac015057d021e018827a802b00c413d89a5002a0df403682c0802b07a438e82c1009a07a438e84bb06da0b6c03683a50746100c17782e9034a028c14e83e907be032c06784cf0c660b3404383630252341c35e81830922123c00a809d09ee0c8a043c23706b225d465e406d85b601341b6814d06be0d74094823700da000c0f484031a6a341c1f383e907be0a8435e8cbd0922114402e406d86da01b400b82dc80db0b6c1518d0506fa0d7411b8d350006163c18b40618a920184036817700ad01b6018806100ce007c13d803102da1a6c00b800306da02040f4815b134a100c16382c107ba0d7c1b18a91041e03c2030c129009a0afc1358d06809b04ec026405792e600c41b6808100ae021c0de89c91a9201841168667042a1fe40f083cd041d0186116834d1692083c1ee83ed0552350c001405786da00c4057806102ea272402b806d009a018c20580ab089225cc04a81dd04d6315c4de82be812b0db41e583d104d2046c1dc406d86da020423c807301e60b8c10b4057809a00ec057836d00c205cc4e481750102013402b80ab00da077404a8283017a09441e683d303ed02560578c4d06aa0db44e4821503c221fc55385f50b9608ca036c36d015e01840ba81731392015c1b6817302ea02ac1dc810f0236268202bc031015e0184026809500e603cc1c48b49034603440bf811107da2f6413588e316b62d9421589de809b0db4092816700da041c040804d00ae19240a0835f06c61fe41488ade80af0db4092804d0102015c2bf89c9042a1fe2083c199039a0dd2036c36d024a059c057806d039a0dd411184a11a9d02be1b6824906c60d843238e3280db0494026836d010201b44e48b9f16921fe41b1812d1aba0932036c0610d3601b45fc837480db0184092836d00da02b4041836d015e0a5c1a340af852e0d82036c0950de2064c6f3805680c306cc0e0404d832a0724111404982522ff409d4031809204ac0308135026e00c412381c51a8a1c7c08c403198de012416a8277058e0184095804d0f0200c44c64061809201845d8804906e201240df80490a86) (q (ReplayFast.packedGroup 6 0x4f402485450026000412a859d082e00f40ff85f7026207640db8a9d065a0da201ec0170a2204f40248255082e09ec001807d001e15142ff8071007a26bc2f48ccb00d100f60098003069a0aa401e83568093014403340138026002c000806f064a016402b8067002e151c5fa82df00920b02037c25902060004037801300ae058c00b406f802e004c005805700c3151c07681bf0a2236340a58197023d0166009800b05a1015e009800b00470b4413d805700cd004e00f800105be0a7c009827700460164000800917de01340f2823f06490166009800100120b42011c00100260024023801f04ee0a7c16880030002101416782dd044201341be832507060cb47048022809b053c1d2404780020b7a021ccf9002d004e000801305be00b600f829f0006020416e4023808e0d3422f8411081e008a009c013005a000a01dc2d307c6000a016c2d3053e09ec01883e3005900c613d8061000500b6001801d047a0d3200eca2d089211d2009c01d0026000c0188066803b004c20280030bd210c4211801d003e09d41a28402803b0aa410182a9005a005c04d801d045200ec13589b0805b0aa430286288027004c2168429000617a400082dd056e05c40c485770585008e52981e703d601ac066809c80271014000800906820d34009837d064a0cb47044013880a0d041a68013137610ac59b4013800200241ca85950f5d000600b8603059e00041358a4105860b7425880848003008c00b801d00b2004c00f802d002e0004520802306760b4c16e8277008601341ee8267010e0b9c5e44059802e008c00e801714820cec01f821307ba0b4c23b805901f500be01f8113005d00b60118093148200b4169833b07c60b7423b85e90b5a01640f286b4805b008c00b801d845a01da009c023002e0054009801d0b2a09142bc817d028a33cc5a4806f0471007600980230b2a15e422482cf00f6007c00982770002290416e82c105920b0c16782d3002a005c016801c8027022c520833b1482022c00a801305a60b7462783dd009b013413d8d23053d004e001808b0025013602682fa81170b0c5208023059e0b7428084b1002e08b42b8826b00ed004e00a8012810f000c009ca4105a609ec1bb80b5053d00060008012810b14042b840138026290419d8023002e0214089803f010e00be0178e1501f1021e00b802300260c9c04280870cca087c1948cbb01163004046408b807e044c140814309ca072c07d4085864e0212043c3f700450216135803b1625004e00b8023043e0c9c04283290cca32ec1168013038607ba042c0230b2a0f6c6da407b84d62dca03ac0fd002d00c64d7827a8047005c03a80311776005c03a80310576151403d829300ee0b3c1a6840d007609ac0118419067a2c1a03bc545007e073c07c8084806301d403b8017004610641a6833d01fa0aa4584840d06360c7c25882a9006102160e7802e80ef005c1f8836e80eb005c3018a41069a01d42f182dc80eb29040118419067600c612c8b588047008c2cd80170982390400b83ef0552005c1f7800307ba096a011c01709820f2c07f845b039200ec13580230576313c19d825e80470f2c00b84c104260cf407f845b039200ec1358cc100220d3403b8b07141e1034011402f807e0c2200bc01700cd007617681e5005d005e00b829f05ca007200bc08500620b4470f8085002e0acc1b98271046e0d24636837d025206f41b983bf0d0601d2042c085010e022c00185e914a5022e16e8a41002d01765f7871d00b90226283805f87ca017a035c2a5034e0e9a00bc01700d60a7a040c277034209ea035c01f003b0afc1678277060e290a00bc06b002a0b4400b8bef051e09da00bc0890102005c15f82d3003a09ec02a8066803b0074004837905a2007c13b816117de2fd40f280cb01160a6c09082710d3608dc5ca8d8c81170024168801f04ee2fd40658bef05be0de400e808b070608841d381a502f205cc02c812918da0744127801d029a04845d6823b0d36000c37d85691b9a1a9425781ac8127352c0014089803e09dc02880858b1e022451c8bee80a30144001808517de0222028c01f00a2022600a82d080bb0604177825704ba035c13f809900ba0e1438086b28107178c5844081802e0b72035c015002e01ac1b4827a80d70b7c19282d100ce0de400e808a8093032c6158c7b0749005e0248017057e0b3c5da84fb0585012615f801f04ee001c001801700921e645fa8bef053e032c0f281e904f636344e88cc88093001c00b82d10f32002c14f4017803e012417a801705c2002418a806b030a2fd2035c01f0092005c170800905ea22ac37980890601005e024801f05ea0f740358017062a020c5f7406b803e01244558185115e3364040831280930afc0338049002e01ac37982d301130f741f380030b6e387c168406b803e01ac0244087800602160f4827a80d709ec00a83dd00d6020e0f281e90b6e000a035c16105d1012602482bf010a0f7413d801f010609dc035829e810b020415f4083803e20ec17d82eb144a1a243d280028103001c1b34049857e002400f8277010602040248cd90639020600f827717ea007c04040838012007c13b808301022fd2041c7a7112d01c60648cde80d703540444065881a178c223405f8bd21a82016c0cb005901560f281e9012900b601680cb007e) (ReplayFast.packedGroup 6 0xf942f485ad03ca07a4409834316020fe40ac81e3112d005641d87e1002a004406a84b509fa244200ac0151075001e0008513122206341a18933000e10340414007800e35545244015800224dc488818d068624cc20685e3002a0c2c5844015800224dc2f18911081a197428980071262350c2c58c9d07ba170c40984df09ce17fc2608d3b01c100460008343001e23ac00888f5002a217c00f882f059222ac0d4801d11f600844e68806804300040a3890301b203ac68588ff081a1784584401d8002003c28088ab0352039c2ab8902802b00041978029000223d44f988eb1206003c280855f115500465d08000801f000419f8015001e29044818031002a003c47a801d034a12c4008400f80022e6c01884f9001e00840118bb507ba0f940198930804700c4488808912290086000800f1736290427c89431866246a007c0011482003c0118b9b09f200ec1ee802109de1fba010c001005e00ec6aa8b9b003a045c0188027004224cc48885e3081a28da013c001003a06945cd84f90aad007600e802b07ca0f740138033802a003c00f803b05e6336448a402b800200741ee869319a6005401588070066313c47d4033805e005447f85e301de008a015ca41006500760158015003a29044814033802a240a015c015003a23ac00080270962007400a802f173613e403288fe803b00ac00787db003a0002015c00100462e6c27c84ee804f0004018801511ea00845cd84f909ae134c1ee83e50972242c00080351a5100861ad800f0046005447a80d50fc100460008015173613e42bb88f4801f06f400083730d260f0c01e800f002a07541598d29006618fc0088021185e364a010c9cb03e20c3a007c00106e61a4c1e182b3000200540ea800f06560a241368b28801f0004349805b007a07541b983c3001e053400a839f07f2272c66084690056009c5038a8715fe008471a4027886e009a015c9b11326262c3c2896d030600aa013c9ad1626009c5454011800200343498373077a03a408e832b0789003e00080ab00e61b0c00881d5001d00f63638000804f060c013402f83aa0002011c01f002a20bc01783dd0046007c41f803b800234b401ac63f0b6100c669b8000805f00045cd84f9003e2ed441a402d800203ac1998b0880472904000801f002a34dc41d8023011220ba011c01f002a20b41f28001002a007c4168831003b03d45cd4017802e0074011802d087a018c4c3402d968e146c5394023888610d4102401d803a110c21a89c4803b276c21e8b4c802f0ce4491843700d900565aa8000802700cc6be400f8832272a005c18d000100260008661009d001e000868303d9000e48b88cb00f22452000c001175a000a000c01f00020b7c0058003001e001c00482d304f60a7c16e84ab05460072007c00b00120b4c16782c3053e14043b94009800631c400b8009007e000c00783ef0425003e00b8009022600fc0058013055e003c09c812d044612642be816f1b0e1c246ae4013802e0394007c2010005002600180130012001c06f826b001e000c06f80070636015c13e4009801609ec16e82a30012000c16984ab002a0a7c00ecab5180e33a2009c00b04f6004c16e8b7b09560b4a009c0090016000c003826b002a004c181831b04fa06a425485748027002400a800f8006001c161829f0a021b8a005c0750005002613d82d104ee01545f74003808e003c0018001005a002416782d3058614041f184a9003e09dc2bb8189001600f416840098012008c00580130552000c2f4800f05a609ec16e829f07c60072011c0230013004c15480030bd20004004832502060b72009c031005a00bc13580130006169c16782c30a02346a018c00f007500be000800f000600bc004801f04c20f8c01885ac805f003c001802f006a0d3403c82d2806b004c0008103145a0c941ca8b77166100be016800f0006005c19d82d307c601e4238834d089200ba016c02d0f4e00d4000801f005a005c29f81b718a60dea01ec403012e00c201ac01f04ee000c01e80010012003c021803507c60572021c003007a005c29f834f055225f4668403d8002002413d402d800200f4004800b005a011a01ec01f007a0124021803117dd0126023800f00060a1c18280a3108d010e007800305620ae419b83e3155900f600b827700c2003c0238003002e0a7c066832105a60b4416e83e317de013402184ab044201ac0f381eb070600fc2258470801f000416f80510092003c13e806705ed003e028801f04ee003c01e826b0006016413d8067803e09dc007803d04d6004c00181e9135e100c17484391ae50166146831b135e015e0d486d3087e15d2028c049059e0a7c0008009001e00f41618de105a100f600f8001002e00f4004805104ed00f60338001001e012416f829f05862efc167800f05861404024800103120b4414f832105be015c127803d0c220e0c1c08573147e363c2a884b300fd015e00b80518a8a000c00b803f19a209ea01ec0010092003c16782dd058606240a3400f80ce014401e8049001e000c16e85e900020024023824f00ae0a7c03582cf097a01646ac82d080b3063c0018a5303ce155419082d10dc20e0437b405780020024023829f009a0b42028c00f002e007c13b8001001200fc02182d0807b1e9c007c01f04ee09ec00181e9002e01f400c800f0a22))) (q (ReplayFast.packedGroup 5 0x106420d801b0122042a001c003006e001400780470b1a16c45748c390d062ddc01a8007007630c420a8201009e090402080bb003e013427c800b023a06942b98014801f2ba4001800703f60134012841b004e08ca003c037007600a400185b707ba001402684f9003e004c00a84b1176a240a002c003009a00dc488802d1235000e00e8011000a00ec00389150bc2003c019802911d6219c1f2803b09f226944068003031613bc3ed400f89f200a4475805f1235001e01d8029006e0044206800f11f617840118007005a240a007c037000e00ac007802d8962004a007c00f128500ae008840d004600ec27c8bb5086a004a011c0330059007601d84f9003e20fc014882f186620d2008c005007613e449f802911fe30cc48b400f807613e46194005806e0124002801d0025001601d802900aa004400984b1000a007c0248035005e1a0c342802303fa00ac01f820b008608c411a8683008a009c0078031181e03741788a908087087445985d480572f645d54023806a012400f81bb0362008c0138043181a023c11885990209008e00f8233046a08640824005806a00bc342868300920ec46ca863b05fe0f2c2248bed191a00146e884eb00961a7c09482070d7a240a008c055009200ec27c801f00b2014c008894300ae008a008c05500a600ec27c8011005615dc0d487e680b300ec2588943005212c4011803b09f2007c02bc3e50fde13bc4234011807613e402f80110fad015601b800680a700a401d405196022be421889a8806f00dc01dc03b04f1013e06380c502c9007600e80068083153c003403f806a304a01cc03f07ca0102000c039000101360738000809303ac000400f801e06aa023cd310001011600788ee8087003c5c84041801e084201fc00f014900f6007804480772e6400040378a2a000201ac661000100ce34780008063003c162402f8cf60002015c00f117100a62898000804f003c4a4402380221f52010c3430001004e00080270046008428989ad162a004c21e8afd1aaa0f240048a76804f003c01189ad0082009c2dc821f044a2b5c04f8b15002610f419a8afd162e014c6188c39076a2c4c0508af2804f000401c80250025008e011820d0461008e05b8001135a00842898039162a004c21e802515fa19846ba83f917b2075c01b868309d100860008b9900422c446aa8afd08722c52010cb11160610b458a401d8962237a003c001000e039c498801f107627cc43789a50f26204a003c01f126e001c00ac015029a20ec47a801d00420f741f08bad1026003c49b88b7054634141a987a500b9008647a8bb712210076000800f11ea005441d89371262) (q (ReplayFast.packedGroup 2 0x33bc00580090052001c23e810b0122003a005c00300160a5401e400b801600d40018cef005e1a0c006847d02160244574800f96ee30c400b8240801b000c01d800b006a00bc34280290032003400d80c1018637cc0cd81650b1a0bfc028803901c5002e0128ae8800f2ddc00d80c305fe30dc00b821a800b) (ReplayFast.packedGroup 0 0x1080010006001c0028ae8800f002c01a8c3b000600ec01a802f0d06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21160 : (runProg 6 (evenMask 217) (s21160,get4 s21160 0) p21160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h68 h69 h76 h84 h104 h107 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s21160 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5266,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z906 84),(R Z6972 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1763,(R (R Z2849 u53 53) u63 63)⟩,⟨⟨(R u71 Z319 71),Z5535,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z7439 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z1973 u104 104) u118 118),(R Z3123 u116 116)⟩,⟨⟨(R Z515 u12 12),Z5786,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,(R (R Z7746 u28 28) u116 116),Z1341,Z1341⟩,(R u36 Z2247 36),Z3606⟩,⟨⟨(R u7 Z713 7),(R Z6771 u68 68),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1555,(R Z2502 u104 104),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5326 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z7020 u116 116),Z958,Z958⟩,(R u36 Z1820 36),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z341 7),(R (R Z5585 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,(R Z7534 u104 104),Z1196,Z1196⟩,(R u71 Z2023 71),Z3321⟩,⟨⟨(R u76 Z595 76),Z5825,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u84 Z1422 84),Z7769,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z3939 u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z6822 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1614,Z2564,Z4686⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5410,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,Z7241,Z1054,Z1054⟩,(R u36 Z1836 36),(R u121 Z2956 121)⟩,⟨⟨(R u65 Z427 65),Z5714,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1226 84),(R Z7630 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u121 Z2117 121),Z3388⟩,⟨⟨Z644,Z5860,Z644,Z644⟩,⟨(R u76 Z1439 76),Z7799,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u126 Z2388 126),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z798,(R (R Z6858 u68 68) u104 104),Z798,Z798⟩,Z1657,Z2632,Z4972⟩⟩,⟨⟨⟨Z287,(R Z5474 u107 107),Z287,Z287⟩,⟨Z1105,(R Z7343 u28 28),Z1105,Z1105⟩,(R u117 Z1911 117),(R u121 Z3046 121)⟩,⟨⟨(R u76 Z470 76),(R (R Z5752 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1279 121),Z7705,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2185,Z3469⟩,⟨⟨Z680,Z6602,Z680,Z680⟩,⟨(R Z1497 u125 125),Z7831,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2450 u107 107) u127 127),Z4362⟩,⟨⟨(R u65 Z856 65),(R (R Z6879 u68 68) u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u36 Z1723 36),(R u36 Z2669 36),(R (R Z5041 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5282 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,(R Z6994 u28 28),Z910,Z910⟩,(R u36 Z1768 36),(R u117 Z2855 117)⟩,⟨⟨(R u71 Z327 71),(R (R Z5550 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z7447 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u7 Z1981 7),(R u126 Z3206 126)⟩,⟨⟨Z531,(R (R (R Z5795 u63 63) u107 107) u127 127),Z531,Z531⟩,⟨Z1369,(R (R Z7752 u28 28) u116 116),Z1369,Z1369⟩,Z2254,Z3651⟩,⟨⟨(R u7 Z720 7),(R (R Z6777 u68 68) u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1581,Z2507,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5370,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),(R (R Z7029 u104 104) u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u36 Z1824 36),(R (R (R Z2927 u104 104) u116 116) u118 118)⟩,⟨⟨(R u71 Z362 71),Z5615,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1209 84),(R Z7590 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u36 Z2041 36),Z3351⟩,⟨⟨Z599,(R (R Z5836 u63 63) u127 127),Z599,Z599⟩,⟨(R u76 Z1426 76),Z7776,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2336,Z4082⟩,⟨⟨Z774,(R (R Z6840 u28 28) u68 68),Z774,Z774⟩,Z1633,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5417 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1064 117),(R Z7273 u104 104),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1871,(R u121 Z2963 121)⟩,⟨⟨Z436,(R Z5723 u107 107),Z436,Z436⟩,⟨(R u57 Z1239 57),(R (R Z7647 u28 28) u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2131 u107 107),Z3415⟩,⟨⟨(R Z650 u69 69),(R (R Z5867 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7806 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u126 Z2394 126),Z4271⟩,⟨⟨(R u76 Z802 76),(R Z6863 u68 68),(R u76 Z802 76),(R u76 Z802 76)⟩,(R u65 Z1689 65),Z2656,(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,(R (R Z5487 u63 63) u127 127),Z291,Z291⟩,⟨Z1113,(R Z7359 u28 28),Z1113,Z1113⟩,Z1925,Z3071⟩,⟨⟨(R u76 Z477 76),(R Z5759 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7728 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2196,Z3475⟩,⟨⟨Z687,(R Z6646 u116 116),Z687,Z687⟩,⟨(R u126 Z1533 126),(R Z7845 u104 104),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2454,Z4414⟩,⟨⟨Z882,Z6920,Z882,Z882⟩,Z1732,(R u36 Z2678 36),Z5049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5296,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R (R Z6999 u28 28) u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,Z1782,Z2878⟩,⟨⟨(R u71 Z331 71),Z5560,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z7463 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u7 Z1992 7),(R u126 Z3302 126)⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1387,(R (R Z7759 u28 28) u104 104),Z1387,Z1387⟩,(R u76 Z2281 76),Z3756⟩,⟨⟨(R u71 Z733 71),(R (R Z6791 u68 68) u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1591,(R u121 Z2541 121),Z4651⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5387 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z7137,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,(R u36 Z1828 36),(R u57 Z2940 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z5631 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),(R Z7596 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u36 Z2047 36),Z3357⟩,⟨⟨Z623,(R (R Z5842 u63 63) u127 127),Z623,Z623⟩,⟨(R u76 Z1430 76),(R Z7780 u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2345 u125 125),Z4094⟩,⟨⟨(R u76 Z785 76),(R (R Z6845 u28 28) u68 68),(R u76 Z785 76),(R u76 Z785 76)⟩,Z1643,(R (R Z2607 u116 116) u118 118),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5458,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z7300,Z1079,Z1079⟩,(R Z1894 u53 53),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z457,Z5736,Z457,Z457⟩,⟨(R u57 Z1248 57),(R Z7671 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3425⟩,⟨⟨Z654,(R Z6002 u68 68),Z654,Z654⟩,⟨Z1476,(R Z7813 u116 116),Z1476,Z1476⟩,Z2406,Z4286⟩,⟨⟨(R u1 Z817 1),(R (R Z6867 u68 68) u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u65 Z1698 65),(R Z2660 u116 116),Z5009⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5496,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1124 u118 118),Z7370,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z481 76),Z5771,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1319,(R Z7735 u28 28),Z1319,Z1319⟩,Z2208,Z3503⟩,⟨⟨Z700,(R (R Z6726 u68 68) u104 104),Z700,Z700⟩,(R u126 Z1541 126),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),Z6939,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1755,(R u117 Z2761 117),(R (R Z5056 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5306 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R Z7011 u104 104),(R u84 Z947 84),(R u84 Z947 84)⟩,(R (R Z1815 u100 100) u107 107),Z2897⟩,⟨⟨(R u7 Z336 7),Z5575,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z7482 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u71 Z2018 71),(R u126 Z3306 126)⟩,⟨⟨(R u76 Z588 76),(R Z5814 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1391,(R Z7763 u28 28),Z1391,Z1391⟩,Z2295,Z3825⟩,⟨⟨(R u71 Z745 71),(R (R Z6808 u28 28) u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1603 u127 127),(R u121 Z2548 121),Z4666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5400,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R (R Z7165 u104 104) u116 116),Z1044,Z1044⟩,(R u36 Z1832 36),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5642 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,(R Z7616 u116 116),Z1222,Z1222⟩,(R u57 Z2086 57),Z3382⟩,⟨⟨Z632,(R (R Z5852 u63 63) u127 127),Z632,Z632⟩,⟨(R u84 Z1435 84),Z7791,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u126 Z2380 126),Z4211⟩,⟨⟨(R u76 Z791 76),(R (R Z6851 u68 68) u104 104),(R u76 Z791 76),(R u76 Z791 76)⟩,Z1653,Z2613,Z4941⟩⟩,⟨⟨⟨Z247,(R (R Z5463 u63 63) u127 127),Z247,Z247⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z7336,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z1902,(R u57 Z3021 57)⟩,⟨⟨(R Z461 u12 12),Z5745,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),(R Z7694 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2164,Z3441⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z6550 u28 28) u104 104),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1487,(R (R Z7825 u104 104) u116 116),Z1487,Z1487⟩,Z2429,(R Z4335 u107 107)⟩,⟨⟨(R u65 Z843 65),(R (R Z6874 u68 68) u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u65 Z1704 65),(R Z2664 u116 116),(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5508 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R Z7378 u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1955,(R Z3118 u116 116)⟩,⟨⟨Z485,Z5777,Z485,Z485⟩,⟨Z1336,(R Z7741 u28 28),Z1336,Z1336⟩,Z2242,Z3521⟩,⟨⟨Z704,(R (R Z6746 u68 68) u116 116),Z704,Z704⟩,(R u126 Z1546 126),Z2481,Z4583⟩,⟨⟨(R u84 Z902 84),Z6964,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1759 u100 100),(R (R (R u117 Z2769 117) u118 118) u125 125),Z5228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5268 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z6975,Z907,Z907⟩,(R Z1764 u100 100),(R Z2850 u63 63)⟩,⟨⟨(R u71 Z320 71),Z5536,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z7442 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z1974 u104 104) u118 118),(R u126 Z3202 126)⟩,⟨⟨Z519,(R (R Z5787 u63 63) u127 127),Z519,Z519⟩,⟨Z1355,(R (R Z7749 u28 28) u104 104),Z1355,Z1355⟩,Z2248,Z3611⟩,⟨⟨(R u7 Z714 7),(R Z6772 u68 68),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1556,(R Z2504 u104 104),(R Z4613 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5350,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,Z7021,Z969,Z969⟩,(R u36 Z1821 36),Z2913⟩,⟨⟨(R u7 Z342 7),(R (R Z5586 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R Z7547 u104 104),Z1197,Z1197⟩,(R Z2024 u104 104),Z3326⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5826,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u76 Z1423 76),(R Z7771 u104 104),(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2323,Z3947⟩,⟨⟨Z754,(R (R Z6824 u68 68) u104 104),Z754,Z754⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2570,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5411 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1056 117),(R Z7250 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u36 Z1837 36),(R u121 Z2957 121)⟩,⟨⟨(R u65 Z428 65),Z5715,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1227 84),Z7631,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u121 Z2119 121),Z3390⟩,⟨⟨(R Z646 u69 69),(R (R Z5861 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z7800,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u126 Z2390 126),Z4255⟩,⟨⟨Z799,(R Z6859 u68 68),Z799,Z799⟩,Z1658,(R Z2634 u179 179),Z4973⟩⟩,⟨⟨⟨Z288,(R Z5475 u107 107),Z288,Z288⟩,⟨Z1107,(R Z7353 u28 28),Z1107,Z1107⟩,(R u117 Z1914 117),(R u121 Z3048 121)⟩,⟨⟨Z472,(R Z5754 u107 107),Z472,Z472⟩,⟨(R u121 Z1280 121),(R Z7713 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2186,Z3470⟩,⟨⟨Z682,(R Z6610 u104 104),Z682,Z682⟩,⟨(R Z1498 u125 125),(R (R Z7835 u104 104) u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2451 u127 127),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z859,(R (R Z6881 u68 68) u116 116),Z859,Z859⟩,(R u36 Z1724 36),(R u36 Z2672 36),Z5044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5283 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R Z6995 u28 28),Z915,Z915⟩,(R u36 Z1770 36),(R u117 Z2863 117)⟩,⟨⟨(R u71 Z328 71),(R Z5553 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R (R Z7448 u28 28) u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u7 Z1984 7),(R u126 Z3209 126)⟩,⟨⟨(R Z545 u107 107),(R Z5796 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1379,(R Z7753 u28 28),Z1379,Z1379⟩,(R u36 Z2256 36),Z3661⟩,⟨⟨(R u7 Z722 7),(R (R Z6783 u28 28) u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1582,(R u57 Z2509 57),Z4623⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5371,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),(R Z7036 u116 116),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u36 Z1825 36),(R (R Z2928 u104 104) u118 118)⟩,⟨⟨(R u71 Z363 71),(R (R Z5616 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R (R Z7592 u28 28) u104 104),Z1210,Z1210⟩,(R u36 Z2042 36),Z3352⟩,⟨⟨Z609,(R (R Z5837 u63 63) u127 127),Z609,Z609⟩,⟨Z1427,(R Z7777 u104 104),Z1427,Z1427⟩,Z2339,Z4083⟩,⟨⟨(R Z779 u12 12),(R (R Z6841 u28 28) u68 68),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1634,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5429,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1067 117),(R Z7276 u116 116),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z1873,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z440,(R (R (R Z5724 u63 63) u107 107) u127 127),Z440,Z440⟩,⟨(R u57 Z1242 57),(R Z7649 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2136,Z3418⟩,⟨⟨(R Z651 u69 69),(R (R Z5868 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7808 u104 104),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2396,Z4274⟩,⟨⟨(R u76 Z803 76),(R (R Z6864 u68 68) u104 104),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u65 Z1692 65),Z2657,Z4989⟩⟩,⟨⟨⟨Z292,Z5491,Z292,Z292⟩,⟨Z1114,(R Z7361 u28 28),Z1114,Z1114⟩,Z1928,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z478 76),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7729,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2198,Z3495⟩,⟨⟨Z692,(R (R Z6682 u104 104) u116 116),Z692,Z692⟩,⟨(R u126 Z1535 126),(R (R Z7846 u104 104) u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2459,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z884,(R Z6922 u28 28),Z884,Z884⟩,Z1743,(R u36 Z2680 36),(R (R Z5050 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5297 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z7001,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1791,Z2884⟩,⟨⟨(R u71 Z332 71),Z5566,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z7469 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u7 Z1995 7),(R u126 Z3303 126)⟩,⟨⟨(R u76 Z579 76),(R Z5805 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1388,(R (R Z7760 u28 28) u104 104),Z1388,Z1388⟩,(R u76 Z2284 76),Z3757⟩,⟨⟨(R u71 Z739 71),(R (R Z6796 u28 28) u68 68),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1600,(R u121 Z2542 121),Z4654⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5388 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z7142,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,(R u36 Z1829 36),(R u57 Z2941 57)⟩,⟨⟨(R u1 Z392 1),Z5635,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),(R Z7607 u104 104),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u36 Z2048 36),Z3372⟩,⟨⟨Z626,(R (R Z5846 u63 63) u127 127),Z626,Z626⟩,⟨(R u84 Z1431 84),(R Z7787 u104 104),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2346 u125 125),Z4114⟩,⟨⟨Z787,(R (R (R Z6846 u28 28) u68 68) u116 116),Z787,Z787⟩,Z1646,(R (R Z2608 u116 116) u118 118),Z4934⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5459,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z7313,Z1082,Z1082⟩,(R Z1897 u53 53),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z458,(R (R Z5737 u63 63) u127 127),Z458,Z458⟩,⟨(R u121 Z1265 121),(R (R Z7680 u104 104) u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3427⟩,⟨⟨Z657,(R (R Z6010 u68 68) u104 104),Z657,Z657⟩,⟨Z1481,(R Z7815 u116 116),Z1481,Z1481⟩,Z2408,Z4307⟩,⟨⟨(R u1 Z823 1),(R (R Z6869 u68 68) u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u65 Z1700 65),(R Z2661 u116 116),Z5016⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5498 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1126 u118 118),(R Z7372 u104 104),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3103⟩,⟨⟨(R u76 Z482 76),Z5772,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1320,(R (R Z7736 u28 28) u104 104),Z1320,Z1320⟩,Z2209,Z3505⟩,⟨⟨Z701,(R (R Z6729 u68 68) u116 116),Z701,Z701⟩,(R u126 Z1542 126),(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4518 u107 107)⟩,⟨⟨(R u84 Z894 84),(R Z6954 u104 104),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1756,(R u117 Z2764 117),Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5310,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R Z7014 u116 116),(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R Z1816 u100 100) u107 107),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z338 7),(R (R Z5576 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z7488 u116 116),Z1182,Z1182⟩,(R u71 Z2019 71),(R Z3315 u127 127)⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1392,(R (R Z7764 u28 28) u116 116),Z1392,Z1392⟩,Z2310,Z3854⟩,⟨⟨(R u71 Z746 71),(R Z6811 u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1604 u127 127),(R u121 (R u117 Z2550 117) 121),Z4667⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5402 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u53 53),Z7181,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u36 Z1833 36),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u65 Z421 65),(R (R Z5646 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1223,(R Z7618 u104 104),Z1223,Z1223⟩,(R u57 Z2089 57),Z3384⟩,⟨⟨Z635,Z5854,Z635,Z635⟩,⟨(R u76 Z1436 76),(R Z7794 u116 116),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u126 Z2382 126),Z4226⟩,⟨⟨(R u76 Z795 76),(R (R Z6854 u68 68) u116 116),(R u76 Z795 76),(R u76 Z795 76)⟩,Z1654,Z2619,Z4950⟩⟩,⟨⟨⟨Z267,Z5466,Z267,Z267⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z7338 u104 104),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u117 Z1903 117),(R u57 Z3022 57)⟩,⟨⟨(R Z462 u12 12),(R (R Z5746 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1274 121),(R (R Z7695 u28 28) u116 116),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2173,Z3443⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z6558 u28 28),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1490,Z7827,Z1490,Z1490⟩,Z2431,Z4342⟩,⟨⟨(R u65 Z847 65),(R (R Z6875 u68 68) u104 104),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1706,Z2665,(R (R (R Z5028 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5519,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R Z7381 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z1957,(R Z3119 u116 116)⟩,⟨⟨Z486,(R (R Z5778 u63 63) u127 127),Z486,Z486⟩,⟨Z1337,(R Z7742 u28 28),Z1337,Z1337⟩,Z2243,Z3522⟩,⟨⟨Z705,(R Z6757 u68 68),Z705,Z705⟩,Z1547,Z2486,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),Z6965,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1760 u100 100),(R (R (R u117 Z2770 117) u118 118) u125 125),Z5229⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5275,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,(R Z6980 u116 116),Z908,Z908⟩,Z1765,(R u117 Z2852 117)⟩,⟨⟨(R u71 Z321 71),Z5540,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z7443,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z1975 u118 118),(R u126 Z3203 126)⟩,⟨⟨(R u76 Z522 76),(R (R Z5788 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,(R Z7750 u28 28),Z1358,Z1358⟩,(R u36 Z2250 36),Z3612⟩,⟨⟨(R u7 Z716 7),(R Z6773 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1579 u63 63),(R Z2505 u104 104),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5363,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),(R Z7025 u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u36 Z1822 36),(R (R (R Z2925 u104 104) u116 116) u118 118)⟩,⟨⟨(R u7 Z343 7),Z5598,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1202,(R Z7550 u116 116),Z1202,Z1202⟩,(R u36 Z2035 36),Z3327⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z5827 u63 63) u127 127),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1424,Z7772,Z1424,Z1424⟩,Z2325,Z4059⟩,⟨⟨Z758,(R Z6832 u68 68),Z758,Z758⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2576,Z4698⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1058 117),(R Z7254 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u36 Z1838 36),(R u121 Z2961 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5716 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1232,Z7636,Z1232,Z1232⟩,(R u121 Z2126 121),Z3412⟩,⟨⟨(R Z647 u69 69),(R (R Z5862 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1447,(R Z7801 u116 116),Z1447,Z1447⟩,(R u126 Z2391 126),Z4259⟩,⟨⟨Z800,(R Z6860 u68 68),Z800,Z800⟩,Z1659,Z2651,Z4976⟩⟩,⟨⟨⟨Z289,(R Z5478 u107 107),Z289,Z289⟩,⟨Z1108,(R Z7356 u28 28),Z1108,Z1108⟩,(R Z1919 u69 69),(R u121 Z3059 121)⟩,⟨⟨Z473,(R Z5755 u107 107),Z473,Z473⟩,⟨Z1288,(R Z7723 u104 104),Z1288,Z1288⟩,Z2187,Z3471⟩,⟨⟨Z683,(R Z6622 u116 116),Z683,Z683⟩,⟨(R Z1499 u125 125),(R Z7843 u104 104),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2452 u107 107) u127 127),Z4371⟩,⟨⟨Z864,Z6894,Z864,Z864⟩,(R u36 Z1726 36),(R u36 Z2674 36),Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z6996 u28 28) u104 104),Z917,Z917⟩,(R u36 Z1773 36),(R u117 Z2864 117)⟩,⟨⟨(R u71 Z329 71),(R Z5557 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R Z7451 u28 28) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u7 Z1986 7),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u76 Z573 76),(R Z5799 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1381,(R (R Z7754 u28 28) u104 104),Z1381,Z1381⟩,(R u36 Z2259 36),Z3666⟩,⟨⟨(R u7 Z723 7),(R Z6786 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1585,(R u121 Z2535 121),Z4643⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5379,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z7061,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,(R u36 Z1826 36),(R (R (R Z2930 u104 104) u116 116) u118 118)⟩,⟨⟨(R u71 Z368 71),(R Z5622 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,(R Z7594 u28 28),Z1212,Z1212⟩,Z2044,Z3353⟩,⟨⟨Z620,Z5838,Z620,Z620⟩,⟨(R u84 (R u76 Z1428 76) 84),Z7778,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R Z2342 u125 125),(R Z4086 u107 107)⟩,⟨⟨(R Z780 u12 12),(R (R (R Z6843 u28 28) u68 68) u104 104),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1639,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4729 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5454,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u69 69),(R (R Z7285 u104 104) u116 116),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1876,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z446,(R (R Z5731 u63 63) u127 127),Z446,Z446⟩,⟨(R u57 Z1244 57),Z7667,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2138,Z3422⟩,⟨⟨Z652,(R (R Z5872 u63 63) u127 127),Z652,Z652⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7809 u104 104),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2401,Z4275⟩,⟨⟨Z808,(R Z6865 u68 68),Z808,Z808⟩,(R u65 Z1694 65),Z2658,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,Z5492,Z293,Z293⟩,⟨Z1116,Z7362,Z1116,Z1116⟩,Z1931,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z479 76),(R (R Z5767 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7733 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2204,Z3498⟩,⟨⟨Z693,(R (R Z6721 u28 28) u68 68),Z693,Z693⟩,⟨(R u126 Z1536 126),(R Z7851 u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2461,Z4442⟩,⟨⟨(R Z887 u20 20),Z6925,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1744,(R u36 Z2683 36),Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5301,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),(R Z7004 u104 104),(R Z942 u20 20),(R Z942 u20 20)⟩,Z1803,Z2885⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5570,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1172 71),(R Z7472 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u7 Z1997 7),(R u126 Z3304 126)⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1389,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1389,Z1389⟩,(R u76 Z2287 76),Z3823⟩,⟨⟨(R u71 Z740 71),(R Z6798 u68 68),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1601 u127 127),(R u121 (R u117 Z2544 117) 121),Z4662⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z7153 u104 104),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,(R u36 Z1830 36),(R u57 Z2945 57)⟩,⟨⟨(R u1 Z398 1),Z5636,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R Z7613 u104 104),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2054,Z3373⟩,⟨⟨Z628,Z5850,Z628,Z628⟩,⟨(R u76 Z1432 76),(R Z7788 u104 104),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R Z2347 u125 125),Z4115⟩,⟨⟨Z788,(R Z6848 u68 68),Z788,Z788⟩,Z1650,(R Z2611 u118 118),Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5461,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z7325,Z1088,Z1088⟩,Z1899,Z3018⟩,⟨⟨Z459,Z5740,Z459,Z459⟩,⟨(R u121 Z1268 121),(R Z7691 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3428⟩,⟨⟨Z663,(R (R Z6022 u68 68) u116 116),Z663,Z663⟩,⟨Z1484,(R Z7821 u116 116),Z1484,Z1484⟩,Z2412,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u1 Z827 1),(R Z6871 u68 68),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u65 Z1701 65),(R Z2662 u116 116),Z5018⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5502 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1127 u118 118),(R Z7375 u116 116),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3107⟩,⟨⟨Z483,(R (R Z5773 u63 63) u127 127),Z483,Z483⟩,⟨Z1322,(R Z7737 u28 28),Z1322,Z1322⟩,(R Z2210 u171 171),Z3517⟩,⟨⟨Z702,(R Z6741 u68 68),Z702,Z702⟩,(R u126 Z1544 126),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z897,(R Z6957 u116 116),Z897,Z897⟩,Z1757,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z5213 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5311 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),Z7016,(R u84 Z950 84),(R u84 Z950 84)⟩,(R Z1817 u107 107),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z339 7),(R (R Z5580 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,(R Z7524 u28 28),Z1184,Z1184⟩,(R u71 Z2021 71),Z3317⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1393,(R (R Z7766 u28 28) u116 116),Z1393,Z1393⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3866⟩,⟨⟨(R u71 Z748 71),(R (R Z6813 u68 68) u104 104),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1605 u127 127),(R u121 (R u117 Z2551 117) 121),(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5405,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1049 u53 53),Z7208,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u36 Z1834 36),(R u121 Z2951 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z5652 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,(R Z7624 u104 104),Z1224,Z1224⟩,(R u57 Z2095 57),Z3385⟩,⟨⟨Z638,Z5855,Z638,Z638⟩,⟨(R u84 (R u76 Z1437 76) 84),Z7797,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u126 Z2384 126),Z4227⟩,⟨⟨(R u76 Z796 76),(R Z6856 u68 68),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1655,Z2620,(R Z4957 u107 107)⟩⟩,⟨⟨⟨Z269,Z5471,Z269,Z269⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z7339,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u117 Z1905 117),(R u57 Z3032 57)⟩,⟨⟨(R u76 Z467 76),Z5750,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),(R Z7696 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2177,Z3445⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z6562 u28 28) u116 116),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1495 u125 125),(R Z7828 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R Z2448 u107 107) u127 127),Z4343⟩,⟨⟨(R u65 Z849 65),(R (R (R Z6876 u68 68) u104 104) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1712,Z2667,(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5532,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R Z7390 u104 104) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z1968,Z3120⟩,⟨⟨Z491,Z5781,Z491,Z491⟩,⟨Z1338,(R (R Z7743 u28 28) u104 104),Z1338,Z1338⟩,(R u36 Z2244 36),Z3545⟩,⟨⟨(R u7 Z707 7),(R (R Z6759 u68 68) u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1553,Z2487,(R Z4594 u107 107)⟩,⟨⟨(R u84 Z904 84),(R Z6969 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1761 u100 100),(R (R u117 Z2771 117) u125 125),Z5233⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5276 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R Z6993 u28 28),Z909,Z909⟩,(R u36 Z1767 36),(R u117 Z2854 117)⟩,⟨⟨(R u71 Z322 71),Z5549,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z7445 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z1976 u104 104) u118 118),(R u126 Z3205 126)⟩,⟨⟨(R u76 Z525 76),(R Z5794 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z7751 u28 28),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u36 Z2253 36),Z3613⟩,⟨⟨(R u7 Z719 7),(R (R Z6774 u68 68) u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1580,(R Z2506 u104 104),(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5364 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z998 84),(R Z7028 u104 104),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u36 Z1823 36),(R (R Z2926 u116 116) u118 118)⟩,⟨⟨(R u7 Z344 7),Z5606,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),(R (R Z7559 u104 104) u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u36 Z2036 36),Z3328⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z5831 u63 63) u127 127),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u84 Z1425 84),(R Z7774 u116 116),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2330,Z4079⟩,⟨⟨Z772,(R (R Z6834 u68 68) u104 104),Z772,Z772⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5416 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z7255 u28 28) u116 116),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R u36 Z1839 36) u164 164),(R u121 Z2962 121)⟩,⟨⟨(R u65 Z431 65),(R Z5722 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z7646 u28 28),Z1235,Z1235⟩,(R u121 Z2128 121),Z3413⟩,⟨⟨(R Z649 u69 69),Z5866,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1461,(R Z7803 u104 104),Z1461,Z1461⟩,(R u126 Z2393 126),Z4263⟩,⟨⟨(R u76 Z801 76),(R (R Z6861 u68 68) u116 116),(R u76 Z801 76),(R u76 Z801 76)⟩,(R u1 Z1672 1),Z2655,Z4977⟩⟩,⟨⟨⟨Z290,(R (R (R Z5480 u63 63) u107 107) u127 127),Z290,Z290⟩,⟨Z1110,(R (R Z7357 u28 28) u104 104),Z1110,Z1110⟩,Z1924,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z476,(R Z5758 u107 107),Z476,Z476⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R Z7725 u104 104) u116 116),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,Z2188,Z3472⟩,⟨⟨Z686,(R Z6634 u104 104),Z686,Z686⟩,⟨(R u126 Z1530 126),(R (R Z7844 u104 104) u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2453 u107 107) u127 127),Z4394⟩,⟨⟨Z873,Z6910,Z873,Z873⟩,Z1729,Z2677,(R (R Z5046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5291 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,(R Z6998 u28 28),Z928,Z928⟩,Z1779,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z7458,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u7 Z1990 7),(R u126 Z3301 126)⟩,⟨⟨(R u76 Z575 76),(R Z5800 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1386,(R Z7756 u28 28),Z1386,Z1386⟩,Z2280,Z3696⟩,⟨⟨(R u7 Z725 7),(R (R Z6788 u68 68) u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1590,(R u121 (R u117 Z2538 117) 121),(R (R Z4647 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5381 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z7075,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u36 Z1827 36),(R u57 Z2939 57)⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u84 Z1213 84),(R (R Z7595 u28 28) u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2046,Z3355⟩,⟨⟨Z621,Z5841,Z621,Z621⟩,⟨(R u84 Z1429 84),Z7779,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2344 u125 125),(R Z4087 u107 107)⟩,⟨⟨(R Z783 u12 12),(R (R Z6844 u28 28) u68 68),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1641,Z2596,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5455 u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1076,Z7295,Z1076,Z1076⟩,Z1893,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z450,Z5732,Z450,Z450⟩,⟨(R u57 Z1245 57),(R Z7668 u104 104),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2151,Z3424⟩,⟨⟨Z653,(R Z5998 u68 68),Z653,Z653⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z7810 u104 104) u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2402,(R Z4279 u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z6866 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u65 Z1695 65),Z2659,Z5002⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5493 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1119,Z7367,Z1119,Z1119⟩,Z1937,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u76 Z480 76),Z5768,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7734 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2207,Z3501⟩,⟨⟨Z699,(R Z6724 u68 68),Z699,Z699⟩,⟨(R u126 Z1539 126),(R Z7852 u116 116),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2463,Z4463⟩,⟨⟨(R u84 Z891 84),(R Z6936 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1746,(R u117 Z2757 117),(R (R Z5055 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5305,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z945 84),Z7006,(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R Z1813 u100 100) u107 107),Z2888⟩,⟨⟨(R u7 Z335 7),(R (R Z5571 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R Z7481 u104 104) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u71 Z2016 71),(R u126 Z3305 126)⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1390,(R (R Z7762 u28 28) u104 104),Z1390,Z1390⟩,(R (R Z2289 u100 100) u107 107),Z3824⟩,⟨⟨(R u71 Z742 71),(R Z6799 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1602 u127 127),(R u121 Z2547 121),Z4663⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5396 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z7156 u116 116),Z1023,Z1023⟩,(R u36 Z1831 36),(R u57 Z2946 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z5637 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1221 84),Z7615,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2083,Z3375⟩,⟨⟨Z631,(R (R Z5851 u63 63) u127 127),Z631,Z631⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z7789 u104 104) u116 116),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u126 Z2377 126),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u76 Z790 76),(R Z6849 u68 68),(R u76 Z790 76),(R u76 Z790 76)⟩,Z1652,(R (R Z2612 u116 116) u118 118),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5462,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z7333 u28 28),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u117 Z1900 117),(R u57 Z3020 57)⟩,⟨⟨Z460,Z5741,Z460,Z460⟩,⟨(R u121 Z1270 121),(R (R Z7692 u28 28) u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3430⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z6534 u28 28),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1485,(R Z7823 u104 104),Z1485,Z1485⟩,Z2423,(R Z4334 u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R Z6872 u68 68) u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u65 Z1703 65),(R Z2663 u116 116),(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5507 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1128 u118 118),Z7377,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3116⟩,⟨⟨Z484,Z5776,Z484,Z484⟩,⟨Z1331,(R (R Z7739 u28 28) u116 116),Z1331,Z1331⟩,(R Z2213 u171 171),Z3519⟩,⟨⟨Z703,(R (R Z6743 u68 68) u104 104),Z703,Z703⟩,(R u126 Z1545 126),(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4555 u107 107)⟩,⟨⟨(R u84 Z901 84),Z6959,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1758,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z5221 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5312 u63 63) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z952 84),(R Z7017 u104 104),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u36 Z1819 36),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),Z5584,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,(R Z7528 u28 28),Z1191,Z1191⟩,(R u71 Z2022 71),Z3319⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z5822 u63 63) u127 127),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1421,(R (R Z7768 u28 28) u116 116),Z1421,Z1421⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3868⟩,⟨⟨(R u71 Z749 71),(R (R Z6816 u68 68) u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1606,Z2560,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z5407 u63 63) u127 127),Z88,Z88⟩,⟨(R u117 Z1053 117),Z7231,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u36 Z1835 36),(R u121 Z2955 121)⟩,⟨⟨(R u65 Z424 65),(R Z5708 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),(R (R Z7625 u104 104) u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u121 Z2115 121),Z3386⟩,⟨⟨Z641,(R (R Z5856 u63 63) u127 127),Z641,Z641⟩,⟨(R u84 Z1438 84),(R Z7798 u104 104),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u126 Z2386 126),Z4243⟩,⟨⟨(R u76 Z797 76),(R Z6857 u68 68),(R u76 Z797 76),(R u76 Z797 76)⟩,Z1656,Z2623,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨Z285,(R (R Z5472 u63 63) u127 127),Z285,Z285⟩,⟨Z1103,Z7340,Z1103,Z1103⟩,(R u117 Z1909 117),(R u57 Z3033 57)⟩,⟨⟨(R u76 Z469 76),(R (R Z5751 u63 63) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1277 121),Z7698,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2183,Z3446⟩,⟨⟨Z679,(R Z6566 u28 28),Z679,Z679⟩,⟨(R Z1496 u125 125),(R Z7830 u116 116),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2449 u107 107),Z4358⟩,⟨⟨(R u65 Z854 65),(R Z6878 u68 68),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1720,Z2668,Z5040⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5533 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z7424 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z1971 u104 104) u118 118),(R Z3121 u116 116)⟩,⟨⟨(R Z514 u12 12),(R (R Z5782 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1340,(R Z7745 u28 28),Z1340,Z1340⟩,Z2245,Z3550⟩,⟨⟨(R u7 Z710 7),(R (R Z6762 u68 68) u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1554,Z2490,(R Z4595 u107 107)⟩,⟨⟨(R u84 Z905 84),Z6970,(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z1762 u100 100),Z2825,Z5245⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21160 ok21160)
