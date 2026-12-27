import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s32735 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981879286095626284) (lf 7231979457584931782704) (lf 90117)) (node (lf 15369412773) (lf 1026915279751938092) (lf 15369412773) (lf 15369412773)) (node (lf 126457663250566) (lf 136353669906516) (lf 126457663250566) (lf 126457663250566)) (node (lf 1126030764565946594) (lf 7010438362724686807048) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 9740205143287027277830) (lf 116554004594699) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449485359) (lf 8633995059783214399540) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 1103478674856214536) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 8781316788803793485836) (lf 1859795) (lf 1859795))) (node (node (lf 46732801155093) (lf 9150395792063801491480) (lf 46732801155093) (lf 46732801155093)) (node (lf 65425170161703) (lf 125356540198966) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769369) (lf 1130522263792844822) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 7305766418486741418004) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 819740899860201500) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935583414) (lf 14227767368) (lf 105565935583414) (lf 105565935583414)) (node (lf 15369789635) (lf 1103512762401538096) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 7969885237237047148570) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597573) (lf 954862086377865268) (lf 1071961177267748926) (lf 1597573)) (node (lf 15503581351) (lf 1053936877918928940) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385788735498) (lf 16643981398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 8781388844198808289288) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017446539126980612) (lf 136348502523990) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 9150566944242804670516) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 1103512759717183496) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 7969687071156861091852) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 1035911484024619032) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 116560715481146) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905995) (lf 1130500274499485732) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195163) (lf 8191102048734865047574) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 112160655638556) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231119024) (lf 1053968763756265544) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676901) (lf 1130514569895690302) (lf 15906676901) (lf 15906676901)) (node (lf 774702708119928856) (lf 999900283352629284) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 4630585349) (lf 1008906381418037302) (lf 7969876249829001691198) (lf 4630585349)) (node (lf 1515685) (lf 125355869110316) (lf 1515685) (lf 1515685)) (node (lf 42336231399437) (lf 128657893703776) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584202800) (lf 891813890416492552) (lf 7584202800) (lf 7584202800))) (node (node (lf 385055) (lf 1117015861950873696) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 8633913996089433210934) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 1130512367516958732) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105581) (lf 972878683977744396) (lf 2105581) (lf 2105581))) (node (node (lf 819738705199775878) (lf 1035911484024733720) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16711622837) (lf 136351925076026) (lf 16711622837) (lf 16711622837)) (node (lf 52232909938767) (lf 138001058676774) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309867) (lf 1071957876451164182) (lf 3309867) (lf 3309867))) (node (node (lf 12953297049) (lf 8486529180390187106332) (lf 12953297049) (lf 12953297049)) (node (lf 55530236715075) (lf 123158993305676) (lf 55530236715075) (lf 55530236715075)) (node (lf 16577781959) (lf 1130522267282505802) (lf 16577781959) (lf 16577781959)) (node (lf 1116976279532273688) (lf 909828290939273254) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 7231862348606289805445) (lf 1053947874981527616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 8265006135112823734324) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 131957099724906) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 8191246156226359771144) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 6862891440528599253016) (lf 10134659219) (lf 10134659219)) (node (lf 3557179412) (lf 8634031089679745056822) (lf 3557179412) (lf 3557179412)) (node (lf 66526426882133) (lf 1130525562193559572) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 6051225691885624573972) (lf 3260675) (lf 3260675))) (node (node (lf 12416393367) (lf 136349643374616) (lf 12416393367) (lf 12416393367)) (node (lf 137451705688218) (lf 123158187999296) (lf 137451705688218) (lf 137451705688218)) (node (lf 794712) (lf 138001997414442) (lf 794712) (lf 794712)) (node (lf 3162439) (lf 747682203357724698) (lf 3162439) (lf 3162439))) (node (node (lf 1017911383462019235) (lf 819749695013699628) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 954875284410613892) (lf 14227783764) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16712081637) (lf 7969624018563054534664) (lf 16712081637) (lf 16712081637)) (node (lf 85771235803164) (lf 972874282441244714) (lf 85771235803164) (lf 85771235803164))))) (node (node (node (node (lf 286727) (lf 1053936877918584843) (lf 7305793455477668479024) (lf 286727)) (node (lf 125905692565637) (lf 8633995055385167888428) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 14630469718) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177963) (lf 7969669054559328321544) (lf 16175177963) (lf 16175177963))) (node (node (lf 106507) (lf 1080980467862077524) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 8043735278220454035508) (lf 4228243495) (lf 4228243495)) (node (lf 16175079629) (lf 1103486371437723656) (lf 16175079629) (lf 16175079629)) (node (lf 2040053) (lf 6493929530858903093260) (lf 2040053) (lf 2040053))) (node (node (lf 86321931657363) (lf 7822257240352062128152) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091751) (lf 131953610063926) (lf 105015777091751) (lf 105015777091751)) (node (lf 103972048106303450790821912) (lf 1130494776270176282) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326223) (lf 828747003898052630) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 7822257242551085383708) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 131948912230472) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 134703463465030) (lf 15504007331) (lf 15504007331)) (node (lf 3244399) (lf 7305658340891777351716) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597575) (lf 1026919680147488820) (lf 999906881764573252) (lf 1597575)) (node (lf 12416508069) (lf 8265123224305089069100) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 8634112174264247173210) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503516619794991923246) (lf 8191102041038283653128) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552835717) (lf 1138774) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 9150593965840568942644) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 1130488178260787212) (lf 1744981) (lf 1744981)) (node (lf 991350) (lf 747674506776330252) (lf 991350) (lf 991350))) (node (node (lf 7822122132367603810436) (lf 10201137176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 12482953274) (lf 12416639157) (lf 12416639157)) (node (lf 51683154083914) (lf 1103489671851704356) (lf 51683154083914) (lf 51683154083914)) (node (lf 3178789) (lf 972859988790034454) (lf 3178789) (lf 3178789))) (node (node (lf 1946320908) (lf 116558702215196) (lf 1946320908) (lf 1946320908)) (node (lf 5033746499) (lf 16107044936) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365639) (lf 1130534361105285182) (lf 61029808365639) (lf 61029808365639)) (node (lf 837753102903230488) (lf 7969876235535350530084) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 2483200005) (lf 981886982408585274) (lf 8781541996272953114686) (lf 2483200005)) (node (lf 1450121) (lf 128654404042796) (lf 1450121) (lf 1450121)) (node (lf 5167939596) (lf 8855473108646722584676) (lf 5167939596) (lf 5167939596)) (node (lf 1974511) (lf 1071957875511640072) (lf 1974511) (lf 1974511))) (node (node (lf 1695883) (lf 15301640203) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 105565330604086) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070629994644) (lf 1130534357749841932) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17249018081) (lf 7969849200743446724620) (lf 17249018081) (lf 17249018081))) (node (node (lf 100065692762246) (lf 8265123213309972791320) (lf 100065692762246) (lf 100065692762246)) (node (lf 136902151184537) (lf 8633995066380284166208) (lf 136902151184537) (lf 136902151184537)) (node (lf 12913148743045081579550) (lf 1103490771497566246) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244337) (lf 7305793441184017317910) (lf 3244337) (lf 3244337))) (node (node (lf 12886179992) (lf 8634112140179386712092) (lf 12886179992) (lf 12886179992)) (node (lf 55531042054213) (lf 8634112166567665778764) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 1130525566756962392) (lf 127008828350631) (lf 127008828350631)) (node (lf 774704907143184412) (lf 7231979452087373643814) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 319495) (lf 119855827861576) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 954862082686779444) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1130480481410842632) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 5682263784414951669772) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 85772107743256) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 1026920777310191670) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 1130494776001740822) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 747678904822841364) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007063) (lf 8412490002516081475612) (lf 119309428007063) (lf 119309428007063)) (node (lf 35738356244535) (lf 8634112159970596012096) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843423) (lf 138003608223786) (lf 1843423) (lf 1843423)) (node (lf 3293511) (lf 101165404864538) (lf 3293511) (lf 3293511))) (node (node (lf 55528894275589) (lf 8633895976193365557292) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 9150593983432754987092) (lf 1630279) (lf 1630279)) (node (lf 136355549855972) (lf 6124985639985762959368) (lf 136355549855972) (lf 136355549855972)) (node (lf 1116978478823964700) (lf 130854232637482) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 286739) (lf 11543085067) (lf 7969903263730184568880) (lf 286739)) (node (lf 10846928735012479320070) (lf 8265096202707324796972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50033081294923) (lf 1053967664244621398) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177957) (lf 828747002958528520) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155211) (lf 119852807929867) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 9150539922645040398388) (lf 12819243183) (lf 12819243183)) (node (lf 16107962574) (lf 1103490769484300296) (lf 16107962574) (lf 16107962574)) (node (lf 8121147495) (lf 8191029985643268849676) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670547) (lf 7527136356769936703512) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841255) (lf 102260353335354) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930329) (lf 1130507970409906202) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293461) (lf 738672805079711766) (lf 3293461) (lf 3293461))) (node (node (lf 120409073885339) (lf 8412580074508629049372) (lf 120409073885339) (lf 120409073885339)) (node (lf 532528) (lf 1053965465221333064) (lf 532528) (lf 532528)) (node (lf 1876069) (lf 134704671424600) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 972867685371428900) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 1116991672695062580) (lf 999907981276201030) (lf 1335443)) (node (lf 11879637129) (lf 119858310889516) (lf 11879637129) (lf 11879637129)) (node (lf 129207314800843) (lf 128657491050586) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080995317913796814) (lf 7010555456314998652936) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 918828891447050372) (lf 1053962166686400519) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030849709) (lf 9150611980239078457396) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216547348) (lf 1103478675124649996) (lf 48384216547348) (lf 48384216547348)) (node (lf 17249018041) (lf 101164465340428) (lf 17249018041) (lf 17249018041))) (node (node (lf 7822230220957885309060) (lf 8043735262827291246616) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 136902151184567) (lf 123157785346106) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 1130514568150859812) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 7969786155846221561878) (lf 3211559) (lf 3211559))) (node (node (lf 10537312397) (lf 1053928081825906716) (lf 10537312397) (lf 10537312397)) (node (lf 15235326147) (lf 9150539935839179931724) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1130525565414785092) (lf 61029808136231) (lf 61029808136231)) (node (lf 954846689523597323) (lf 8191327236412815376420) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 11074084997) (lf 1035930177937129530) (lf 8781650082664010203198) (lf 11074084997)) (node (lf 58827831877675) (lf 819754093060210740) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 128658162139236) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177905) (lf 7969849198544423469064) (lf 16175177905) (lf 16175177905))) (node (node (lf 113261375733894) (lf 1080992560946429959) (lf 113261375733894) (lf 113261375733894)) (node (lf 12148170899) (lf 1026920777310076982) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 137998641741844) (lf 52232641470535) (lf 52232641470535)) (node (lf 17248821441) (lf 8191246158425383026700) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945346057) (lf 9150593950447406153752) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576115755) (lf 9150539929242110165056) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160269373646) (lf 1130525563401519142) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244351) (lf 8191246163922941165590) (lf 3244351) (lf 3244351))) (node (node (lf 15033958552) (lf 9150666010240467468316) (lf 15033958552) (lf 15033958552)) (node (lf 117111747289283) (lf 128656551526476) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 5534653800828964536328) (lf 135805189808295) (lf 135805189808295)) (node (lf 819740903416971292) (lf 7453376409769309945894) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1368199) (lf 112159246434380) (lf 1368199) (lf 1368199)) (node (lf 129754184655012) (lf 1035926877187407924) (lf 129754184655012) (lf 129754184655012)) (node (lf 1695943) (lf 1130485978969063432) (lf 1695943) (lf 1695943)) (node (lf 2007219) (lf 6493920523659648335884) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 8264916047727113371672) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 9150566945342316298294) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 138001058545686) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 855765297221943316) (lf 3293449) (lf 3293449))) (node (node (lf 119307280490633) (lf 94568469331996) (lf 119307280490633) (lf 119307280490633)) (node (lf 96111964126363120197550110) (lf 136352327729216) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17248821465) (lf 1130507971886301232) (lf 17248821465) (lf 17248821465)) (node (lf 3244363) (lf 7969786158045244817434) (lf 3244363) (lf 3244363))) (node (node (lf 12148056227) (lf 8043618180232095678508) (lf 12148056227) (lf 12148056227)) (node (lf 56630151028807) (lf 125358553464916) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076604459) (lf 7231790284410349322248) (lf 61030076604459) (lf 61030076604459)) (node (lf 810742500255236140) (lf 1071961172301299754) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 1106053) (lf 864790093561856052) (lf 891817192172601406) (lf 1106053)) (node (lf 11745419427) (lf 116559775957036) (lf 11745419427) (lf 11745419427)) (node (lf 58829979607107) (lf 15435874390) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 6493992579054663139336) (lf 15906676909) (lf 15906676909))) (node (node (lf 42333143932933) (lf 125353386082390) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040583343) (lf 1053941275965440052) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 1103500665089097736) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 6493947545257412608012) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516071190661) (lf 83568655663128) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505322647) (lf 954865381355978810) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354006204568) (lf 1130525562596212762) (lf 136354006204568) (lf 136354006204568)) (node (lf 3277079) (lf 8191093041535610290198) (lf 3277079) (lf 3277079))) (node (node (lf 981886983818403978) (lf 10469572636) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 17248559295) (lf 1053967664244621384) (lf 17248559295) (lf 17248559295)) (node (lf 6778552356) (lf 134706147819630) (lf 6778552356) (lf 6778552356)) (node (lf 702645113813434392) (lf 7969786163542802956324) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1089541) (lf 918834388870463542) (lf 999917876880851032) (lf 1089541)) (node (lf 1368201) (lf 123156845821996) (lf 1368201) (lf 1368201)) (node (lf 8634058124478226456714) (lf 9150612004428334268512) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1080995317645164718) (lf 8191147077034557440008) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253969) (lf 14630469643) (lf 253969) (lf 253969)) (node (lf 16174686381) (lf 128654940913716) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530437) (lf 1130507969470382092) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056411) (lf 828759097855049740) (lf 2056411) (lf 2056411))) (node (node (lf 84023517438318590189256710) (lf 9150539907251877609496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526453) (lf 126456320278586) (lf 12953526453) (lf 12953526453)) (node (lf 1126021967331803290) (lf 137999849701414) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326247) (lf 891813891356016662) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 8412724189696705167388) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 9150566957436944203852) (lf 14161633475) (lf 14161633475)) (node (lf 15504007367) (lf 1103503967784779846) (lf 15504007367) (lf 15504007367)) (node (lf 981868290979348504) (lf 828759099599880230) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 13221601413) (lf 12483387450) (lf 7969903275824812474438) (lf 13221601413)) (node (lf 1417261) (lf 8633895980591412068404) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 9150639029324633423974) (lf 13758931085) (lf 13758931085)) (node (lf 17248952497) (lf 7969876220142187741192) (lf 17248952497) (lf 17248952497))) (node (node (lf 1204243) (lf 16107044875) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 112162400469046) (lf 12550824099) (lf 12550824099)) (node (lf 4353854988144777773078) (lf 1130507970007253012) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3195139) (lf 675621310784782356) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 125354526933016) (lf 84122774184073) (lf 84122774184073)) (node (lf 34088820293674) (lf 8634058116775067467840) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510329944) (lf 16845832234) (lf 6510329944) (lf 6510329944)) (node (lf 3178821) (lf 738675004102967322) (lf 3178821) (lf 3178821))) (node (node (lf 11208532131) (lf 8412526040109193527340) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 1035944469373567060) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 6493884492663606050824) (lf 1892581) (lf 1892581)) (node (lf 954848891969896476) (lf 8191327237512327004198) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 9739988966106397196292) (lf 1053954472319729740) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 7822338320538517733428) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 1103473177297993736) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 7305577262904345001996) (lf 2023603) (lf 2023603))) (node (node (lf 29139004465171) (lf 810731500642664472) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307680295) (lf 8486529194683838267446) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972287513) (lf 1103490770423824406) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 882806691967041556) (lf 3244301) (lf 3244301))) (node (node (lf 14564139161) (lf 8633886960198017777692) (lf 14564139161) (lf 14564139161)) (node (lf 106115691405495) (lf 1008922871206674504) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 1130514568956166192) (lf 7181475939) (lf 7181475939)) (node (lf 3277145) (lf 972878684917268506) (lf 3277145) (lf 3277145))) (node (node (lf 12148121765) (lf 9150449846254446313516) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821735768159698950) (lf 9150639019429028773972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830449360938) (lf 5682272789415183171592) (lf 58830449360938) (lf 58830449360938)) (node (lf 954857688062918700) (lf 891813893100847152) (lf 954857688062918700) (lf 954857688062918700)))))) (node (node (node (node (node (lf 155653) (lf 1008900883859898412) (lf 7453340386469849055280) (lf 155653)) (node (lf 15369281669) (lf 1053936877918814252) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 1053962166686400598) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1126030764565946570) (lf 7231799291609604079624) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 10268778629) (lf 116557561380948) (lf 10268778629) (lf 10268778629)) (node (lf 3154468903) (lf 9150503893848021368884) (lf 3154468903) (lf 3154468903)) (node (lf 15101190349) (lf 1130500272620437512) (lf 15101190349) (lf 15101190349)) (node (lf 1859763) (lf 5682272791614206427148) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 98966247473176) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161687) (lf 126456051843126) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426767385) (lf 1130525562327777302) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 7969849205141493235732) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 8412535038512355262492) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935583406) (lf 123151745466440) (lf 105565935583406) (lf 105565935583406)) (node (lf 15369789603) (lf 1130534360165761072) (lf 15369789603) (lf 15369789603)) (node (lf 3342687) (lf 8781623041275036631066) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1138823) (lf 981883680853491723) (lf 891820490707484740) (lf 1138823)) (node (lf 15503646887) (lf 1080958476085805100) (lf 15503646887) (lf 15503646887)) (node (lf 113813212455107) (lf 123159932829786) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076833871) (lf 6494001586253917896712) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017453136196747268) (lf 136348770959446) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 62126769446957) (lf 119858847760436) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 1130534357481406472) (lf 14698569923) (lf 14698569923)) (node (lf 136356019617974) (lf 828752500785184780) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 117110136348821) (lf 1053925882802536472) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 1008908577555529786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905947) (lf 134702523777060) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244315) (lf 792716001010860054) (lf 3244315) (lf 3244315))) (node (node (lf 1946370068) (lf 8043735265026314502172) (lf 1946370068) (lf 1946370068)) (node (lf 1597507) (lf 15435874376) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 1103500668712976446) (lf 15369543845) (lf 15369543845)) (node (lf 810731504870522904) (lf 1071957877390688292) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1409392645) (lf 1026920779927552054) (lf 7453376422963449479230) (lf 1409392645)) (node (lf 1351817) (lf 8634112148975479734316) (lf 1351817) (lf 1351817)) (node (lf 5167988804) (lf 131956428636256) (lf 5167988804) (lf 5167988804)) (node (lf 925744) (lf 909828288926007304) (lf 925744) (lf 925744))) (node (node (lf 647199) (lf 15033524320) (lf 647199) (lf 647199)) (node (lf 3691421747) (lf 9150422830154240180278) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070630109332) (lf 1130514566540247052) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007277) (lf 999900281742016524) (lf 2007277) (lf 2007277))) (node (node (lf 83573018345606) (lf 1053925882802651160) (lf 83573018345606) (lf 83573018345606)) (node (lf 136901614280857) (lf 105558888218688) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232909938719) (lf 1130507971215212582) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326251) (lf 7305766419586253045782) (lf 3326251) (lf 3326251))) (node (node (lf 15100780697) (lf 8634103132980131954716) (lf 15100780697) (lf 15100780697)) (node (lf 55530505150531) (lf 8634103159368411021388) (lf 55530505150531) (lf 55530505150531)) (node (lf 15503777959) (lf 1130525565817438282) (lf 15503777959) (lf 15503777959)) (node (lf 1116976279800709144) (lf 972878685722574886) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 1105927) (lf 12885426187) (lf 1105927) (lf 1105927)) (node (lf 26391299309604) (lf 8412580087702768582708) (lf 26391299309604) (lf 26391299309604)) (node (lf 5302214727) (lf 136355146301546) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 7969903241739952013320) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 7822122132363240767512) (lf 10403094675) (lf 10403094675)) (node (lf 29140413874196) (lf 9150539923744552026166) (lf 29140413874196) (lf 29140413874196)) (node (lf 48934106603545) (lf 1130534358286712852) (lf 48934106603545) (lf 48934106603545)) (node (lf 3285391) (lf 6493947549655459119124) (lf 3285391) (lf 3285391))) (node (node (lf 14563877015) (lf 6641602571436743295004) (lf 14563877015) (lf 14563877015)) (node (lf 137451504287898) (lf 8634103152771341254720) (lf 137451504287898) (lf 137451504287898)) (node (lf 15101321433) (lf 138002265882666) (lf 15101321433) (lf 15101321433)) (node (lf 3211591) (lf 828753601236353050) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 819749695953223724) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 9150566961834990714964) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1974501) (lf 8190984947447971807240) (lf 1974501) (lf 1974501)) (node (lf 981870490002604060) (lf 107764488110122) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 548871) (lf 1053936880133685292) (lf 7969876242132420296752) (lf 548871)) (node (lf 125906229436549) (lf 9150503889449974857772) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166948361) (lf 1053965465221333078) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726117) (lf 8191029983444245594120) (lf 15906726117) (lf 15906726117))) (node (node (lf 221195) (lf 1117009265149542484) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 8265096207105371308084) (lf 7449468967) (lf 7449468967)) (node (lf 15034073292) (lf 1130507969201946632) (lf 15034073292) (lf 15034073292)) (node (lf 2007269) (lf 828744804203675660) (lf 2007269) (lf 2007269))) (node (node (lf 99516071190675) (lf 837753099346460696) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091735) (lf 136351656640566) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930389) (lf 137999044395034) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178773) (lf 7010456384819777716246) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897410068490) (lf 9150422815860589019164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362584112) (lf 136347495612488) (lf 4362584112) (lf 4362584112)) (node (lf 15772442819) (lf 138001998348358) (lf 15772442819) (lf 15772442819)) (node (lf 3285391) (lf 101166075953188) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 1026919677798285323) (lf 1071964475802632260) (lf 1204363)) (node (lf 11208532105) (lf 8486484153190006341676) (lf 11208532105) (lf 11208532105)) (node (lf 129206375243971) (lf 126458467762266) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090855) (lf 792708304429465608) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112711552966797) (lf 1008926169741606923) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 123157382692916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 46734814781461) (lf 1130493675819008012) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121139288) (lf 828753600296828940) (lf 8121139288) (lf 8121139288))) (node (node (lf 7822230220957885309074) (lf 7822338305145354944536) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107974297) (lf 8634058113476532584506) (lf 101717107974297) (lf 101717107974297)) (node (lf 51683154083866) (lf 1130511269615927332) (lf 51683154083866) (lf 51683154083866)) (node (lf 3195173) (lf 999881586956910614) (lf 3195173) (lf 3195173))) (node (node (lf 10537361557) (lf 1008892084881113116) (lf 10537361557) (lf 10537361557)) (node (lf 13356277955) (lf 16643981384) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365607) (lf 1103490773510832196) (lf 61029808365607) (lf 61029808365607)) (node (lf 864774700399067160) (lf 7453376408669798318116) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 4630683653) (lf 981886979388424203) (lf 7969903271426765963326) (lf 4630683653)) (node (lf 1515657) (lf 9150666019036560490540) (lf 1515657) (lf 1515657)) (node (lf 13758980293) (lf 9150621013826612281444) (lf 13758980293) (lf 13758980293)) (node (lf 17248952559) (lf 7231979435594699227144) (lf 17248952559) (lf 17248952559))) (node (node (lf 1433735) (lf 1053968763756265479) (lf 1433735) (lf 1433735)) (node (lf 12282405043) (lf 100061330079798) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 1130485979774369812) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018049) (lf 7969876222341210996748) (lf 17249018049) (lf 17249018049))) (node (node (lf 1253401) (lf 8412697165899917639704) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 9150503900445091135552) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195727) (lf 1130512369261789222) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 7969876227838769135638) (lf 3309873) (lf 3309873))) (node (node (lf 15033663640) (lf 126454307012636) (lf 15033663640) (lf 15033663640)) (node (lf 55531042086981) (lf 9150621000632472748108) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 1103512765085892696) (lf 135805726941383) (lf 135805726941383)) (node (lf 810733703893778460) (lf 7969849215037097885734) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 581639) (lf 123154362794056) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 98961818452020) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1103463281693196296) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 6051198665889813790732) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 774702703623634968) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 1116992771199778870) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882121) (lf 137998775959574) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 828753600833699860) (lf 3211529) (lf 3211529))) (node (node (lf 10268876937) (lf 8486276978811053899804) (lf 10268876937) (lf 10268876937)) (node (lf 35738356244527) (lf 9150620994035402981440) (lf 35738356244527) (lf 35738356244527)) (node (lf 17248821471) (lf 138004682096682) (lf 17248821471) (lf 17248821471)) (node (lf 3342663) (lf 855768595756826650) (lf 3342663) (lf 3342663))) (node (node (lf 10773132750418740527108) (lf 8855256905078282829868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 47833655337027) (lf 123159530176596) (lf 47833655337027) (lf 47833655337027)) (node (lf 1925227) (lf 6493920521460625080328) (lf 1925227) (lf 1925227)) (node (lf 10470088732) (lf 882809985133166634) (lf 10470088732) (lf 10470088732))))) (node (node (node (node (lf 548883) (lf 11543863340) (lf 8191327243009885143088) (lf 548883)) (node (lf 10847144907794593103878) (lf 8412670155297269645356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50032947060803) (lf 1080989262411497558) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177933) (lf 7305604282303086018568) (lf 16175177933) (lf 16175177933))) (node (node (lf 1269899) (lf 119856096297046) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 116560312827956) (lf 16040468655) (lf 16040468655)) (node (lf 16107962572) (lf 1130512367248523272) (lf 16107962572) (lf 16107962572)) (node (lf 8121147479) (lf 6051225687487578062860) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136283283) (lf 105563317338136) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841239) (lf 1026922976333332538) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007636) (lf 1130511268944838682) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162391) (lf 6493992586751244533782) (lf 3162391) (lf 3162391))) (node (node (lf 120409073868947) (lf 9150449837458353291292) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389105) (lf 1117015860944044104) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778798148) (lf 138003206307928) (lf 6778798148) (lf 6778798148)) (node (lf 3187075) (lf 828759099465662500) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 1116991672963498036) (lf 1071965575314260038) (lf 1597587)) (node (lf 1450151) (lf 8412724198492798189612) (lf 1450151) (lf 1450151)) (node (lf 129207314768067) (lf 131956025983066) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913796782) (lf 7231916385199915925512) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 918828892453707914) (lf 1053962168632688730) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12953460911) (lf 125356405981236) (lf 12953460911) (lf 12953460911)) (node (lf 396363501956268052) (lf 1130500272888872972) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 16711884985) (lf 855760899175432204) (lf 16711884985) (lf 16711884985))) (node (node (lf 47830433718291) (lf 8265096191712208519192) (lf 47830433718291) (lf 47830433718291)) (node (lf 12416639129) (lf 9150611983537613340730) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 1103500666968145956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 8191147084731138834454) (lf 3227943) (lf 3227943))) (node (node (lf 86321998758028) (lf 1116978477548617756) (lf 86321998758028) (lf 86321998758028)) (node (lf 13624729795) (lf 116561923440716) (lf 13624729795) (lf 13624729795)) (node (lf 531485236082262086) (lf 1130514570432561222) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 954846693215076376) (lf 792724797103882278) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 13221568645) (lf 1116994971498381370) (lf 7969885260326791331908) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 7822239241346715402292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 9150666049822886068324) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105585) (lf 8191210127429340741640) (lf 2105585) (lf 2105585))) (node (node (lf 1140957193) (lf 1117021359777448042) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 1053942375476953142) (lf 12550856883) (lf 12550856883)) (node (lf 65427317907527) (lf 1103478675661520916) (lf 65427317907527) (lf 65427317907527)) (node (lf 1157561459784024256) (lf 7969903243938975268876) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 48929945329673) (lf 123155503644696) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576115739) (lf 116561118134336) (lf 34638576115739) (lf 34638576115739)) (node (lf 15034212558) (lf 1130534359494672422) (lf 15034212558) (lf 15034212558)) (node (lf 3277119) (lf 7969903249436533407766) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 131951865233436) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 136353133035596) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 5682227753418909384712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 837755301926486044) (lf 7969885243834116915238) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1630343) (lf 112155958018059) (lf 1630343) (lf 1630343)) (node (lf 129754184654988) (lf 1053941275965325364) (lf 129754184654988) (lf 129754184654988)) (node (lf 1827023) (lf 1130488177992351752) (lf 1827023) (lf 1827023)) (node (lf 2056439) (lf 828743704692031500) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 9150359763266782461976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 119858981978166) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769429) (lf 1130507970141470742) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 7010555462912068419604) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007061) (lf 7527082315773431414812) (lf 119309428007061) (lf 119309428007061)) (node (lf 11732417495893935505438) (lf 1117004865827602504) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 2105569) (lf 1103489672657010736) (lf 2105569) (lf 2105569)) (node (lf 3260747) (lf 855785094605422618) (lf 3260747) (lf 3260747))) (node (node (lf 15369281699) (lf 8633913990591875072044) (lf 15369281699) (lf 15369281699)) (node (lf 56630687899719) (lf 8634112170965712289876) (lf 56630687899719) (lf 56630687899719)) (node (lf 58830516477995) (lf 7305577260705321746440) (lf 58830516477995) (lf 58830516477995)) (node (lf 819749699509993516) (lf 972886377069330474) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 1138821) (lf 918833285130780683) (lf 909831590682116158) (lf 1138821)) (node (lf 12282290339) (lf 981879282807259180) (lf 12282290339) (lf 12282290339)) (node (lf 99739700883462732043010058) (lf 1117021358502264918) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 7305649318299359805448) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 125351037157387) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176731410598) (lf 1116991671688151092) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6107619411) (lf 1130522262853320712) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 828747003226963980) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108257235077) (lf 981868287690866712) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 8412670162993851039802) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007576) (lf 1130534358689366042) (lf 136354476007576) (lf 136354476007576)) (node (lf 3293463) (lf 828753600967917590) (lf 3293463) (lf 3293463))) (node (node (lf 8043618171440365453450) (lf 7822338307344378200092) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526449) (lf 1080989262411497544) (lf 12953526449) (lf 12953526449)) (node (lf 15369789637) (lf 138004682702958) (lf 15369789637) (lf 15369789637)) (node (lf 702645106632753163) (lf 882806693040783396) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 872488965) (lf 954863185889493046) (lf 1071975470918910040) (lf 872488965)) (node (lf 12416589989) (lf 8486529189186280128556) (lf 12416589989) (lf 12416589989)) (node (lf 8634058123378647646346) (lf 125359358771296) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1076488969238724782) (lf 8781442887394336833544) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385041) (lf 14630871130) (lf 385041) (lf 385041)) (node (lf 132504104607917) (lf 131953475846196) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530389) (lf 1103489670241091596) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056379) (lf 7010555458514021908492) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546408279848181766) (lf 116558433779736) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115288703129) (lf 128655343566906) (lf 106115288703129) (lf 106115288703129)) (node (lf 1126020317460381850) (lf 1103478676869480486) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162411) (lf 909828289865531414) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 8634085118581622439964) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 119860458373196) (lf 15235375299) (lf 15235375299)) (node (lf 16577847527) (lf 1130525565549002822) (lf 16577847527) (lf 16577847527)) (node (lf 1008889888475185176) (lf 855785095410728998) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 11074183301) (lf 954868683179196480) (lf 8191327255104513048646) (lf 11074183301)) (node (lf 26941055131685) (lf 100067638165556) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480269) (lf 128658296356966) (lf 15906480269) (lf 15906480269)) (node (lf 974947) (lf 8191237149027105013768) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 16643981319) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 954863182332723254) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1103490770289606676) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 828744804740546580) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462613) (lf 126454038577176) (lf 101715094462613) (lf 101715094462613)) (node (lf 34088820293658) (lf 119859653066816) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510329944) (lf 138001460477994) (lf 6510329944) (lf 6510329944)) (node (lf 3195205) (lf 6493992588950267789338) (lf 3195205) (lf 3195205))) (node (node (lf 12013838499) (lf 8633886968994110799916) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1053958868151484500) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712081639) (lf 7231754255613330292744) (lf 16712081639) (lf 16712081639)) (node (lf 954848888546885643) (lf 101166881308714) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 79791760533807327459983364) (lf 13690830859) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 918833285802065972) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 1130494775062216712) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 7453151215494289850380) (lf 2056419) (lf 2056419))) (node (node (lf 46732801122323) (lf 810731501582188568) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307680279) (lf 8634103147273783115830) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426865689) (lf 1130512368188047382) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260685) (lf 891813891221798932) (lf 3260685) (lf 3260685))) (node (node (lf 7969822186296669536392) (lf 9150395794262824747036) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115691372719) (lf 1053958868151468104) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806339) (lf 1103500667773452336) (lf 6778806339) (lf 6778806339)) (node (lf 3342681) (lf 999900282681540634) (lf 3342681) (lf 3342681))) (node (node (lf 11611185285) (lf 105564659515436) (lf 11611185285) (lf 11611185285)) (node (lf 113263053914246) (lf 128657088397396) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407546245347) (lf 6051207670890045292552) (lf 131407546245347) (lf 131407546245347)) (node (lf 954857688331354156) (lf 972878686393663536) (lf 954857688331354156) (lf 954857688331354156)))))) (node (node (node (node (node (lf 286725) (lf 1026915282100977708) (lf 7969849220534656024624) (lf 286725)) (node (lf 99517413499013) (lf 1116987273641525292) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 1080983764853276758) (lf 48933166964805) (lf 48933166964805)) (node (lf 1126029664987136202) (lf 7305586267904576503816) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 83572078723204) (lf 981901273039798283) (lf 83572078723204) (lf 83572078723204)) (node (lf 4228243499) (lf 112162266251316) (lf 4228243499) (lf 4228243499)) (node (lf 16174932173) (lf 134702523547656) (lf 16174932173) (lf 16174932173)) (node (lf 1728691) (lf 6051207673089068548108) (lf 1728691) (lf 1728691))) (node (node (lf 83418980732527781374738436) (lf 9150404799263056248856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424633159703) (lf 9150639002936354357302) (lf 65424633159703) (lf 65424633159703)) (node (lf 103971162662587912732344344) (lf 1130534358420930582) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260687) (lf 7969885233938512265236) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 9150404801462079504412) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935550638) (lf 125351037157448) (lf 105565935550638) (lf 105565935550638)) (node (lf 15772475619) (lf 138001461477438) (lf 15772475619) (lf 15772475619)) (node (lf 3162479) (lf 747687700915863588) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1204359) (lf 981883684142137396) (lf 909834889216999492) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1116987273641639980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 8634103167064992415834) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 828753600028393480) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293049477) (lf 1106006) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672337) (lf 8412724202890844700724) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 1103463281961631756) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 7010501415318493364236) (lf 2039929) (lf 2039929))) (node (node (lf 117110136283269) (lf 1080947480969412632) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 1026922976333447226) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 138001058660388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 101165136429078) (lf 3277083) (lf 3277083))) (node (node (lf 1946370060) (lf 8634031075386093895708) (lf 1946370060) (lf 1946370060)) (node (lf 4765294659) (lf 1117021358502264904) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 1130522266477199422) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 810731505138958360) (lf 7231979450987862016036) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 2483134469) (lf 1053942377691824182) (lf 7969885257028256448574) (lf 2483134469)) (node (lf 12416589961) (lf 126455380754476) (lf 12416589961) (lf 12416589961)) (node (lf 5167988748) (lf 136354475212896) (lf 5167988748) (lf 5167988748)) (node (lf 16175194349) (lf 972878683709308936) (lf 16175194349) (lf 16175194349))) (node (node (lf 81605370723245044590002182) (lf 1117018060974129252) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 102266795671606) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 1103500665357533196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140754267570412) (lf 1071957875780075532) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 819738705199775878) (lf 1116976278525362200) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953526425) (lf 1008911876090298432) (lf 12953526425) (lf 12953526425)) (node (lf 105784551419033653416149022) (lf 1103489671985922086) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 7969849206241004863510) (lf 3178801) (lf 3178801))) (node (node (lf 15101075613) (lf 9150611967044938924060) (lf 15101075613) (lf 15101075613)) (node (lf 46734412161093) (lf 9150611993433217990732) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 1130534361910591562) (lf 131407143526599) (lf 131407143526599)) (node (lf 10201686040) (lf 999900283486847014) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 73735) (lf 112159246352456) (lf 73735) (lf 73735)) (node (lf 26391299309580) (lf 9150449850652492824628) (lf 26391299309580) (lf 26391299309580)) (node (lf 6375989323) (lf 136355548954736) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 8191327221019652587528) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 702645110525100056) (lf 12013707411) (lf 12013707411)) (node (lf 3557064724) (lf 116560447045686) (lf 3557064724) (lf 3557064724)) (node (lf 53332287348809) (lf 1130488178931875862) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 738671705568083988) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462601) (lf 7527046286976412385308) (lf 101715094462601) (lf 101715094462601)) (node (lf 1126004372998078618) (lf 9150611986836148224064) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321433) (lf 134704670638122) (lf 15101321433) (lf 15101321433)) (node (lf 3227975) (lf 7969741122048971030554) (lf 3227975) (lf 3227975))) (node (node (lf 55528894275619) (lf 8043600165833586163756) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026937276495052932) (lf 119860995244116) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2040037) (lf 5534689829625983565832) (lf 2040037) (lf 2040037)) (node (lf 1026906486276390940) (lf 118759604551722) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 286731) (lf 1116987274648551468) (lf 7969885249331675054128) (lf 286731)) (node (lf 8412526040113556504708) (lf 112161729380396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48383411142724) (lf 1117015860944044118) (lf 48383411142724) (lf 48383411142724)) (node (lf 15906726093) (lf 6125012661583527231496) (lf 15906726093) (lf 15906726093))) (node (node (lf 352267) (lf 14228217940) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 8486457135990288580660) (lf 7449600047) (lf 7449600047)) (node (lf 16107815116) (lf 1103489669972656136) (lf 16107815116) (lf 16107815116)) (node (lf 2007253) (lf 7305586270103599759372) (lf 2007253) (lf 2007253))) (node (node (lf 117108257235091) (lf 9150422813661565763608) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505339063) (lf 864793387868880954) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622493337) (lf 1130500273828397082) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195157) (lf 7305604289999667413014) (lf 3195157) (lf 3195157))) (node (node (lf 102814874558611) (lf 7527136358968959959068) (lf 102814874558611) (lf 102814874558611)) (node (lf 532542) (lf 704584) (lf 532542) (lf 532542)) (node (lf 15772442787) (lf 134703731900490) (lf 15772442787) (lf 15772442787)) (node (lf 3309935) (lf 855774093314965540) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335435) (lf 1053941275965161483) (lf 909835988728627270) (lf 1335435)) (node (lf 1368229) (lf 8634058105779951190060) (lf 1368229) (lf 1368229)) (node (lf 129207314784459) (lf 8855491117547673960538) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411994831) (lf 891787497708011528) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 774704907278172292) (lf 1008926172627337306) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11216124835161333678096) (lf 8486529193584326639668) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972254741) (lf 1130494775330652172) (lf 48933972254741) (lf 48933972254741)) (node (lf 991320) (lf 7305658327697637818380) (lf 991320) (lf 991320))) (node (node (lf 7822230218758660702340) (lf 112160387203096) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 136901614297269) (lf 119859250413626) (lf 136901614297269) (lf 136901614297269)) (node (lf 50033282596890) (lf 1103490771363348516) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227941) (lf 828759098526138390) (lf 3227941) (lf 3227941))) (node (node (lf 10537361549) (lf 1026906483659030556) (lf 10537361549) (lf 10537361549)) (node (lf 13624713411) (lf 8634031101774372962380) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780423) (lf 1103500669115629636) (lf 65428391780423) (lf 65428391780423)) (node (lf 83571943997464) (lf 7969885242734605287460) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 9463472261) (lf 981886982677020730) (lf 8191327250706466537534) (lf 9463472261)) (node (lf 828759099600830600) (lf 131952938975276) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906480331) (lf 126459138850916) (lf 15906480331) (lf 15906480331)) (node (lf 16175194289) (lf 7305766411889671651336) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695879) (lf 1053968763756265483) (lf 1695879) (lf 1695879)) (node (lf 12550840499) (lf 981884780365283382) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 1130494775867523092) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248952545) (lf 7453376395475658784780) (lf 17248952545) (lf 17248952545))) (node (node (lf 13745439023113) (lf 8486484142194890063896) (lf 13745439023113) (lf 13745439023113)) (node (lf 9150449853405433594008) (lf 112163071557696) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123160269373646) (lf 1130514568285077542) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162431) (lf 7453376400973216923670) (lf 3162431) (lf 3162431))) (node (node (lf 123158188490904) (lf 9150638988642703196188) (lf 123158188490904) (lf 123158188490904)) (node (lf 97926090784102505085681668) (lf 126457528238156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941351) (lf 1130534363252768862) (lf 135805726941351) (lf 135805726941351)) (node (lf 810733698323546123) (lf 7305793449980110340134) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1122439) (lf 128651921014856) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 1008905279020531764) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 1130484879457419272) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 6124985642184786214924) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 7822194189957278826520) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 12214517814) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106505241) (lf 1130500273559961622) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 7231871355800711905300) (lf 3227913) (lf 3227913))) (node (node (lf 12416393365) (lf 8633850931400998748188) (lf 12416393365) (lf 12416393365)) (node (lf 35738356244511) (lf 126456722931776) (lf 35738356244511) (lf 35738356244511)) (node (lf 17248821465) (lf 134702523875376) (lf 17248821465) (lf 17248821465)) (node (lf 3162443) (lf 7010555466210603302938) (lf 3162443) (lf 3162443))) (node (node (lf 10773348923200854310916) (lf 9150404810258172526636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56629748359235) (lf 8855464092651374805076) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076801099) (lf 828743704423596040) (lf 61030076801099) (lf 61030076801099)) (node (lf 10469212171) (lf 909831583300042794) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 548899) (lf 819754097556504628) (lf 8781623053369664536624) (lf 548899)) (node (lf 10847144912193109417990) (lf 8634031084182186917932) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979623499) (lf 1117018059967332438) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 7969687068957837836296) (lf 16175177901) (lf 16175177901))) (node (node (lf 1663115) (lf 123154362794070) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 1026919677798563892) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 1103492968507588616) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 6125012663782550487052) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339658901) (lf 918817891968155672) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642742935) (lf 12482838586) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866671256) (lf 1130512368456482842) (lf 123159866671256) (lf 123159866671256)) (node (lf 3211543) (lf 7305649325995941199894) (lf 3211543) (lf 3211543))) (node (node (lf 837755303000948874) (lf 1080949679992668188) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953575609) (lf 15033172040) (lf 12953575609) (lf 12953575609)) (node (lf 6778798116) (lf 134705074077790) (lf 6778798116) (lf 6778798116)) (node (lf 3219847) (lf 7010555471708161441828) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 12080701492) (lf 972888582535184458) (lf 1597603)) (node (lf 12416508041) (lf 8634085127377715462188) (lf 12416508041) (lf 12416508041)) (node (lf 8043708269824413548682) (lf 136354072559706) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855513644349823500462) (lf 7305703361494888349704) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7527046286980775231620) (lf 1053962168901124186) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686383) (lf 126455917625396) (lf 16174686383) (lf 16174686383)) (node (lf 46734747664404) (lf 134702523580428) (lf 46734747664404) (lf 46734747664404)) (node (lf 9445854497302812229816) (lf 909804095509184524) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47832447000599) (lf 8486457120597125791768) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622839) (lf 125356808634426) (lf 16711622839) (lf 16711622839)) (node (lf 1126021967331868874) (lf 1130525563267301412) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260711) (lf 855785094336987158) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 10469687324) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1080976068271849548) (lf 14161600707) (lf 14161600707)) (node (lf 531485236082262054) (lf 1103500669249847366) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 83571944112152) (lf 101166210170918) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 10000375941) (lf 12483354682) (lf 8191246189211708604484) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 8264961099116549947444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 131956697071716) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248952497) (lf 8781505937789120135176) (lf 17248952497) (lf 17248952497))) (node (node (lf 3288473613) (lf 15704342539) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 12214403126) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1130500273425743892) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 8191327223218675843084) (lf 3162371) (lf 3162371))) (node (node (lf 48380189523988) (lf 8486529178191163850776) (lf 48380189523988) (lf 48380189523988)) (node (lf 34638576050203) (lf 1008911876090413120) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967062734) (lf 138000520839210) (lf 14967062734) (lf 14967062734)) (node (lf 3309887) (lf 8191327228716233981974) (lf 3309887) (lf 3309887))) (node (node (lf 2885984291) (lf 136349911810076) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 981901273039814740) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175128805) (lf 6051162634893771505672) (lf 16175128805) (lf 16175128805)) (node (lf 85770967253020) (lf 8191246172719034187814) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 1122313) (lf 1008918476045942860) (lf 1122313) (lf 1122313)) (node (lf 129753983254668) (lf 1116991671688036404) (lf 129753983254668) (lf 129753983254668)) (node (lf 1958095) (lf 1103472077786349576) (lf 1958095) (lf 1958095)) (node (lf 2023651) (lf 7010429357724455305228) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 9150593966940080570422) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287332377) (lf 1103489670912180246) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 7231916391796985692180) (lf 3178765) (lf 3178765))) (node (node (lf 12416393353) (lf 8043591149838238384156) (lf 12416393353) (lf 12416393353)) (node (lf 11732417495893667069982) (lf 13690830920) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1859683) (lf 1103490772168654896) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 882806692369694746) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565667) (lf 9150422824656682041388) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 9150621005030519259220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 60480320979018) (lf 7969660047360073564168) (lf 60480320979018) (lf 60480320979018)) (node (lf 837764092583575559) (lf 1071965570347876394) (lf 837764092583575559) (lf 837764092583575559))))) (node (node (node (node (lf 1204357) (lf 954862086109429812) (lf 972881985465417790) (lf 1204357)) (node (lf 15503515811) (lf 1008900880974135340) (lf 15503515811) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 15704342614) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855504637150434525356) (lf 7453223270889304653832) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 80999653353768227677749252) (lf 126452897726550) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 12080300084) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 1103503963624030216) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 7010456379322219577356) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136316053) (lf 1008889885857742872) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 8634031091878768312378) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454554264) (lf 1130494776941264932) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3326231) (lf 7305658333195195957270) (lf 3326231) (lf 3326231))) (node (node (lf 981886983751221386) (lf 8633995046589074866204) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17248559289) (lf 1117018059967332424) (lf 17248559289) (lf 17248559289)) (node (lf 15369789605) (lf 1130511271360757822) (lf 15369789605) (lf 15369789605)) (node (lf 702645114081869848) (lf 891813892295540772) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1409359877) (lf 100064886964278) (lf 1071978769453793374) (lf 1409359877)) (node (lf 1450149) (lf 8634103141776224976940) (lf 1450149) (lf 1450149)) (node (lf 8634058124478159274122) (lf 126458870415456) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 855785093397463048) (lf 1974385) (lf 1974385))) (node (node (lf 647185) (lf 1035951068658057312) (lf 647185) (lf 647185)) (node (lf 16174817457) (lf 136351522422836) (lf 16174817457) (lf 16174817457)) (node (lf 117112149942421) (lf 1130511268005314572) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105595) (lf 7305703363693911605260) (lf 2105595) (lf 2105595))) (node (node (lf 84023517546408279781031942) (lf 981868287690981400) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184565) (lf 9150666026733141884986) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826911) (lf 1130500274633703462) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 972878684648833046) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 9150593952646429409308) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 8634085144969901506636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911047) (lf 1130534361642156102) (lf 16040911047) (lf 16040911047)) (node (lf 1008889888743620632) (lf 882806693175001126) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 13221666949) (lf 105562176667712) (lf 8191327257303536304202) (lf 13221666949)) (node (lf 26941055131661) (lf 7822257255745224917044) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 136354877866086) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 7453376393276635529224) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 16643981323) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 8265096208204882935862) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1130512368053829652) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 7010438369321756573716) (lf 3227907) (lf 3227907))) (node (node (lf 119307280507029) (lf 9150638986443679940632) (lf 119307280507029) (lf 119307280507029)) (node (lf 32438948806682) (lf 8634085138372831739968) (lf 32438948806682) (lf 32438948806682)) (node (lf 794718) (lf 134703328297002) (lf 794718) (lf 794718)) (node (lf 3293509) (lf 7305649328194964455450) (lf 3293509) (lf 3293509))) (node (node (lf 15235063971) (lf 9150395803058917769260) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1080980466318360660) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974503) (lf 7305541231908302716936) (lf 1974503) (lf 1974503)) (node (lf 954848892238331932) (lf 855780690384781354) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 9740205138888510980100) (lf 13691347020) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 8265060178308352278580) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 134699301552136) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 7969660049559096819724) (lf 2056403) (lf 2056403))) (node (node (lf 29139004497941) (lf 8043591147639215128600) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 8855464076158700388406) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 1130514567211335702) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 972878684514615316) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 98966515908636) (lf 1269787) (lf 1269787)) (node (lf 105015911309487) (lf 1080980466318344264) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181492323) (lf 1130522265537675312) (lf 7181492323) (lf 7181492323)) (node (lf 3211615) (lf 7969849208440028119066) (lf 3211615) (lf 3211615))) (node (node (lf 15369347237) (lf 94563771940908) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177349128326) (lf 9150666041026793046100) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245323) (lf 6493929528659879837704) (lf 131407546245323) (lf 131407546245323)) (node (lf 94567060389932) (lf 999900284157935664) (lf 94567060389932) (lf 94567060389932)))))) (node (node (node (node (node (lf 548869) (lf 1026915282369413164) (lf 8191210149419573297200) (lf 548869)) (node (lf 125906229502117) (lf 11543314476) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 1117012562409111638) (lf 40136939708425) (lf 40136939708425)) (node (lf 1126030764498763978) (lf 7453160220494521352200) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 1138699) (lf 1008922874092453972) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 954862082821095476) (lf 7449468971) (lf 7449468971)) (node (lf 16175079631) (lf 138001058430984) (lf 16175079631) (lf 16175079631)) (node (lf 9224480056518695862450) (lf 675616912738271244) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840614172431630340) (lf 100065759117336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091763) (lf 128655075131446) (lf 105015777091763) (lf 105015777091763)) (node (lf 103972048137830297584173080) (lf 1130493676758532122) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3293455) (lf 693636808805924886) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 100066027552796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844192430) (lf 128649974693960) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007363) (lf 134703329247300) (lf 15504007363) (lf 15504007363)) (node (lf 3211631) (lf 828753601907441700) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1335431) (lf 1008905281906409524) (lf 972885284000301124) (lf 1335431)) (node (lf 11879637157) (lf 11543429164) (lf 11879637157) (lf 11879637157)) (node (lf 129206509478091) (lf 125358956118106) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503521126143398363182) (lf 7453232278088559411208) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112710479093893) (lf 704523) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446929) (lf 8634085131775761973300) (lf 62126769446929) (lf 62126769446929)) (node (lf 981901281160872082) (lf 1130484879725854732) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121139288) (lf 7969732107153134878732) (lf 8121139288) (lf 8121139288))) (node (node (lf 6641530511650192507012) (lf 1116976278525247512) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719541) (lf 1116994970223034426) (lf 106115288719541) (lf 106115288719541)) (node (lf 50033349713947) (lf 1130507971080994852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293467) (lf 909809593067323414) (lf 3293467) (lf 3293467))) (node (node (lf 15944663597068) (lf 9150539909450900865052) (lf 15944663597068) (lf 15944663597068)) (node (lf 5033730115) (lf 15704342600) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455)) (node (lf 819738704393715736) (lf 7969849213937586257956) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 4630618117) (lf 1116992772475125814) (lf 8191246185913173721150) (lf 4630618117)) (node (lf 1515697) (lf 9150638997438796218412) (lf 1515697) (lf 1515697)) (node (lf 42336164282380) (lf 8634112179761805312100) (lf 42336164282380) (lf 42336164282380)) (node (lf 17248952559) (lf 999900281473581064) (lf 17248952559) (lf 17248952559))) (node (node (lf 1433739) (lf 1117018061242564708) (lf 1433739) (lf 1433739)) (node (lf 3557187603) (lf 864791188845625398) (lf 3557187603) (lf 3557187603)) (node (lf 1098995421161226388) (lf 1130525561656688652) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018097) (lf 7231979437793722482700) (lf 17249018097) (lf 17249018097))) (node (node (lf 100065759912070) (lf 10201251864) (lf 100065759912070) (lf 100065759912070)) (node (lf 16711688377) (lf 12885491776) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393756454942) (lf 1130511269750145062) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211569) (lf 8191210135125922136086) (lf 3211569) (lf 3211569))) (node (node (lf 15101075609) (lf 125354795368476) (lf 15101075609) (lf 15101075609)) (node (lf 55530505183301) (lf 125358016593996) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 1103503968992739416) (lf 131407143526567) (lf 131407143526567)) (node (lf 774704900767711243) (lf 1071957877524906022) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 188423) (lf 9060401224) (lf 188423) (lf 188423)) (node (lf 24741830492172) (lf 105565196386356) (lf 24741830492172) (lf 24741830492172)) (node (lf 7449731147) (lf 1103458883646619656) (lf 7449731147) (lf 7449731147)) (node (lf 64877763379250) (lf 5534689831825006821388) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14161191059) (lf 9150287705672744402968) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 1008906378532274230) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 1130493676490096662) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 6493992585651732906004) (lf 3318163) (lf 3318163))) (node (node (lf 119307280507017) (lf 7822194192156302082076) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 125357211287616) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 138003205521450) (lf 17248821471) (lf 17248821471)) (node (lf 3260743) (lf 792718200034115610) (lf 3260743) (lf 3260743))) (node (node (lf 55528894341157) (lf 8264961094718503436332) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839556) (lf 8634085149367948017748) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2040049) (lf 6051198663690790535176) (lf 2040049) (lf 2040049)) (node (lf 1053928084040663068) (lf 122058139484202) (lf 1053928084040663068) (lf 1053928084040663068))))) (node (node (node (node (lf 548875) (lf 1116987274916986924) (lf 8191246178216592326704) (lf 548875)) (node (lf 1368103) (lf 954857684774584364) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 15033172054) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 6493947543058389352456) (lf 15906726061) (lf 15906726061))) (node (node (lf 614411) (lf 119855827861590) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 8634031088580233429044) (lf 11879702695) (lf 11879702695)) (node (lf 131956429406412) (lf 1130511267736879112) (lf 131956429406412) (lf 131956429406412)) (node (lf 2007221) (lf 7969669056758351577100) (lf 2007221) (lf 2007221))) (node (node (lf 99516339626131) (lf 102264782405656) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 8633941019886220738618) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762026649) (lf 138001058578458) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227925) (lf 8191048005539336503318) (lf 3227925) (lf 3227925))) (node (node (lf 120407060603027) (lf 8265006121918684200988) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362584112) (lf 14630469704) (lf 4362584112) (lf 4362584112)) (node (lf 8634112179769926238370) (lf 138002266783818) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342703) (lf 891802890870800420) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597579) (lf 1053941278180196404) (lf 972886383511928902) (lf 1597579)) (node (lf 12416589991) (lf 9150566939844758159404) (lf 12416589991) (lf 12416589991)) (node (lf 129206509461699) (lf 9150639022727563657306) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411994799) (lf 828759097586614280) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 918820095354028164) (lf 1035947770391609434) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11879702701) (lf 8634103146174271488052) (lf 11879702701) (lf 11879702701)) (node (lf 48384216547396) (lf 137998104870924) (lf 48384216547396) (lf 48384216547396)) (node (lf 16712130745) (lf 792710503452721164) (lf 16712130745) (lf 16712130745))) (node (node (lf 7822230220957683957892) (lf 954846689658306584) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 9150593969139103825978) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 1130512369127571492) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 7305703369191469744150) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 1035913683047989276) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 8855392030659290234956) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780391) (lf 1103503967650562116) (lf 65428391780391) (lf 65428391780391)) (node (lf 954846692946640920) (lf 8191246171619522560036) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 10000343173) (lf 1008908580441292858) (lf 8781623061066245931070) (lf 10000343173)) (node (lf 58826892337187) (lf 136350985551916) (lf 58826892337187) (lf 58826892337187)) (node (lf 13758980237) (lf 9150639028225121796196) (lf 13758980237) (lf 13758980237)) (node (lf 1974509) (lf 7453340364479616499720) (lf 1974509) (lf 1974509))) (node (node (lf 1695919) (lf 15435874315) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 1008906378532159542) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 134700106858516) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952513) (lf 7969885229540465754124) (lf 17248952513) (lf 17248952513))) (node (node (lf 48929945346069) (lf 119856968712216) (lf 48929945346069) (lf 48929945346069)) (node (lf 1531963) (lf 8265096213702441074752) (lf 1531963) (lf 1531963)) (node (lf 15034212570) (lf 1103500667102363686) (lf 15034212570) (lf 15034212570)) (node (lf 3211583) (lf 7969885235038023893014) (lf 3211583) (lf 3211583))) (node (node (lf 15033958556) (lf 128653330300956) (lf 15033958556) (lf 15033958556)) (node (lf 97926681115943859833552900) (lf 9150639015030982262860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407143297191) (lf 5460866824533992112136) (lf 131407143297191) (lf 131407143297191)) (node (lf 810733704162213916) (lf 7969876236634862157862) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1237127) (lf 1105992) (lf 1237127) (lf 1237127)) (node (lf 96768634421388) (lf 1026919677798449204) (lf 96768634421388) (lf 96768634421388)) (node (lf 1695947) (lf 1103464381204840456) (lf 1695947) (lf 1695947)) (node (lf 2007251) (lf 666609713483513868) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 774702704563159064) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 8634058111277509328950) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882073) (lf 134702523662358) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 792714901499232276) (lf 3260681) (lf 3260681))) (node (node (lf 14563877013) (lf 9150359765465805717532) (lf 14563877013) (lf 14563877013)) (node (lf 35738356211743) (lf 128655746220096) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843417) (lf 138001058758704) (lf 1843417) (lf 1843417)) (node (lf 3195211) (lf 7305703371390492999706) (lf 3195211) (lf 3195211))) (node (node (lf 11611185315) (lf 100067101294636) (lf 11611185315) (lf 11611185315)) (node (lf 47834058006599) (lf 9150611997831264501844) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076801067) (lf 7010429355525432049672) (lf 61030076801067) (lf 61030076801067)) (node (lf 10470121500) (lf 972881979022753834) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837768496066019380) (lf 882809992917844030) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 9150539918246993887276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 15301640278) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 738665108498317320) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 123151745466379) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1035926877187522612) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 1130514566271811592) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 693631311247785996) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525703317) (lf 954846689523990552) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802505322663) (lf 8633995063081749282874) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454554264) (lf 1130514567479771162) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227927) (lf 7969732112650693017622) (lf 3227927) (lf 3227927))) (node (node (lf 981870491076804746) (lf 1116978477548503068) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953575601) (lf 1035953265466703944) (lf 12953575601) (lf 12953575601)) (node (lf 55531914428452) (lf 138003608961118) (lf 55531914428452) (lf 55531914428452)) (node (lf 9060401163) (lf 7305703376888051138596) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 7158066364012550996100) (lf 837769595577647158) (lf 999910180299456586) (lf 7158066364012550996100)) (node (lf 1515687) (lf 9150593961442522431532) (lf 1515687) (lf 1515687)) (node (lf 8634004080183119200394) (lf 8634103170363527299168) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080995317913600174) (lf 7453277314084833198088) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 139275) (lf 1117012563684425818) (lf 139275) (lf 139275)) (node (lf 12953460909) (lf 9150639001836842729524) (lf 12953460909) (lf 12953460909)) (node (lf 48384216432660) (lf 138001058463756) (lf 48384216432660) (lf 48384216432660)) (node (lf 2056427) (lf 972854491231895564) (lf 2056427) (lf 2056427))) (node (node (lf 84022336846697872777953286) (lf 8634031073187070640152) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614297241) (lf 8634112156672061128762) (lf 136901614297241) (lf 136901614297241)) (node (lf 1126021967331868826) (lf 1130534359360454692) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309863) (lf 882806692101259286) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 119857237147676) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 13690912844) (lf 15235342531) (lf 15235342531)) (node (lf 16040911075) (lf 1130522267014070342) (lf 16040911075) (lf 16040911075)) (node (lf 981868287690473483) (lf 909818389160345638) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 11074117765) (lf 12482723851) (lf 8191327254005001420868) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 8412535051706494795828) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906480325) (lf 136354743648356) (lf 15906480325) (lf 15906480325)) (node (lf 1974449) (lf 7305793433487435923464) (lf 1974449) (lf 1974449))) (node (node (lf 3288473609) (lf 15704612970) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 918834385313693750) (lf 12282388627) (lf 12282388627)) (node (lf 4353854988144777773126) (lf 138001058529300) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3187075) (lf 5682272796012252938260) (lf 3187075) (lf 3187075))) (node (node (lf 10268893333) (lf 8855464059666025971736) (lf 10268893333) (lf 10268893333)) (node (lf 32439015923739) (lf 12885606464) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 16443179050) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 8781623039076013375510) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 7527082324569524437036) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 1008922871206690900) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711999717) (lf 630578717441228808) (lf 16711999717) (lf 16711999717)) (node (lf 918820090991050763) (lf 7969903258232626429990) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 40133852209157) (lf 1053954470104891403) (lf 40133852209157) (lf 40133852209157)) (node (lf 1062946280693858444) (lf 12080185396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893198023) (lf 1130493675550572552) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 7231790286609372577804) (lf 2023635) (lf 2023635))) (node (node (lf 29138736029715) (lf 6862999526919656341528) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 1130511268676403222) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 855785094202769428) (lf 3195149) (lf 3195149))) (node (node (lf 14563877001) (lf 8486313007608072929308) (lf 14563877001) (lf 14563877001)) (node (lf 11732412989545260630046) (lf 116554004594760) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040483) (lf 1130512369932877872) (lf 6913040483) (lf 6913040483)) (node (lf 3178841) (lf 891813891624452122) (lf 3178841) (lf 3178841))) (node (node (lf 125906229436579) (lf 102266124582956) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 126458065109076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 60480320978986) (lf 8781316786604770230280) (lf 60480320978986) (lf 60480320978986)) (node (lf 918828887084204043) (lf 882806693846089776) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 1335429) (lf 954862082686615563) (lf 999903583229689918) (lf 1335429)) (node (lf 12282355879) (lf 1026915279752052780) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385855918090) (lf 16107044950) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 7969732104954111623176) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 131950455947350) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446959) (lf 8265123228703135580212) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916739) (lf 1130525561388253192) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 7305604284502109274124) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626117) (lf 1026904284635660312) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 9150539925943575281722) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 137999715483684) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 7969741119849947774998) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 9150503880653881835548) (lf 1286173) (lf 1286173)) (node (lf 17248559281) (lf 15301640264) (lf 17248559281) (lf 17248559281)) (node (lf 15906676933) (lf 1130512370872401982) (lf 15906676933) (lf 15906676933)) (node (lf 774702707851493400) (lf 972878685588357156) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 2483101701) (lf 981884783653765174) (lf 7305793463174249873470) (lf 2483101701)) (node (lf 12416491657) (lf 9150611975841031946284) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 9150639026026098540640) (lf 1679437) (lf 1679437)) (node (lf 925806) (lf 882806691161735176) (lf 925806) (lf 925806))) (node (node (lf 253963) (lf 1053965467436007520) (lf 253963) (lf 253963)) (node (lf 1080969475564880044) (lf 8043618185729653817398) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 119311307415701) (lf 1103490769752735756) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056429) (lf 7969786150348663422988) (lf 2056429) (lf 2056429))) (node (node (lf 100615582834835) (lf 1008889885857857560) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 131953878499386) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 134702523793446) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 999900282413105174) (lf 3244331) (lf 3244331))) (node (node (lf 6375858207) (lf 123155772080156) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 9150593979034708475980) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1103500669518282826) (lf 16040911015) (lf 16040911015)) (node (lf 1080947482513244184) (lf 891813892429758502) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 13221798021) (lf 1026926277217255488) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 7527136372163099492404) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 9150666053121420951658) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 7969885227341442498568) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 16644137080) (lf 1812127763) (lf 1812127763)) (node (lf 3557179428) (lf 8486457137089800208438) (lf 3557179428) (lf 3557179428)) (node (lf 48934106603593) (lf 1130514567077117972) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 7231799298206673846292) (lf 3252619) (lf 3252619))) (node (node (lf 10268893321) (lf 128653061865496) (lf 10268893321) (lf 10268893321)) (node (lf 137451705688242) (lf 9150593972437638709312) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510329944) (lf 138001863180330) (lf 6510329944) (lf 6510329944)) (node (lf 3342661) (lf 7969732114849716273178) (lf 3342661) (lf 3342661))) (node (node (lf 12013854883) (lf 98967589650476) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276964839618) (lf 1117009263874195540) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2040039) (lf 7453115184498247565320) (lf 2040039) (lf 2040039)) (node (lf 85770967367708) (lf 891809487940616234) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 9740205143286557491204) (lf 116557292945492) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4228259887) (lf 8412634130898297126964) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 137997836435464) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 8191020978444014092300) (lf 2056371) (lf 2056371))) (node (node (lf 46731190542357) (lf 8264952076524132401176) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 9150611981338590085174) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287234073) (lf 1103500666028621846) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 1071957876316946452) (lf 3162383) (lf 3162383))) (node (node (lf 32437673631771) (lf 7822239228152575868956) (lf 32437673631771) (lf 32437673631771)) (node (lf 864796144299327662) (lf 1117009263874179144) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15772459235) (lf 1130525564072607792) (lf 15772459235) (lf 15772459235)) (node (lf 3277151) (lf 8191210137324945391642) (lf 3277151) (lf 3277151))) (node (node (lf 12148056197) (lf 1008900880974020652) (lf 12148056197) (lf 12148056197)) (node (lf 126457193447558) (lf 131955623329876) (lf 126457193447558) (lf 126457193447558)) (node (lf 9224444023324234498250) (lf 828744803935240200) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 94567328825388) (lf 1071957878195994672) (lf 94567328825388) (lf 94567328825388)))))))
set_option maxRecDepth 524288 in
private def p32735 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c641815f22c645941bd80d10056050a8b2c15f21e601bc84e81b301c2050a8b1c46d08de11c46bc8d770be20ea42928420a24b1ae489290f31a1a06e483d8d7ea1e7024c87951338d721552892cced228606f488c91251afd03ce05f86bb052a03cc893913322c60e0c1c3832f062a35bc1c480b9050e023403886b9196e097440982a90e8a1d1c36b86db0e761bdc83d914701a244640d5846f033e0274002804304aa17c466f5163817e44cc0799127052a01c435d911107060e1c18a8d6f196e0e2412e800908c2204c0684009811a097406a8008a2c342cc6dd515f81b2037c8708d0aa2bb34548598d16a2b701e40018136a2b3027415491578dee45563ca8746a2a702548a8c46f01a145268a480c4a29f1e4438b514d8e2e452e3c88702a2931c14852813681e708b4079474b8dce1d2a8a3d1451a3206f46725145836a06e4681513d800e0fda004c2810d721adc15490f10e8a0024033806b0dae33ac67d873b216609542f88cfca0d7022c0468d0a81e70a540488071017e1afc35d867f0cfa09c48358383070e0e24184831501a244dc87580f3227a35646788d6f1a1e0a1c0da808b08c2024433e867b00ce43c406b8c87009a11bc23880b103ba11641de513fa27e450412d91439a1a06d467651419a1606d4675513f99ce06d4683513d9ade44f469250eb812206c4875513d84b6356289dc76f08391c4e3c98712a1db01e406290ed0dd144d626a813ca26708dc6ac47258f161c92835c2950d76086c1c34d2b9a5631dc2038d2e9b071aec1c98309070102fe05f911b1b0502fe83580bf0d7e44c614e8270a25b09f403486bb018a43c438183890dbe0e0439982f70421442e87c838905ee0e02871d10b0e5d41ae835814b225a44dc68d913505ee44c46518065017e09a46c18d6b04f644cc36b87130e5e43e46a983151a0a438c89cc1b5026d44ce835814b226a44b405f82691b0644c465180d700ca35ac13d82590d7619fc33986e90e8a01e489982a9007a0e24671838302da0a54190506ba26a0bdc89680bf04d2360c8988ca301ae01946b5827b0d7641ac1c181c9052a06c46a98ce321f200f439786d70dd201e46cd814d0616341289bc1ad223144d635d906b070144ce032814b02ae01e401e8ce2a26308fc6cd512f8f261cba896c0bf2257446c89351298f2a1c82893c6bf04e5449635d86b90aaa153c06781c50705448e23c8554a2431e4c3b0511f8e4244763ca87008017061c39087250db61b8c3808773018a002c20d511b8d760a441cb8382817f02fc6cd51198d761ae488bc0930331439e33f867300de01c419090e6817f02fc88851158dae1ba403c51118d760e541c140bf8d7602fc87a4d3781c2050205fc0c71ad602fc1488d8304b634dc12e8cc900ae02b414a8d5305ee0c2c68281ad03624442889c7190f161cd2888cd1b01be06d40348ce3047e328c0a6803d01ae443e09b8079221b1c4c885c7930dd144163ca870ca1af10fc20d40bf817e41ae1ca8d9a817f1aec1c090d70d7635ac1c18295070202fc33f86731a0a0c8488283350666293c83588f4a213113c21c5107819e1552882d10521c7036406f90e2a20b019c35d838107060bdc13c8295027a354c38d81d70422440e3738736a20315e42fa50ff8e6e03143738706a1e71aec35c90f2a1fb41ec6e640bf817e346c0da8d051b3643ee35d830b21eb0e541c040bf817e02e435d86b9012606640d5819f035a338c6648043013a1bdc36d8747018202e435d90f507060e241cb82a91b0543e60eb8210a1eb1ae406380cf21ea43de2aa8dcca1eb1aec35c81bd0372341468d90f381d20672878c2a921df03143a290ed8f261bfa875c055015943a635c86b708d211946de90b31b89439e35d80cb070d439626d86a6a1c7346c870c6bb0d72437e049819ca1bb11f42aa50db8d221aa286cc4eb144d435e1858d9aa1ab0a641c150d38d221a9a865c68f2195434614e838a8d57139c35550cf892e12c2866c69707e6135a865c2cb05dd4326274855aa18f1a7c34486cb06621ad2862c11506871a24166834305dd430e19f868d059a047417743618d760d82322c6450d89430601880330b1d42fe34d84e9026a136285ec4df2177125c25750b9803a00cc1f050b79d96098480550b585d20394093508987664222859c09508ee0ecc21e50b18d1e0ce417650af82ae038409350ad8e5e42ae3c9874486c71aec1b1474d8f261d321fdc07307f542a6036816b0109429e3b390a58f161c622dcc3fd0b72170434350a3859a0bb20eec0c9019a00da0edc1db03ba1a1a850c07308ee0fea84fc1790a3942760af81c8a1371204068509982be072a84bc06d212b05dc042509381c204a2848c569211f11cc248508d8d6e1aec59d508b852618e2844c09508ee10d2843c5730d89159e2b386c4a10b325c2928c9ea10707240e590818da21b1283bc095075a41da83fc47120fb01cc1d583fca0f715a42398550a0f301b40425077889611bc21a507588e20fea839c6950a021aaa838c4150a5141be30d86c4a0db1054296506b8d2613bc35540f181e2065a834c6950d55419e24f84a1006d4196355865f05bd418e1518642a0c30b241b48358968b14fc24d852896872d0c27384eb16892d0e5a184fd16a9417e82f8acb09fa2b9a82fc4e709d62b3a131c2a304c5) (ReplayFast.packedGroup 6 0xbdc1c08389055a1884618517584b21adc35c85b11ac242cc6b18467002200540e981870836347c0cf809b117632bc458c057015922be03484670502031438086db0ede1bfc36b8745225a0aac00a8621084105fe87980bf016e0a0407986b90d6e05fc8599133115e34e46b48d0b1ac611b4047910900d244cc6b486bb037222c406290f10e060e2436f83810e660bdc10a510980de035c06a8c7f221232ba458d1331ad214940dc808f00d243cc12c88b1018a035c06a8c7f195e46044bb48b184b2023c03486bb0e021c0c36d86df0e421dbc399821504260bdc0088015070e061c20d80c7033e10fc04d80b3195d22be0bf913321e602fc05b828101e622bc61685f1229634244588d50a297023403481d70dc644ee12a87311a6b1e5439e48b1817e03cc05b817f115e30b42f88467011a0a0435f86b90d6e06e429288b1145a09c412082431a6a031438186df1a821ccc3714d3581ae321a616c08d22661adc35c90b321e601bc68b8d4d1b8606e40eb846d225a035c06a8c972212330a465c04d010922be04691330d6e1ae485990f30502096412d825d119618f415182a5115e345c6a68dc3037201a4371846d21fd2e868a58732915f1ae435b84670be22e84457806922ea22c2457c4670be22e8435c86b7115e024461686df0e661b8c6848d1d08e2149402b849116b207140564c2d8f1218a25d0c08d198e34d46a8809100ae01a405886e3087e11643988db10db60e9c89d48cba26643cc1408ba108ce17c431287890dbe1ccc4658d5111a301a437148cb8d721adc46885dd119645dc61448d18d721adc4688c2d22ef1b8c8bac5251a112e8612e825b04b2023489986b70d7242cc1408cc31a9a34c46e180690dc6015c23687310e661b6c36f87210f1218941288ba0a26711f48994ba181221adc35c90b321e6345c23880ad2266067c6e181b9030a03748758cde82ff03cc33d86730ba605fc8928ba0a2e30f1c2cc51258d6e460c1288c5a974345c40bf808d01e6449487980bf016e0a045d08d0903ae1b8c39886db0e7a09542f88cd51a2d2e8635f817f22ea09c40f181fd22e2023407991250ce619ec2e980bf016e0a0466a917b174235340eb86e30e621b6c39e82530d7230ac1218183192e035c8964ba18d761ae435b85f117422cdc6148c47030216644e483c701562f228bac0f30ce619ec2e98a44a2e302dc05f86b922ea45c4236846b20f636ea8bac06f01ae0354634815f010a00740a15171a24e05fc07986730cf6174c05b80bf224a43cc14086b920f645f4457c08d195a32a466391710dc505fe07991250ce619ec2e990f3017e02dc14086b902fe34e46858d6118fe11ac06b9177195e1d8420484071ace357c83b8d6320f6461c8ba8d690a4a22ba8c3d0f300de058c2b781d103960dec69b81b2a30b1bfc3c986f4a2ef46140bf8c7f1ac202448bb84071abe116402c80b0a30b02dc0bf80f318fe035c05f8d6108d634e48928281224e02448bb8409080e359c6af845922ea033c515c56f091505fe07991250ce619ec2e990f3017e02dc14086bf20d634e46858d6108d646040bf824304e2347c0e982130e5e1b5c3a28977195e270606a8261055525de048804d015925ae4b5897703ce27020bfc2810d7e1ae412182711a3e074c10987330dbe1c0c8c189cb02fe060406282a51455460e35d8b38a30301bc8b9917f809a013c0d94761807644f403e82130dd2005436b876107ed45f612e8a4499ab11bc66a517b88ce11ac6d9513d8e5e1cdc36b86e70dd21da489e517781e6024489280bf016e0a0469c8d6118fe11ac06b9175019e33546b183a907ee1d843b486d70dce1ba439b807d000a084a8bad0f31a1641ac03786bb070e034417b8473042a35a48b8c733037245b636f91698e06031289ed13d00f945963c88764a2c701bc1858146a2871cdc3c08768a24b01a40358d4aa1f743ec6cb46e383ae084a05bc0f3017e44948a186e300de02dc884c04d22e502de69e8d5503ae43cc686806f016e0a2c03486bb0d7243ec83d824d1afe015c88486db0e6245b410982f70b4e16c41c38d77019e1002884c09122d21cf43b7916319aa35e42f8852504aa107c12c843f0161335604886b90d6e4422371d1430172449405f80f31a7a0a2c0348ced1aaa075c8b88c83226e4594686821101be1cd43718719026e052c0a68d6f19aa0e540d881c8a2e3092c6b7516f875213541fc5143a24a03cc69e80bf22e235548ba80cf22ee450c8b7517783ae0a2c03486b90d6e43cc6869177042616c46bb90b31af217c48998d7f22f314946185177a1e634348b4828b00d21ccc36f8703018a06e48998d7ea2eb03cc69e80bf224a35540eb809122e245a414580690d761ae435b867f0cf619cc1c18387065e0bdc87383210422034487987331a1a1b7c38180c5037235fc23e84790ba635dc6bc85b10be22cdc0c18c28a2e7057c0425171811a35528b7d169051601a406287030dbe1ccc8b2916d80d243e46aa51658d760bdc8b25143a26e450a8b5c1c50aa1449689286bb22cb0e041ca8d6ea24b03cc05f8d3d1aaa075c145806905ee084439986df0e061cc436d876f196602248b4867f0ce6449406280d3190645941258320a2d31ae435b846708d6459e6bc90b31aed45968798d0d00de355465980890d7241ec6bf846d018a)) (q (ReplayFast.packedGroup 6 0x5fe03380c5229a04f205bc6b90b5d002607980bf0d761ae435b80b7050205fc45782fd1a9a33a461680952166019c6a5846b001234e404685ad07020bdc88880cf087a00cc8708d09036a037c06287030dbe1c5c09e85af89aa15546a845ad85fa03cc4578d4d017e02dc0bf839500131adc35c90b31a9611ac67486bb0cfe19cc19083810b560e2406791771a72002431142fd82fe02fc05b828101e61aec35c86b70cfe19cc03482fd21ce0c841c085ab018e033c2d690b3087a008401983a3075a43842d78cfb19ee33ac23585b10dc61cdc373876907ee101c2028c71212a34022d7c6b70d7242cc1c48d591b16343c23581b50012335465b45ad85fa22bc6c742fd848244b403482fd115e05fc05f80b705021ae435b824b0b5a42cc67e8d31192e074c06b803f0b5e1b6c15582a90c420e24109872f0dae1ba403c815116d2370236dc0690d761d1436b872f04220bdc87a45af84b6358a2d6c24b115e02fc05b82810b5a34c469788cd08d616c463b8d2f00d21ae466a9077195634ac3b045ad817e02dc457912d00d20a0407981d30b5a325c1ab917b1b66035c109913d081232f46e045ad83a602fc05b817f115e16b407982fd0d721adc04a86db0b6211bc601843d0112098401985af21c2149a36dc0b7119a074c8968069017e0a04109872f0dae1ba436d8c93007e01e40a88db7197b0e545b4c56f03a1233606b80d519aa31a236dc0bf08d61cbc36b86f5012a02dc35c86b7119a3354237907718d210e4647808904c2011c36d48cd8e5e1b5c37a803f227a101c04a86b90d6e33542379077197a10e404482610db710fc05045ad80d20a0435c8cfd19ce31c467d81d301ae11ac2d88213227a101c83b8cf685fb22bc0bf80bf016e0a0407986bb0d721adc33f867319820e0419088cd05fa33a467e90b3048233ec67385b104b6452a17ec0f3016e05fc4578cc1119a19cc33f86bb07020c8417b80bf00ce2da42d680f30ce61adc35c80bf016e22bc35d8cc107020bdc33f817f064223340338b692166023414081d721f21cc436d873d04aa096c12e824b048232ac6978c77226e11ac06b913f05f92da604682811a9a075c87c87310db61cf412a825b048234c2466cceb1ac6019c35d838105ee02fc14086b90d6e19ec33980952166174c88580cf087a34e46b0803308d616c48708b69119a08548a087330dbe1c0c3c480c5054e1892885c6bb0705330666083951ab1330645783951b1e03cc1ca80bf016e3504339867b0d6e1ae485985d30502362c2d891252295300e35c86b7012a42cc21c844f198122be6018395115e45d48c181d7017e17c4034808f016e0a0435d86b707020bdc87c87310db61cf412a82a116dd22be05f91830be222bc601917508ce023c05b828105fa06d4885825b04ba090468391371955442e0eb80690d76095439d873d0dae1b6c3a2873122160aa2896c6bb068a0ccc1c042fd83ae01a414086bb0d6e44b4062825b0e061b7c39990f905ee0bf41c0918786720b7c55c5183817e02dc0bf808f08ce45d460188af2306462c8c3915f00d20a0435d9111072a033c1c083330392067c8c69137195e09848c4518d811e1ae48a08d0b018a1c0436d8721030e14942aa8d68a317035c06a8c7f195e01b40ba88caa30f462c8c39140a31744b40e991898482347a8c3d0e101c6334488c819f00d20a0435d86b7072a44dc1c08caf05ee010c04e86f50dee1b5c36d872f0e8e085415586211491460e60186bf22d7090413848af980602fc0bf80b719d61afc35b85f10482339c13888ae980705fc67880f302fe16ac06786bb0ce619fc1908381180606d40de86b91a1e45ac6cb4c0381e605fc2d580c70d7619cc33f832107020e248ba80bf08ce023c05b82810d721adc6ac85f1001232dc89b8d0f01be41ec6cb85252306035c643804d212e364c2668c02a307075c034912d018a096412d87011a4a1b6c02b8721015a067c0c3517d84b632aa854c04f215145d607991751a8145e601e8078a2ef1ae40da81bd1a1235448b5d16b223145d605f80f3016e34e42f886bf0d6e09041388d1d115f096c52445ab8d7619fc339911106420e1a1abcd4d0b6236ca0bfc17f21e602fc05b828101e61ae435b906b115e0d5c2d58d4d012a30b42d6862119aa11bc83b8cad0872351c12e8047087e0aac8ab80a0a2131e5437b50efa1de0aaa2d6c0f30b5a02da616c0d50c47335465645ad8d6e33548938cad04ba29222d5c0bf01e643cc0bf83570a4e22bc83580b70d721adc2d590b3185a096c69882411b1d16ae05f85b103ae01a405b82810d7636cc2d685af04aa1cec39e86d70db61d1439890f905ee0e041c482a901aa16aa2d7c0bf0b6202dc35d86b90c4633548938cc1146227dc06a8183225916b605f85b1016e09742d5ccd5198116a617b90f88a4f1ae435b8d091a2e16c48598d1486af43cc0bf85a701e602fc1ab8d090b62345403785aa86af02fc457817f01e6149c2f891091aa244cc6a585ad0b5217c41ab45ab88e21002293c0bf115e17c40bf85af0b560d5e8ba85270cce0d5c84651758d721adc61851098d721adc8bc48afa1e641ac0bf80bf016e0a0407986bb0d721adc69c8d0b00d216c46b090b3226644246b18d6908ce06e429280c50dfe1c0438186d70db61b7c3a287210ede1ccc45791750422) (ReplayFast.packedGroup 6 0x8c888829923de369a888d1ef1b4e44446cb40238302060c04580650046471413c8293053246f46ad91b91ae2034c01d825d230a02728e2d1c51a5711ec69551c5804614946d082992222363a011c5250d721adc1aa91eb004600a406691c4a3df0d546b451eb86aa47ac8eb51ed8b4e43fa8f5c3550a4a06040c1808b00ca1ae435b846908ea358c8ef80950872034c01d80d1087e027c13c9184a3d3170c20051e786aa2cb28f2cdcd09aa34128f1c6b919d635a426a8c08a3c3335466351cda39a370a8decda7197214948de51df9ad232bc2928cd51ac51c2638480c4a3bb0d5435b86bb0be22cea8edcd030a4a33f28ecc6b90d6e367c6d390b30a4a36828ebc7610a4a35a28eac6b90d762cb41aa8ceb1ad213542a451d3818a1bfc3c986e900f9474621f8438a39f053409c51cd8d721aec5968b290a4a135467e51cb8332425468d51c98be210828d0c2852341471e37f87930dd20194020840700f9471621e8d629b07360c6cb45cf8d6e173a8e1c30305f6199a8e0d0b31b8545ee8bd8dbd08c637128dfc6ff018946f666a8da0a377468c13f8d5aa2bb1ae435b846508d245728dcc6b90d6e11942348da12166367a8dbd1b705160a346a151b79aa60a246d45161a2c2370a8dac657092146ce2d886e2a33f16c48cf430186020be433350ffa1fe084a8d8c5f1186146be2f88d5aa283450439b51778f2245da8cdc6b90d76466c1b48b2ca35b1ae45ad51a780ca469a8d5c35506e146a62d787488103019404051a7807e01e28d2c06521d9468e142827b1ae1445603291148b9f173c31d419b807600f4656819b19990bf635c86b705f946861468d6aa33f101c1fb519d8b7e18ea887c06522b61e0439b821100220014887515b80ca1bc438d915aa1d311b48744ba1974208528cdc6b915e5445688a86fea33335c417f8ceca32f1aec1488386a23b453c3914741802e031488e86d88e0f1c1c12987810e814656070919380de050a8c8c1b7011646423b5c7570ed5349e1498d26a3230dc40c28755231f1e043935185a30a03128c6c7010189447e1aa80c5223e06128c5cd5506aa35c28c4c14d19ad461e2d786f8a307126c29f852aa2fb1aec8b5c2910705457e0468252a2831e0437e513ba2363432892c7810dc9349e32686369a0f126427d84b099ef1c1c0624cf39a2243cc6794b0f99e20d468798d0e841f0b14170419986a2341c67b8199041d1cee6c2824b191506668be8b0f1ae21ae435d819d033244dc071819f1972336404480d50086027437a87930e7632e40448d711ab609ec12a81d703aa350c69382291b092c3e87986bd0d7e449489d915f161e0e8489b824104ed44ee33f86730d7e0c9418f822904e2457a892c67f0ce61afc8af9141064a449418f420f99ee3444107913b22830e248a0908ca2770d4467b8d11041e457c6838d0d04fe1af435f8b0f0742342c835916b04e2342411f81d718e6095406b90ab8e7642ac1544b0f8d6e1aec587420f841e341c6868cf71a2209fc1a882f7043e44ec6845181858a0d7289dc0691a1641ac0eb913b21f1083e683835122d6083c6845179865e0e828b5c6bf22be09c41148d0e961f4504587420f9a0e33dc35e820f22f245ac1d0517d8d7e1adc0488273101545ae68383510d7e1adc8b58a48a2f3423467b917900de34246838d0d1a220d4433f867322820c74199917d01ae07248c08c72a2fb450417b806904fe1adc8c1836d11ae45f439b87810e0e461c46a80c4a30f1184068517d80d245f28c1c06905521d243c8873322fb43e468551799a12344433f86730d6e1aec672832505fe45045604cf79a0e33dc6db8d0ca1cf02440048caba21632ac8738d1ea2ef1ccc1085125845209c267bd10b0cfe19cc879912522220c8467b8d6e9a0f0d44683513f8726343a683cd0722161adc35d8a49056e0e0a683d08d0cfe19cc89f8d1122be0adc8a082471a0d45d6123831ca2bf1adc52451418d6e45041b48b6ea2831adc583513f848e43cc35b913f056e292289fc6b716de19fc339831f211a1adc6c28369160d0d461a8908ca26b089c18e51258d76442c1c34351a24a0d9c1a8835d0592342c87991349a0f08cc18e435186a2341c1208d0e9a0f341c12d8d0d048e343a1a8c35106ce1adc8a0836916de44fc8af839b226e188c659825f1a41457e89b8cb704be349289fc6bd227e078c35b9186a28343cc1b39134a27f08f41d051358cfe19cc35b8b07063e08dc19251258cd619fc35b835b05920b145838ab906520bbc65e86bb1a22442c89283828337024c35c86bb033544b604986b90d7600ec01e8cb919b2066e07181af0335449635b8d0f065e0ce452c510b853243d614880088e1b1c343ca86eaa12b342c2f88d16a10b12643334dc1a10a31ca6dbc29d0012362e14c8d2f88ea34ae35b8c769a3f11d40684d018902154267bc29d00120a6435b86bb070e088c324863299cf019c6b48d6122be06f489a42fd88d2119417e4cc18d760c2c1c34cbd81c64382655c299222131de31d85dd0c6d30b614e800898070b1416f48cd84aa031488e873c915f1e4c39d46238c4645f465747618d721adc6b190b31ac11bb60eb85b1042d1b9e3c887328dbf33ac6688c7f0db7053409b46d781ae0354634462384c2097468f45af8f221bb22d6c06922f10bf66a690b31a95))) (q (q (ReplayFast.packedGroup 6 0x18f41b482aca3171ae435d918b1659474e8d88d70a3a317b48d884711b3d36f623a84711b7917b62388d6086a70d4c2f648518046022c6e68d6910a247346e1516da23645b28e6c3a92391471e35c86bb165947060db81b91b4d45b68b68d591b0a46d601191b18d721aec8f3516d845e446c8b64ba1974203128d7c28321f145b68da80230d721adc8b68d27017e47046cf90b32362368245ac6b90d6e46bc45a51c1817e350c8a2c6b90cf619cc1f49144a2db46d46a180230d7219ec339847108ea45b46cf51b580461ae48da84610aaa1ae435b91c721d237342358467238245da8e3c4611a4d46d669581b7011601948e38d27236e0314382878b0efe008c35c86bb23ce35a40db80230a8e155c8da51c788ea46dc8e38471233d471e0db808b00ca0314382878b0efe008c35c867b0ce60fa42e991c71aa2152461583f3171d471e01186b921f6008c35c86bb23ce35aa8e2c76323871e543b74439812a10e28dec065018a1bfc3c986e900fa001487f51b1a362356a8cfc02322ef1ae435d8b2d06aa35828b6c0bf228b174c87dc5b1185543d60db80230116004c1d4818b06aa358a6e2c0c5229a04e26ddc6b704f231da6d4c315070d366e35c86b71b07025421e4ac185fe17c45604d7780e20a3c06845cf852e173a693c6b71a4d34be35b8d2e9a8f01948f64753836e022c3a94d2f852e4672011c0231a571ae483d4ce785fe443a59fc27f051234f259dc6b9090215523a9c0df056b0bfc0bf40238d721adc01182b50ea642cc6dd8ce7167621446d38b3f21f6451259fcdcd167e0a1c235808b00ca075c2d890fe90a32cec04581b706aa214259dc0d323c121466e682870d6e1ae48598dbb08d6025403280c50dfe1e4c37a88511afe33542378855198d214635b86b921662cec6e68dbb08d60a1c03280c50dfe1e4c37487030f221d9439982331b9a0a1c6dd846b00ca19ec33986bb1aa2174c0eb85b1042e21441fb82f705fe001c681807b0296051a673c2b51ad12cee35b86b9216636ec20390771b612cde2d88b368ea70ad46e187531676369a59fcd511b0603ca59dc023056a002435d82911aee0e0a3a9c023056a37348ee8d688bdb17b433343018d36199a15ac02306021d4c15a8b3f1676034c69791bc96771d4c0118301056a2cfc05f8287012a43a40dc808b00ca1ae435b80c50dfe1e4c37a8ce701e635c459d91bc90ab097442a4ce786020ad41478cc0967f0d54660828f19aa1aec35f827313ee08b411b86231add2cee12e846f10ab474429142b58ea60c040118ce7056a215406991bd052234aa42ac02306021d4c67382b5012a1ae435b80cf087a0eb41d1827921d206e40458065018a1c0c3c8876521ea008c05f806523b2350c8cf8d9c856b1ae435b90b306ce0d5414d86730cf6174c35b86bb10aa2ce459d8621056a2cfa673c301198311bc8e24855848e366a3a9c02310aa1d4c6978d5a817f02fc6d4475390aa1adc35c83012166008c87481b9011601946b58d391ab60a2c673875322da3302673c0231ad634e41458301012a1ae435b80cf087a0eb48e94cc18e2e1aec1c382f719ce33ac6608d589a5733548f948558602008c87481b90116019435c875323ae46840629077238e357a3a9c0d323bd17be237843c8a4700ec05043018a4a0c048fb85251ac60c0413c80cb0046371429190e90372022c03286b70d760d5459d85ef10aa0a3c6bc80d7018a1c143c5875306ee0bdc6c791c323f2476a42ac5251ac60d541808279019606e46a681d710aa0bdc17f91fb23b52156032837722ee1d42180c0230a4a371429190e90372022c0328d63050e34ac42a8da11a8e031438087030e0a1e543c8878b0e7a1ccc3a98d2f0601351e06b91ea90ab358c35d835510b221540684d2b804614946e28d63050e43a40dc808b00ca11c469580c501ae35e488d8da106aa351a695c0230a4a37146b182870d761c0c3c88733239a36841c382f71a5634bc6a651cd8e0a1e2c3a984711b6603346e2828703720d541bb91cd05ee47ee6c791f982c2051a6a3c2331b8a19ec33986bb1a8d47de8858da09a8f174c1ab8b389a5f446c0794301850e1aec6a683011b420e1c17b8d2a860335340eb82870372022c1aa825706ee17bc1804d2b80ca43e2011c08b00ca1ae435b80231a8e34bc04a90b308f610f46dd8d69075a36c4020840719aa331c0698d2b04f20a4c14b8d7f1aa209740eb825300fa42362d7873e9a5f351c011808b1b8634bc13c8293052e0a646bf8d511b4e35a406b81d7036e47dc20b908ca3ef11d403286b723eb47c487f50ad855a42b487c4d778726365a6a3c08b0d721adc0dc85251a5e031c067827905260a5c14c8d771ab647646d08d710872112c21e80d70746351c8f8c5a723df19243184d779a5e0a5c1498279019e031c29281b90046022c35c86b723e242cc21c8cd5089610f41d191d323e6192403286b70c62169c6a38d4b23de35da6a3c06508d245b46a351f381ae034c6594d4780ca1d9439983f7080e1b8c6a351d38a4a06e4045806523be1d846af80d3007611a48e951f1852e0a4c13c80cf00ca358c6bc8d4d0c9247be0eb86b70d7618c42d382130e661e4459f873f0ea2094c1518372a3a7101c8e951c58d721adc8e251eba23635e28e2c095087a00a404a80d0a22301ec0a581428047) (ReplayFast.packedGroup 6 0x118c0478b3f0d721aec049819d01c603648798065018a1bfc38087030f261e543c886e90db21c5c39983570ec233a466680b7239d1d8635c86bb0126067407180d921e601940eb8017007a332c17f90f886af1ae435d8093033a038c8798cd119d60d5c69c473588ea008c68b8d2f00ea008c68686b90aaa008c6848d0b03ae118c047827f01ae019435b80bb23e91b7e8d191bb1aa90d5e0a685ac80eb008c0cc86b90d6e1aec1a980751a2202fc049819d00660d5c2f885ed8bde36821abcd5b00eb0d4c03a8357051e22cc2f6435780ea008c35c86b70d760d5c36f8095216610f468a803303391b7e1ab8353236e01d435c867f0ce61b6c87988b3064a155435c86bb0126067407180d921e6008c0cc806501761b7c55f87611a9a33f466f81d705fe0534562813704a21c644f7878b05621cd45848621042d2afe35c86bb0126067407180d921e6008c0cc8065011e119c2f88d3919a233ac0a682ff026e1c643c58705018a034c467d137195d1b7e01180bb0d721aec049819d01c6036487980651ad6373436f808d21d21c643c58705185203121abc0750d72155433983530cf60fa42e991b700ea008c03286b90d6e02ec1ab840f012a10f401983a3075a43846898d1b0a4e101c23583f7119e1d943c88703018a034c66a8ca886af19cc1a9867b07d2174c8db8023033219fc8bd86db21e60c9455f808d199217c41ab8dc3197233f2664c6b90d76024c0ce80d921e6008c05d8d0523ca354c17f817f1853034c61448b38d721aec4594075846601d2660c08d02fd17b601181991a36330484a4075804611cc067819900ea36f42f685f1198211c46d94075819e330403a4cb989aa306203ac02301760d4c8db80c903321ae433f86730d761b6c879819d064a0364071807501a62afc61485f1226e330a55fc6730cf60fa42e98b59157d1b6e01191ca80eb1184011819900ca01d404680c50e061e4438b86df0be2353467e86db19bd1b7e0328d0519c61b6c6a9407588c2019403a8d631a7233ac04782ff018a453436f4cad8376341467e8c778be233aa36dc2ff0db530a689b8cc896b335ac2d88d38957f34e467582ff160522ce049819d116300940684849807a053403c44d3a2421ba21a9c4751a4d02ee0dd81bf1a0643cc68c402386a6008c05d90e723e502ee88d802386a6035c01184d323a608cc269802306a6035c06980bb0d721adc4248cb9017e024466a8da10be222cc458847101a20acc1c78b589163350c05f86b90cf619cc35b85d31b3e16c46144849804646c4269c35301ae35546ad82331a7202ec6b580230d7219fc33984d3228a45dc03988bb01a20acc8ba885089a7008c05d86b90cf619cc23885d321f6467a05dc4751a4e0d4c06b91f301221aec35c80231aaa35c41aa884901a20a5c69e86bd0176214455f83a1116246620c4d1290ec502ee23a8d2706a6035c6aa8d7106aa1aec01186b923e6024442480d1052e34f405c80bb0116019433f867305ee0c9418e90f9065e05840c4873686a745b4269835300112cee03290ac86a70d4c26986b708c20a6463b44d386a6118435c84d3237222d62aa8da691630d140a344d3a36a134a0c4c78103921c9c0cf818890ab09744f84851a33646b2269c35309a643a4428846b08ce34ac35c86b722c1214635c90fc909b0ccc18e44d386a6134c3b08465167635a2269c4691a5635a21a9d16d06a6134c004476f8c7a11d431b44d39b160d4e8c5916d0046022c03286b90d6e22c48dd80c50e021e54390873d0ede32b41a984d3236202fc6cf90b31b4222d42f891c9083e004c00a843f030e09540cf825904ba02cc65c44d386a632b4458808b00ca462c8b691bb018a1c043ca876f0dfe1e4c37a80230d721adc26980bf239a368404a8cd508de215465c44d3a36a0d4e42680231ab20d4c8e88d6109a301c48f4435386a621346ad88b1011601948c5916d23760314382878b0efe01c401186b909a241ec8fc91d489a31ae4187855523c50d4e6ad8cad1ad622c40458065231645b48dd80c50e0a1e2c3bf87010f2a1dbc01186b90d6e1aec239846f10a2358c2a484d309a22cb41a98c30995b213414b86b708ea4672426c8b10046022c03286b90d6e21348db80c50e021c0c3ca87910ede1ccc6568d1d236a367c6a180bf2166368437191c90b4e0e9c83f8d9c9a3b32b4426916d00461ae414d8d6123a201cc45d80d0995b22c40458065109a46dc06287030f221ccc6568d1d06aa350c8d980be9a3b008c8e34cad9a72008c42686730cf60fa42e986b921f635aa426c8b122da022c35b8475109a468c8da8d4303ae351c8f7484d9ab622c4426918b04fe1d8469c86490116019406287010f2a1dbc23a80230d6e18c46a3848d002a435a458cd2b238121366af916d2346462c011808b00ca1ae435d80c50e021e54390873d21ea350c1aa884d03160624008819f04a6096412e825b195a22c468e50f58e061e44399847500ca1adc6ddd1f10dc5357e8c580230116019435c84751b76356c0db80c523b21c0420387951abe1c843b7864920ee43d46b1841b087e12328c5d16d231600246c5918aa3bb11c4248518ba2da008c8c551678d721adc8b351d98116019406287030f221ccc38087950e421bfc3c987450dd2008c35b8d391ab646f403e85a700060014318818b0422)) (q (ReplayFast.packedGroup 6 0x327a1abc355016e2cfc0db808b0d721afc35b86bb04e616ac1ab825d01aa27c43fa89f30a4a105c6a880c503ae1c1a2d5c0230d721aec6e0885518d116a61aa86b920f6008c35f86bb190635fc036852506a205d411f82711a4227c412f88cb1965050e35c907b167e06dc0118c7f1aaa34e46b4806d00d21194292835102ea232c0118c7f02ea01b435c907b1ad2022c65780d5018a1bfc38087050f261e543c586f50e421dfc2d481cb0aae15bc2a28d67099a132c6758d61028600cc83a45a981aa022c0cf8187047e000c311809c8a4f27dc11f8270887b1c1406243e984b225dc875819f19c203740c243578d7e09cc35c86bb1966331c29289f10c4608fc1a8c67f0ce61af418e83a110a10c962668aec862b126c8384253892e199a0cdc47301a102fe8c280a0816f008c05f83532396066c05b867f0ce60c9435d835504a6353467e82ff1589094e33f867304a50bf629291db05fe3542129c32506aa092401186b70d7631ec6388ac11945066e1a991cb0cfe19cc05f83250d72356c69c8ceb05fe066c1f490dd0d72475c579419b8cf619cc6b085d316b22c0a05fc0bf0336094c8e542f985660342129c24900461ae433d86730d6e1aec63d8c8b192e328c1aa85f11656370489985d3166e324a0cdcd270046094c0cd8c7284a7120401182f904a6066c64f42f98046066c64b4253817e03cc0cdc15f00de19fc3398147048a0c72079c52500461ae435d91e7191502fe0118c7f048a356205bc249191501d6129801103ae062c6a685251aa1008e03a911b016e008c1a88074816f01d46db802300ea173c07980b701260a5403886bb070e03442408315017e33b40de8d7e816f01d401186bb052a0e1c18a80bf228e149c36d402380ea1ae435b86bb0046025405b90f3033a00cc21e80cf0b5502de0cd8023804602dc03a82fd0011008e05b80231a12343401180bf0172030403a86b70d761b6c685829907060e1c1c482f70ede2cea05fc075017e0be42e783518bde03ca17cc0bf012a1ae435b86bb06a20674019843d019e0be21a8c0bf033702dc03a80231a12343413e819b001102fe03a80bf06a2446c1ab40bf80ea02fc2d485ed0126173c65580f28bdb01d40118d0b04f644ea2d4c075017e1aec14a807100ca1ae42d48093033a32f406c80d108c217b4062808d011e358a2f6c0750d760a541c3830905ee019438187910e2e17b48c481368bdb01d435d8295070e0c240118b0e8b9f446c03a45a980ea02fc35d8295070e0c240118d0e817f01d433f8673017e0d44879835722fa465c1c9832086a3035c03a8023227502fe03a80bf04f20d4487985aa86a31aec03a82790706008c684827d227e343217ec07521e60a642d540bf80ea02fc88582f9a1e616ac03a40bf8046345c68480bf08ca34ac68c40bf8046345c047807500ca1aec06287030db6342c3c882990e6616a41c340b780ea008c33f86730d760a441c1838707260d44190407580461ae435b86bb016e3444049819d006617b401180b719e6344435c86bb012606740718cd9029a01d41ab912d0332023c17c8d431ab61b7c2f880bf05fa46940de8da70a4f120469742fd88c2118c2e78d9e85f3008c05b8cf305f206f46958da685f301d405b8d71004633cc68886b90d76024c0ce80e319b205341ab85ad0dd21e4c37f827d011e0194062846108ca22d205bc07500461ae405b82f900e21b7c2f785270d6e1ae4859809500461aec2f982fd1a2917ce35b86b9012a1aec2f982fd0046019435c8d0d19ca41ac68d80d708d6031438187910eca11bc6cd83a3075a344c20383f509aa155468c45f3804601948798d0d20d6346c06b846b018a1bfc3c986e908de366c01983ad1a26010420391108bdf11ec69742f98d7202dc01182f90a4f448c05d42f980ea2cfc35b86b9016e42cc04a840f00461aec17c91671a2a352c06b90f3033a038c39a42f980ea02dc35b86b9012a1aec17c82fd833a00cc2f742f9967e066c207802300ca346c6868d090a4e11ac06b846f1b360eb46898407237a44f4006821283371adc35c90b30046019423d8d9b00660eb48708d131a1a34546848d0b0082101c06b807d0dd21e4c3978dba816f008c0cc80b70db643cc65680b70db61ae435d8093033a038c03a835721e64684032819b19fa337c6b1803d029a023488a80c508c243a42aa8dc2833702dc36d86b90d76024c0ce80e300ea0d5c87991a100ca023c0cd80c508c2119423390f68337008c0cc819b00ca1bfc3c986e905f217c44248cd085f31bfc3c986e900ca2124671419b98ee341205bc4751a5e11d43b084750d72155403a847505f2024c87983570d721aec0ce80e3167e019405b8d39033633a46668d51011a053417e90ec816f01d423a80b705f2024c87983570d721aec0ce802501c600cc59f85f30e6a100c55f81d7011a01942d38d470dc6119439b8d0319c21e0417f814d22b51cd667d88b319b917ce66888b319d50be659f80230d72345c68485550046342c0eb81990be6023c68680d700ca1ae435b86bb017634648ae90ff018a351c38186310f2218f439990ef21f2094434c82f9165a148433340b788ea34bc23a873521e61d8403a83570d721aec049819d01c62cfc05b8d4d157f33f466f88b385fe0534887476180461ae42aa80ba86af44dc8f940b78752) (q (ReplayFast.packedGroup 6 0xa1405b88af195a004412b4caf82f22d62656c355036e0612655c383070a32a616983629947185413a4c9f8522066a64dc129026203941764c978c7218dc649c5850c09323e1d283f49917464c643c03307f50c6642883e486270c64189868699070a6484d4c7f88fa100263dc57f0c0931de05b818698e711c461446e182724294370432398da0c8a638c471091531b6329864f0d8931a60b0916284db09b43624c2987560fea5d0c03507c52d663598518967f04e4389870a9677135409e4b37895a0412596c139223a061a595c1d7225e22bc108825705ee2c761a7837e90ab097401d885483b7076c1064b1782962c3e0269078958b1fd43014ac1815e17cc0e74abf88b602c24fbc60d0d8927ce01880eb05de08324f8c29901a125de1b3838c919716bc03c48b588b202c2459c3ab07c9215612a908d00f11b8e046825b03aa1b8a428c3b1075e1a1a424c05704da117405847f585320e123cac2c305bd1e4e0f5872d0e7d1e4613e878f81aa0114130878c864712442f9848c86370c6c33c83228017023c00546e384f61b8a3c6c08922b102fe04480be8f1701a487f478580d22e822dcc0730b711e0e13e8b3a8f0301ac89e477f811e47322a4c46d0a911d4e14487528ddb01ac376477b88ca45ba291c0890a451de6141914a8eeb008c6e0407d80ca01f203cc06500f101fe032807e80f7019403d418581160612108c0690421028604480a0814702240514255811a09520c3c08b030d062e045818a87ef01ac1fb409d8112027220ec08f08390fd603583f487f301ac1fc421780d2085a10ac069042904f6033813c8273019c09c413b80ce04ea09bc067026d106e047841a883f023c20f409f8112027a12bc08d04ad108604784208dbb1e4436e472d8f221cb2387c7910e1d1dbe3c991be8dab1e4c36a476d8f261e123b2c7930ed91d5e3ab878e8ec31d5c3c1475f8eae1dea3adc7570ebd1d563c0878c8e9f1e2c3bf473d8f161de236cc7950db11cae3ca875a8dcb1e5439540178dca005a370c6e1002d1b7636e80168db31b6400b46d58daa005a1b8c355036e0a141b8473b80d246ba39bc0df00ce44e2268c47109a11cd602d90b48e6701cc83a4435812a10d205ac091016902c604880b085e31a3c17842f38d1e0bca21bc095086d10ee04a843a8c031adc300422580e20892261c68d098514de35c85368c0b1adc30245398d7214e229dc6b90a7514d635c8534829301bc0a440af812202ba056c091015902ce04880b28b4b1a2c2d244c98d1a1322262c68d0989130634684c0898f1a3426346038d6e180a303c6b70c0d17fe35b85fe85df1a3c17742f58d1e0bd2176c68f05d91ad634486b486cb1aec1b2435f8d760d7a078c09301e1065e0498196832b024c0ca43ff80e60ffa200c073080102ee20780ba8e5f1a3c85147218766428238fc053212d1c660118c9e8e2f008c64d47078046325a382c02319251c0e0118c8e8e03008c64146ff804631c237ec02318d91bde0118c8a8dc742ac12a46df8c2e1b120a0c06f02c2050236dc06f02ae34da36bc58b006d19ae070814580de05122d6c0d70b5917ce22d90868bdf0e743628617067208320a3c06f028d17b6037815f0281173e30d82708b57455439e43fd804a00cc1fe45a98ade1242293c5650395105e2b281cc880701cc2014353a29e1d4217ec6b30a3509162b285528457183c13942138f021d520ced18f0e6d06667e082ff1e75050e0dd910e818b1d5c3ba40bba23601d205bc7930e3d01d61a98d8f00ea0d4c6c2407580ea44640d59137011e05f433f867321e60d4c18f81990d7a09141d082fd10a2105c20a80b70dbe33c403381bb017608ac3118d2519ae32dc02480d5017d02ee12283531add02de03a817d0cfe19cc8798353063e066435e82450742214420b82fd0d721aec049819d01b2007488c9137011e19ac35f80b702862cfc109845f20f6425c07980bb0d6a052c0e18cf1026e1c643c58705018a149c06a8cb68a4f35fc6be84cd20be2baa1a9c24500ea43cc0118353192e36846bc8cfd046a08fc59f80671a9a34c417f81d304221cdc3c086fd226e4464661819f07d3022406a8261008a02721a9c24b06a50d5e00b91250e6d0d4e0118c8b05fb023c88c81ab033e44dc87980230d72320c63886d718d231b413f80670376010c17e809d0dee1e5438080c508ca41ec64f42fd8046097463f424580ea05f40cc824504920d42122c24505f9084e10988508287050c67843518046321a17ec023192e31fc2f8835319450a8607180368427105456c414385fe350205bc06700d233a203ac02300ea02dc63982351a1d02de03a8023028601d411c86b920f602da0a1cc8b046a361203ac0751a1e008c1258c7281e7014c83c407580ea008c39d40b7804631fc6e091b0810b01a41094075816e01d46b18355010a008c64b804d20f205d46c740859ac635e435f86bb04e6330c12e89f680eb02dc35c907b028616a41ab80f300da013403a835102ea021203ac04d0b520d5435c907b167e06dc04586bf0d7614946a8806900ea1e54380874f07d2031417e82a10a4e365a17ec06d0d7241ec0db91ab22e60bf21f4c04d212e1ae483d8dc90cd61adc35d867d082e104458b8459215236c42638ce1095a2c7203ac08b0e421cf41f4807481e71ae483d802301e6) (ReplayFast.packedGroup 6 0x8dc3e782611d0e0bfc75447cf9e460bfc7d947b981223f741308eb28a4f0d1419c839b072a104c2938237118d149e2938c0320e61e92293c09504b2006c016820d18f61a2c11481c5072a024401580930bde06cc43a812d111622b2209c259012a024400d802d04a2149c1aa8ebb08263a92293c25104b2025400d802d1d323a4c209c20d18f6300c417435d86720d1412c83470f8622fc88d8095012200ac00d802d0126049c1cd839506ba104c12885270f723a5474c88211d261a34114820d0bde3a0c63d809b10f11ee6015801b024e02440c083550f7239d412e8ef28a4f094412c80950122006c01688150f4e211407e8c7b1d2a0834421835503ce3a92209c395073600ac00d812704b202440168413102a1e9c07e8ccf1cde3bbc04d8261107217bc77244138056006c09380910126104c0c08eaf0f7239bc13085268f73208444587b901fa2092293c8331de23b9417f82291dd1104e74b8f071ece3dac17f82611ec208a47ac435d8fa20b24209835d04b2025400d802d04a23a643f38e9318f60832209c79d012a1f8427781350a4e09441aa87e718f6104a293c09501263ca479385270a723cac29287e288271f3c12c8091003600b410687e503ce3a947c644118822104c3a04e958122024c734825d04be3b8c11d8ee09d073a0c74a82ff1d393abe0488eaf03423bba75dc25f04b63aea74cc0910126097c12d8e989d4b3a9412e8f94917f031c04a838700e922b604a8841115a3edc45f4f8589e634f23d9c7b3107641cc4434ed9882a17d2463cf8d1e220bfc7c248b789ea4442451c091012603d40d9488b812a024c89c483390660e5476e4821911620843d281030f65208607f80fd1041222e3ce87cf02021f72419ced906aa3b5a3f4c49709c612c23e1c853118e44fc3f48181116e211c1648095012614e429d88a30a7a125424e888b09b21f0c19d88331fdb040c17044d98d3604d427184d89f6f094420a8fb71fd944fe42382c9227d3ede79382ff1f6d44fe0488093067220cc89ec1b3226f03d41704f5b893213d408084b0918f0ce4419913d226e203c1cd80950122024c74981e7118e31ec46982511d2e09847b34e938122024c7498f5904ba3d6a89ec339106644ee0f18c02a273127429d513781220e6c13745b78b6e1a1a899c61504e544b6128835c86b70b241ad51258af21652891c68f0d890d6e0c0835aa23f20ec2798840a23b0da41c6511b8056052288ac4f320d1444624c84b0a21b3bf47bc81a11d8104de8868136a1ff016405844d78cb6198426b435984a20d62210c46307520fe48e284208dab01a40e986d4a1fb119c1d485b107f143ee04784650edd43e614481bf22d143de0e981eaa1eb0cec879c11905e9114622886c4a1df12fc874c56f0a29439e23f8400a1c7195c870c471091901460289078a1bb126429550d78af2165a85ac0d12167024c1b150ad85460e2a855ce7d02a2399a851c14d02a63cc2850c52508351d0e3ab8742a137016c09650958be21072846c1b501be0612465c8cb0df141d68c3809c966f012c59b501b8c1a1802805c4ad0a091c3620584ad00f61c340824dc580ce3712804c1b5030a447409c4f7f83aa097c8af4f0f8b0e1a8434345ab84f60aa42d5915e9e1709ec0ea825b04a9395607481489c631a7c19686b49b9b026c2244dc986ce0d7a6e1c3791b830b4c1af4dbd892e13742584dbb8aee199a6d9c5770b2936c61a082ee9b4f04541774da183f20bb26cfc11d06760bba098c6cb0d8904ae098801d0255365e24e84c09b1f18243624d8b8d9636161a486b49aff1ae436246c78d8e1b121f3c089011a099e0f3826687bf0f7c01083e69afb1a0c2d24d79893a130a6b8c3bf088d35be16683629ad712742634d69840e0bca6b3c2cd05e5358e19d82f49ac308041784d5f84020bd26adc6cd0d89356616582f09aab0f5c2d24d5389c212c26a8c57f0bfd35360c885369a97022c0478d0c9a8f19941ae4d438d9e1b1269ec4b10cba1a9a69cc3bf0b2534de09084c69a63160c2c080369a5f127429a4d2b85620342693c12305e5349608b84c284cb0a8c1324d218206069a68ec4e10d4d346e34986a69a331a343624d17811e02242224d15811e02346874d13856e0e82688c08b01120692687c5790bf1343624c852c801b01a43b49165220645a400680849a1701640574d099a1606d46844d0b9a163c2c0de8f7e9a1706ec0db81bf1e1d34260dc81b71e8d01f61fb84d300f933ee67d8e31051a38ea682c06709aa1dec853813c9a0716142ff4cfd81aa110402380be99f70a0413f8e5499e733c4806840b201133c62038409201533b602680ae99d703a40ca4ce98c36117a672c1bb05fe04da42ac0d70506075c42a4ce381c606ac0ca4c7b8c1631ea66cc0cf091909a666c90eb036201541358269039a326c34690868daf163436b4ce18a3e153266fc5630b9711cc2a945c58b8a172c3434cdd8a3e155266cc39b21d606c402a826b04d2326c3468cd6876f0edc1da8686850b0234142911e8333066480d4cd7873e1b1266ac01d232519660d88658957f09ac55f4cd183a6469c8718210999b0b2c1764ccb8ad20742664d187013d331e0b081c899871834302437f87260dfa32cc1570391194632c86510d8932f6069803b00f132e62b481ce996f184c3624cb386aa))))) (q (q (q (ReplayFast.packedGroup 6 0xfc13088cb0a4536e62b98023019a01cc82d8db908163da482a4fb7a072091c8094719917a3d9c2b487189f6700640588f958c2a1b121f8c27d03a6098405f80a107e21be437380849ed701cc0368c99192210146464e9384ba098470b4e5b913e217415187fc9c7300a400c868d0d160f9238cc0cd00e601b47328e471cc23a4c2028e5b04821c6436086d10d9a091c42e848d113e38e422c82a304ee1ff238cc06d00e6398473284051cb61c6464e80cd1ed331b4362845709193d9e2b788bc9eb3009400c868f1eb13d868918025003234640964f598d1a04b2383c0cd00da00a46cd80bb81761c1a795c0cd0c9e11342464ee38cbe0b8245ecee3019a333c46084910bba22f479584eb11293cae66790d311813b8e2ab8ee29e53350c0e84f278d9e20e2790cd431d613b8e6678ee30ab13c1e01d90ec9de7194c3624ef189fa1ab245dc8bb001e0fe23e0c6ad0f813ba62f183e29dc713f427288a09dc314c42a848ad83a622b276bc173097e1472758c17903a123161d4841a90631264257480d901a20c40f388c49d5f079c2cc4ea980520064309859f07c501f600a800500f93a761e484b68967125c2594e9b8bce227a74cc0290032167c1f24e978c321b1274ac101096d1eee3dd84dd09e2219a3ddc86b09be22523d6c7ad0f76225427f88668f7713a4276886a8f5b1eec3d684e50f693a4e039806f00da399470584cf1cc1333e0368da9199d3a0e7ec84cf1e4136a606685529a3b1e843624ccf8e321a2406684910d8e1e8606687a0992703344dccc6d09211f6681885b120791e663ec879891af186410388c79afa0bb245fc0cd0f9122ee13e800c915b09f43c547818f020212451c6810d0a0782449c3a5080a0fd2445c9ad09ce26e2443c1d311070a2c0424879898204b2262c021005200bc01a9067098921d623f840290b30a546d4484f88a60eb421a4847850203548b448458a4a062a421c1bf051a0dda420c1b501be04f241fc1ad015920761dd868682af055c8c947af8506085a3d1c0ed02911e663cc87af02061e8a3ecc81d0f9604043ec481d81fe03f440e483d830214aa41dc09b035120e635d86c4906f1a7c19a86b490670f24417c5790b25209e32e84b0904b0cac8654821878e164a40bc595102b196c35448138aee164a401c2d102260bca2fac6210afa17d2400c61b015609ca3ffc09519251fce8158e49080e40ca3f8ce251f7a101c7df47ef9f6a3f042f88fc68f3b1e741ae47d18122186410382748f3b024415b81f904dd17860fc82f489b31b2c28786b486bb0d7442c44138a7e1f421aec79d0bc2104c40981c50fde0d7436884d9030215bc35a853d0fe2094446b47f181263da226cc35d09b114f606480c7012a19d434e87c289b31b443f888bb012a024c29c853b1152223429e84950cee136435a85110f891fc644588ba8fcf03fc3f444138826237a2f0c4130bc2237a3f0c6990afa199a3eec2611d61178645485e10a7a1f7404a80930a7117862f0879d06ba446c06480c7070e154c0e080931ef6407c1aa87c5026a3caa2f0c35d0192024c2f0854d0fba3dec45d81810fdd1f7645d853f11851f4609a8f3e8f93192424845e191161784064848a8bc3032404a8091005e006c2f083e508be1e8632784908bc303242f084908f3b0254049879d10821e8441f888b107620f43d3853d0a711e9e26e855a8f4321043d087d1107a070429f90c90f4d1e860c087e110811e76209884706ba22fc3ce86cb038a1f440c086890f921fca3cec6cb06ba032404a8093107e14e429d8677048a1ad2209c35d117e1e84209879d0fa61f4442087dd107620f43f1c6931a391f76368868d111620fc0c087c98122024c7b48e9b04a2026c42289f710711ef604a8c7b012200bc00d860d0fcd1ece1e585928f3b1e740e081c5110e1ef427d906910811ea630886c48f3b07140488093036603d4091820f104d104e3d484130f661e740e087a90fdd1e9620a8b448f3b1e94839879c8f4b024404981b301ea048c839820f0f491ece20987c90aae070488a87b28f93104c88a87dc8827155c3e88413223e20ec3e481c10f4d1f262ad853d012a024404981b30a7203d445b883e8827024404981b30246104a3d4c7a90f9220ec445883f03021f868c1883c8f931ea43e4906909ce220a3e4c88b0d2a1f240c087e08f93222c34a87c90fc31aac44947c9a30622a23e1c6050c0e182431c47a989e641a427986a70d2620f23d0c7f30f4220543fd47a18fe60d7488d87a91116200404987a10f861f240c088171e111f0e0e2907310051ea634a86a70f52071c40147a989ce1ffa1aed11b068e1f0c1ae87e10fc61fcc19c87f1068a1e8416487a90ff61f9608082e08f530b2404880930f5207140d9880301ea1f923d4c88b10020ce43f883450f42024c3e487a901fa060476b8817826a1ffa40ac6950d4e13843ff47e787ca117a3f2d07305c21e8419d87f08fc70adc048826f03c60ce43548695180620523f0c3470f8620dc3e9c6950d511f3e04882bb2265149e16185268f730b0c17047a98056006c1a28339024d0e6e048809303650d761a387c306ba20dc1a283390f52205c161839b0fa6149e07e82e087371ea40e29073109d0d761a387c3117e446c19c835d0736104e40a88a3041d0e6e19c839b072a104c04885270f72) (ReplayFast.packedGroup 6 0x185c30d87991cb61e7c40287f90f770f2426f90528f3f01cc42d84df0f3e3b3a3ccc1c7038a0ce43cc470f8f4201cc03687050f7e420438747a180e61efc06687a10922194c3dd4849819a1bf42b78f2109211efe3468caf1dd11eee039806d0e0a1b12387c07300da1c143878ee9019a1eec77984908f7701cc0368705210d1c3e2b78eb085fb13343da410580e601b40018e4105fa01cc03681051cbe3244382870f1d620e7468e470f80da01cc082856f1cbd15362b781ca820b01b40398105095212b427b8e570a9a3a64036807319221c14362839d039e1b24450454d820a01cc036806f1c0a053c3da81c30f750416036807300de38140a780f5004a22ec3878ddd020a384c0d68196820b01b4039806f1c0a053c07a88bb0e1e377426d80db19221c140668019036a04e438a9129020a02bc056861b0fbe21fc44784c90302213c72e88450d8a1534730410580da01cc0378e05029e036c0da81390e2a4414894870f1bba03340cf8105030e012c0248e571c36213c72e85251cc22124036807319221c1406686c50a9b15ac2a6470f80da01cc0378e0501b61c3c70981b5167e227a387c04300da01cc0378e0501b600940cb819f020a1c2c38787130df204e405c809d0f7e38b245dc4db1af221fa44fc043034204123d6c6131ab50bf617e806d00e601bc70285690ade39842668e5e8c471a0426342fd80da01cc72082fd00de381431181791cbd188e266830589ca13ac66788c085fb01b403987ad05fa397a001c3050c46227c06686230922000c0368351190a31b244ec08904fa035438447bf84ba097c71a823b1c3515b636080cd08b63ecc24641738ade0bf2001c00300460c1403987bf113a15b40b98d890d8905ce2b6802300e605cc66d86c482e7008c0b98f60913b0c1444e889f82f20bf244ec003004601cc6c48c928ffb1ba403c47bf8dfa0c1238cc26101411bf62b787a08007000c311c56f0609000e001814b080e188c18282fd0046361c6494003880e1c642348623060a0334039807100da018c3df81bd09aa1ff47de86fd092222fc32b87f31fee16c406b88bb00051bf626a84db0f6a144437e47fd8e320c1431184070f7e01c43fe81731dda091c3cb8ef48ffb1c641828623080e1efc3e0c4d50f691efe26d806f1e6e3b7c35981730f811bf635688a08c47188c18286fd097e05cc5ac46fd860a15bc03686fd1c72324a3d5c1d304211c1e12890608e0715b4362462380da0d4471c83050ade324a2f7c5ef1c82102c81145ef8812101471f43f1880e409a182c06f0bde008c38187fd060a101c2048f6907e23d9c7a543f18e320c1438385ef00461c0c3fe840708121eac26a81bd0812101c7b48023019a018c636848d113e10fc3118cf101ae1e5c03b82411f520c8c1f88eca8f573da4066807100de3c7c7e784d50f550c1638c87070bde1c0c3fe8023019a01cc038806f060a3f4c78e8d49081613347e687ab98da1eaa182c5ef0e061ff4011807300de0c1467c8f4f08163d9c7a443058e321c1c2f787030ffa008c0668073060a33cc8068d751112133436286530f571234311889e860b1c640de85ef0e061ff401180cd00e6018c13e830502a236d4843888920a60c8c7958ecf20b2119467e879f84ba3fca182c27d0bde035c38c81bd0e061ff48878ce705ee0c143cf84cd0f6a0d2c35488a08f3f008c0398f051b6a411444e86c502da0e543d5864f019a123430d879f0f7d227606586d107091ff601180cd00e612443fe889d1b6a31b244ec7fd019a124401184071ed231b23cbc46900c606f426a87970007035c13e876f1b8a1ba400180788ffb1eb444a84e509d60d2c46047038bde1c64066807300de1c0c24888bf0ffa102479c84cd11291ff6039807100de40bc79e8fc3207613542d885dd11391c0e2f78073004641ca2f7c71900e601b42f783511c82391464284cb080a38fc4449087112917be6f285ef0e0605b43d6470380da326438b8c928bdf1c64039806f00da17bc72f8e0909aa22922f7c7191bca1c1c066806d005217bc324816d1eb231b46cd8075185a1c022f7c0cd00e601bc0368019004e12343818705192238d470284cd0ae61b1430d845b0ffa396c2f78ddc8e070334246806d0996101444f86231ed638cc2b9806d0e06006401386c50c36116c3fe8e5b1bb617be2f78e928c4701b471c88890482116413b87fd1bce1b1431187009bcf1b44831885c9bcb1c1c38c80cd00e601c4037806d00c61bf46f58df31bda31ac6f28de91bea11a40de84d504fa10146f88889222a217444a8df7091a227c21f8459054e0a8c6e780bf048201146f34df780da01c46f480731be600a400c84890c920f8c6fb85d5222122560668491112a18f427e8e9b114144560669081137144462d8889c8e0f1c1c066807300da091c8888e411c8a321420286511c7e3d9c24851118e0e03340398657092241ce839902f1b12102c7b39022a0e7101c2048f69204e3d9e44490869dd336d42058daa9b73135444a48bd848e409a38cc7191b7222f47b38ee8a0ab075c3c54f8983ce0b92774c40708123da42b98ee89ed338e46d64ee98812101c01186c5111215a482b4ead850623426dcc8bd1ece1c642b48db89d533ba42464889819a115c754848c8f3f0a8c3cf485b90b60a8c44448cb81ae01cc0388f891d5a)) (q (ReplayFast.packedGroup 6 0xf1c40948d180d243e2465c1bd1a091e0e06b87829183183c1384719808a1c6244ec069113921160dc8844917f00fc87b48bd852203423bfc0df20111dee231877e8a9306fc2a446ed850e1bb226cc06b0ef50d261a484d891770ce46af452381a6148a452c2cd06bd22863058d50904b0454412482b815e0164415489980ae083244ac439086e1274447c3ad098d22260b181ca910716c403e487f832221de29b88718d0a0d8a42ec08b011a4602415c02100aa35ac21d481783ce205a1f3c3e70fe520261e584468fef064431943e79a2e0f9c30b887a87cf23241f387f70c1e186c41547f78fee1834404484985a60c72416c1010fd1202668a88089057345443b47f39a2e1fca40dc50b0d691fe626086770d691fce40d86170c1a20b468a882a8fbf1a141904781859a0d9203ec07d0f011ebe0eb87ae8f830f2c86b47bf879637323dac6a107fd1e866d985950af22f223cccba30c422e9a3cbcba3078e2f323b6cbf507962f2a182c03b060904ee889813a8ec3059c58746ff83a60a2410846df809e03840ac81288dab25944b483cb12cd18ce24e85368c631a1c428856d8b1200da182c0d320ea01e20b9c4791dc10336306858b085617fa050c6cd1f2901c60388b4f09c22d7a038c4dd09ce2d42037c631019e18ca036c6e50e61018e27184e909de2fa2011c2c30ccd00662d8888280070334038806f00da000c03180a100321bfc0118173081200f42038f1f1e961fe41238e8f1e62034c182848b117e10fc7ab85b104823c5c38c9141110d0c16011801900c6000c0b9840900de101c7a5888919fe01b437f908682e701bc03686ff01ea31bc70484051c06232c4448e0702e60c1470584cb0ada22842d6c6c90d8915b6037806d1c12009427b850311761ed444785250386065c6fc430580de01b463786ff0acd05ce44a84cb0609008e037806d00321bfc05080630ade008c63788488047101c011806f00da1bfc649402380de38e467a4019804600640b980a08abf06b405741798ac63382011c01902f2028200cc55f00c6006420484071ed2000c0a6802301b603d42b486df119615b436a87b509aa16b236fc55f0ad2000c00c814d00c6101c20480711f9e415c45e879719e11b5600180f50abe15a403180190812101c7b4814d0046036c05088cb0ada16b435686de8b5b018c001803d081202840388fd91daa41747db8089075216b437486d504823ec236fc4d50dbd157e0018019029a018c050876d0abe13543b0455f80c61db43cc80190812157a3ccc8c11b72333a3b6c01900c61024356476191420d2c3da40198032018c26788a48dbf0d2c45040198dbe01b464c871700c6000c066801909221d843678d1c8ec301b403180030dbe00640e780cd09161d846f0819f087e1db42a98e648edb000c02180db00c6135417e885d0e2a442404f80d507211d860368c990e2e1efa00cc0db00da009400c85570ad239940de846909aa0bf43da871d03861d843ef85450a3e065c70a81a10a4a378473186fd889e02ba36fc06d19321c5c0508063000603d40a586fd1cb21db40e885730ad2132473284d510fe0f141e488710dbe22623b6c0f5073a347426487988dfb052c0368c990e2e22248438889019a1db2050c00300da028437e87a1029a053c72247a18dfa018c037806d1bfe102479e46fd8142052c036835100de1e8467786fc8f4301b40508003029a32140a583510dfb033437e856f0edb3ca424840a180da02846428351019a26e40508063000603d4037806d0ade15a4722817b1c8e132c3da456d9112033422c848b020b356c24640a18142035c0698063080e01b41a881051fee1fe475c41058142034c03184070812033432b848d0922041422c856f204d04162b78ec08143000c01e807901421ba43b6806308120334038806f020a3c6c79e856f0916124445f844b0c7a195c7a08f3b1e5a11ac2d882810c4a17c479241059c72018c204806d06a20334082856c8e0b40f481b85f11fcd15b6036835100c6000c07a806f02f6324c2b487c120710bf60de84d50271028603184070812409c2b78063080e01c47de86e9225e0334039806d092222fc32b87f31fee16c414088d11fc5018e066807300da1c140318d89014204162b789b881430414001806f00e6018c79c814d1b1201b438280f5205e05ec649856905fa40c2031c1050006033403780290032091c2b687a100c6428c754807300da1c143fc8ebd01a600f421f80a10dd601e2050c0d300e600f488480a104823e5c12f8fde80c71e842b68003020a01cc03687050ff2018a465c0290032216e2259077100b35e41f04063900a033401480191d52112c21f814d01ae38e401e807300da1c1403c86e90dd6442412088cb04fa216c031889f98da424242dc07301421c6412e8f8e80c701cc0318ed11d9a06f487d480581ae00f4039806d0e0a01bc7a7815300f21bac37891090e961fe47468805087e028413082411e292016037807300e23c7413e80cd0052006424683e30c7a168c15582611e291fe671c87bf819a0c8a3d0c56d1c7201cc036870510911cb613081d304fa1e3c3d083890df21cb437390f704220b7417b834c8f43098404e479f89b61ab22b6c1050ada000a387c24105e515b6123807300da1c1407a80cd0f7e212467987a109921c3c2b6864f091a) (ReplayFast.packedGroup 6 0x1b5615e83a080e301c436a8a9313222fea36ac5e30da929be3508320941313c426e8b8c9363138427b8b82935714cc34346d58daa1aec70586d5136201c44d5887f12fa27e63c9897093571aec3638c568dab26c436a848910fe1ab427084f3135526c636a8071141227e453789b114fa079c6784a7d8bce291a537c1031a0a34f42708489181527e60388a09020629bc4fc8a7d1f12040c3dc89ee94fb27e408187b9160127e6081840f14fa370c5408f890bce27e2540c2d31502179c5274a7d820629f45a48ce110c12d262f38b6494fb0b4c2078a7d1503040c17282e10cc617e412f825b1a420e2c0be836706c929f62f38a3e94df2824530c1031bd128265048ab894432aac2798b4e94132acc4edc83314ed27360f382de93931a6435449b18bce313a36ac6d517f6178c36a80711526264650c8bf10f27079c89246d590fe01c43c9897d0daa26744b689690bc6270a4b4c1e7079625a44e685970aee176c4e449698b2e19844d884ae8dab178c038887f0f261b5420789a10f82271a36ac9690daa20ba4c6c1e70f2920260f38f890d5a12b486b47c18796343c223825f0f811e4e2f180710f26263420789910206103c4dd89db0136202422383c51731276e2f38bce903b0ee440e49bb941228f41e584b5092e28824c8c6a50206067c4c889bb0136111c1e58cfe93773e245e149918206282451e83cb096e1384510498d881e2a044ed809b088e0f1453947938bc61e4c038898d020620ec4c7cf89178d26365208f9514191e4e2f180710f2615e43d98a848f27103c53f89d90136111c1e28a6e8133343c1e59101050e111c3e0809b013207543c98f7e90c30b4c1bc836490931a8442442bb93b62abc54083cb0136111a038c5e710fe01c44d48f2110fe01c415d8a9316a606a64cf82c105be078c719827080e33c8443f89bb00e221840d489ce90c33c8443f82bb012a103c4308b4916ba3d5c3458b6307963d242378d2a835321fc61b840f03523d5c338868b06be0d9c4c6810319e6313c7c28bce931b2abc54083cb05723d220d4cc3f154e040c6f98d3c80e326ec790887f057601c40d4898d131e3d5c3458f95132106a60d48f570ce2297e4bb835e835329f44de40719e4221fc15d81a900e23d5c43b868b02fa3ba452f4071835226ec790887f057629845af81031a7a01c45aa41a99e4206a47ab88770ce21a2c0be835f06ce30e4774cd21012e3ba2679cd3d09c213dc2378867216930e62078f8e83533c8443f82bb035126ee790887f0576155c0d4c9bb035130de06782b1086e09cc01080ae85770aec5dec27104e62a9602b80ae93770ae478e499f86c60d7c0be8367034a0e3c04b829d04e506a6790887f081e06a44cf8c3713762ef455383cb14c7040c5e4499f933e30e45318bbe933f267c53ecef50d59267e4cf810305ca0b840f182c104ea0d8c04b817d1a41267e5528a6314f906a6790887f035237ac6278ab7179e273408183cb19e612da0d4cf2110fe103c6f581a9138a298c4cf41a983522d945318b4a83533dac08181a3035205f404b836104e63e5e1b390d09ed72ac45418a638796111c7b590d694bf298c52f8f958af21eca7c7ca8515663e161e590d11e913dae0f1809704e93da63e08f678572078c1384f618776163a7acc1e305bd3d5e36688389e9712940c985369e93111c04b82771a37078c2cc4bc9979212d24d6cd1b135938b67168c3899ff313c6088cff13853cb624b8f2b879612ba794c6bb05a63c3a792c3b308ee10da790c87f1d953c760fe827099cf0eb46734f1785863c5624d86669deb13844d54ddd9bba2aaa779c19706c53bb6001886a9dc31aec7704ecb9d9612240e74ee9857209ca770c44f0ca209ca76fcd2b006e02a41394ecf9a5609c413980a903de00da765c2bb089e09ca75ec44b08de130424f849d1b053aee4ae84ed17493ac62e985e89d5311bc2484ea5812a419c26084c3075a044401b4e9b8d2a2bb274cc56118813a4e2378d82911f025401b8127111d0a8604a84c109860eb41504e8f9876305c5a28c269a6f0f6469b4e8d865e0c6a731c4fd09d6302a72dc4e720d13456618840f1a29396607a820e9caf00cc010812c96b32d6455b4e398bce315a71ad0d31569341e683895e8b5b1a242d64e33853a0e42683c1011a0d38b626e8c149c2b05f46864e0b8d8e318a701c3bf105d37e60c091809bef040c1074df589c213dc5c34df389c2302a6f8c4df1835156e29f855a94b341a452c49b189c226c26f5c4f30d5937a677186a89bcf2d1460f4de5893212d268acc41168a3072616c9cf17f6345460e48e98206040447444f589ea30b26f0c4e709fa2dda6eecaa3168a2a726edc103035133fe24b8cfe8d8f1a2436341318d1204c26dcc62117ed1aae34986aa9abf0fcc2d94d538d4e35463498a9c9a930f2485e4d1d856e09da68ac1031b7934160818f8499ff040c6a94cfd89e213745c34cf982061ee2437c00310dd0f6e1ed8cf5841216924e8c9d102062ff2679c4dd183533c608182e499cf07f42d24ce182fa068a66dc3c921ad333e2728bda995f13c426e8a6a992713c427984dd171530b627884dd12312f2e2588bc98cca0b825acc5f90af22ac25a7d06914b52cfe27884f314e90a160db828493e703844f9478d81aa1e324b3cebb1d49211e044884692cb))) (q (q (ReplayFast.packedGroup 6 0x1c43a18ddc8fab184c79347cb81361f2c038843b075a0ee40d447cb8f9601c404d85790faa34e40d447d5881e1254342836302fa14b4354869318111f2e03887270e87184c3468f568e4f026c20785e31d1d19563488693183108761b383608353130426384db01ea06a20d2c68306bd026e038868d081e12743fb853702fa069479386150c26087404d897b15061fac4ee409b843a01c424e81a50d1a3c9c30886150fee026c4b789c503ce15e431882c31b86261204dc21d00e2069404d868d1e4e1854527409b80e2069410e8793013518c617187cb0b2d11161df84c681371a3479386130c22185451f8bc501362f1420784448a5303f40d3421d80e21fdc10e897d043a0694038849d0a6e1a3479386130c2218540be840f0a52184c313ca850af2208453b45298caa1f5453f421d834a01c410e868d1e4e184430a87f70a5108760d28071093a14dc3468f270c26184430a817d081e189c6e18579043a1e4c4108a068c4f2f1c3f58a408bf312742608d79088f0eb402e83e2854303d43dc421d8fa62b620d4cee30d4d06962f180710fee06a424e8537043a06942fc84470e4e127429b848902fa26ec51b81e7093a0a82223c0710fee06a424e8537043a06943938071093a1fdc7a58537005217e40d4821d081e189c51b8bbf0136111c1e38b928c4f127429b817d137517e610e8c56834b05f420789dd12f62ac45ac81a3034a03d412f84c7084b0efc86b42a1a1ae1f2c172421d835201c431386310bf201c43fb849d0a6e10943a1883521b6136c26083bf07b2435c15081e312d60b6410e858903c11d0e4d684db1d7917e62fc8b670f2627ea2fcc49d081e17e435684db0e8517e624e853702fa068c07a84c309b61a9c520865b034a17e412e83908c6301c43fb81a90c4e127429b8f4b005218c4415883509b620a241ad06503ce25c2415c88b135918c6038849d0a6e05f43184829893a1d0a318c1a301ea1e7c261462780e21fdc4be81a900e2127429b834f0c62189a3a1ce03098118c624e853702fa3d2c3468095034603d426184c709b60efc1ec9069105e1aec4148a5721a60b4c3188aac8c4f05f431e840f034a068c32a80f52202343c26184c7112a0a1c26d83bf08c2434c86b86270e863dfa014c46f086e00d40148021111e143415047eb81361f5622381a70f970efc07a84c68cab29fc04d89d8884b000c3ea41a99056109421480711e961fdc3e581a90c2a1a3441c87eb0caa18544e4481985a60df41af47eb8c2a025442f8ece835310942148f4b0fee02540d486150fd63b3a0d4c61503511f2e21284290c2a02543e588191d9d1f2e21284290c2a025441a87cb1d9d272613881e3224920d62128429012a20d24cfc4db098120d630a88351dbe0b644cf482b8c2a01c43468f57093a14dc0be87f71056127462289d51377068c07a84c312f3136c2b0482b92f201c441589bb0c2a2b241618f6705bd26ee30a80710d1a3d5c3fb90db1376177461e49bb8352261c83484e7136920ae415861516ce3d9c892482b8c2a1fdc41546318d4218c2415c2d306be0d9c1c5829d105609ca4bcc0710fee25e24d2c49d1343017c02d84c692f3185455e8a6712fa267c16985dd14b6272455a40718bce01c44bc8c00933b0e141af497980e225e24c7c49b17bd25e62ee90db17ed212683481e713d1026624c8497180d01c603880990c2625a2400c3cb106103ee2bc802313cd02662f38071013203ec4008c311572318c4e781c31a0d200607d88010bc6314455c8a4918c6263c62048018bc601c407d8c51100230c46318c4117a212642798f2a81f7179c03880fb0f0f11bc4bc4755879212ba393c96f0f262712294c9f9138d0aee0be836281f7178c07d41858446212207dc787013201c420782bb133a03ec62b8a4f03ce1e5468689a1161503ee24c863d069e26948808d0f1bd20a1c07d85291a1a11b40dc81850e4e1d5486d8626934b30ec27986a70d2a343458089a182fa32a24cecc23186a309c518898f89e6079c83242bb95462af451082d305751e1e038898f0f0e20064008eca8f0f103c21c84610f0e315c7b48bd28f0f18f41a7878718762f04611849913623caa3c3c99d04b213cc6879101050e434c31387871a6a457c0ea9064933b309c5e3849920e214fc60b498f813201c44be8ab315462af4555849909e63cac54288018572200204cc5e3013125e62448438813302644bc8ab9020631447c48a4892f3178c038819f1d9602646188c5115722f4424c8103079612d204cc5e3131e067c4bc8ecb013238e4892883303ce281a4c8c793149d263e530809892f301c44b4c46f0871258e07f8902857738541b1409993b6178c5594071813201c4309861510fe0aec5d689a5142a026c43b817d03490aee15d809900e218445f887930c2a286215dca93013301c430986110c2a103c43f80990576270c4bc896d12d2267215dc6130c2218544b182bb02063e2408189ba92c72f0c5578991147902662078963131e1f04038861110fe271c4c7809912c6264604d8dda931f01c443f898f0c2626824c7c09912c601c430986110206263a4b1c07112c63e5430986151419258e3088615148102664c8887f00e21854207834f0c22184c4b189d90132275a53ec69f06620c724c8c40f00e2184c3088a850f822aca038c5e300e1) (ReplayFast.packedGroup 6 0x5f46548ad88f8308742fa90c5059a24b43e0895f0f4a251a3e0cac9183a289c20a87c1177e2f825a6c12305dd24b65db892d159314fc86445f5871e21a42fa4781845a0c822fac5e718650e3e10e8869169a0e3c8318ac8871f21a42fa838f146117d610e8869169a431410e88690bea1e04564ca0d149329243d28a268f0318f4564817d19c21e022fac5f518112d365a68b5716b61e945b74cf182022f2a670c3672159324e13185f111290e3e1c78aa2987f0efc2cb438f8f2630c210ec21d02fa1aec61b8869187e2b241c74c3f944e460c5184ac9a0c630cc8c18c1e871f2d6c8c18b56843b087400186bb186e2d9c62a9063148108760e890c50d7630dc434838f043a2b225b1c1170a1e130a564cca9071a2b245ad8b5716c62dba61cc5790ccd0e3e55d8a6713be0a8c10e838e986f184c3634c2d97e213c426e8b84984b06444c88d4c8ccb14ac33282de97a3079c5e1c2df0cc616525dfc1231b612b4e2bc85f694e7179c30e4a0395a6280c4c68a72975b0f244184b8382021ee25bbc85107c52d8e2bc82c309360c02577ca9d1206296c51e90be927f2bbc5bb84e9122d247649f8b8309c624725afc2cd16bb06441b14b598e1e0bba5aac32905dd2d2619f8da6967f44143b1493f89be13e449f4aef89ca13fc49740cb859a42cc01b80cb070a2292573c05903652b3e24d853f217d29d63108c3c94a72f0453a8c228007179400149f994a6396c5434003800627e46228c010ac213746104ab188f210da557d06318852aa605881b294eb126483649f98006219435649b187a61692436c86d14ea2aa42788a9090db21b443fcb3f09fa29a2436ca6d09ee2a2a435cadd09ee2b3a434c5cb10fd219e06484908fef27641af40638fee324c4fd893900c62f7a432c7f71926378460047f78fee26c462247f797ae2fa42758b7882873cf47e18e451ff63bf480e828905fe053406b81428c231a9c2eac6950d222c0a280d193063500a62c181f30b49000e0018029059a431409182ef067a0742014c5010c2200a45558a3d0ab9000e280861107ba0f541eb85d5059a048c1cd82f303ee27e4001886510da21ac4348415168a219a308c49d0fee064429d84790c21175628083d70baa124a516c11721fe06ca2eac02915562a042ea8a2c95032a0427e84e515352a0653a84e714d529fe24d90be94c315f431085f68f971f2c26045018bca140251ecaa30a7e2a72280ca3d0246045c0148abd14c22aac28084e711f528f6264851b0bc6131c3428a3d0992136c01485a105e629863568abc947b1a2c35d86c503821b4a516ce3515792886049836093f7140427384fd123127e64ec803713d306341b149db93b613bc2818b8293b72474275893e93b30b6416d8036939f273c35349d79d26117a4e7c6930d2a2b9a014c029137712743fb8191132314ec4b6c4790aa518461eb8559875a10da014c96d005215645c785d79812156e27285608ab315642ad83d7077e175c29f849b09ca41c45ba455b974e139460e4559877e15642ad85d7935a0f5c5db4029937600a42eb8c35181201c42fac94f09d215822ebc5d709b6132408b85f509b6130424a8611128e13fc5c646118a7e13a4838892c8beb3074274895e8baf18442ac855b176e10546108c1f0bea175c60c46118d7618445e98c63082a2d1461040298052185c22f89910ac1270e2f28c349377222c35649ad882a110a445c4e709fa2e322acc88b0ab1264626d84c109921a140d7836292e3136c264496d8f3e311435d8611188631042eb8c3d12d7188431f46118c221b1a3cfc627181d06a624a84c0805300a423c855080530b7401441a38d16185c41c402992d61fdc0d18029081e25b401481a312d606a43fb840f0f3e2d1461a8e5b15e51e7e3fb8029081e307c2fa879f08760ee41d684c701ea1ee4576479f8c2e0f5c3cf85a503c61e542ec8b0283531fdc20781a912db175c4b685f518562d1460c496d9bce30ca0d4cdc30d161aec20786d30d8a185c21d83b9075a3ca40d48c650bea31724b5c029034625ac6e1840f12da175c62185f5187925b662287d315ed25ae3fb85e50d161aec36986c50c2e10ec1dc83ad03523112038c50f00e1223e25686ac8347310444781a3185922561518640911f21fc68a47eb83ce36ca0d1cd150fee127429b817d111e22544b583bf12da068c3f5496d92da3abc4e1496b9a2a127426380f5112a223c29b817d12d6068c5238f89189d25ae68a87f7139d225668a87f7112a0efc1eb8bd1149237344e748959a2a127426084db111e15842f28c3e911f345424e888f03520efc6288eaf1491223e68a840f111e22541df844317a1225668a849d0351223e24e83d70351222e29f8c1c90bf0eb421d4835945a30944c68aee8f3f0eec74947878f3e1322313c6930d51026e02a80ac805300a43c3809a80e3045c264402980e21a3404d86cd093a14dc7a587f70d7632dc014409b8bce026a0d1c1a301ea03f46bc850f12bd026e04d8627188120ae4c68b049053139c27e8b868fd7313c393ceaf148d189e6318ef1174d026e2f3809b0f0e026c31389688c63079c31846278c4e1c9c554809b1542103c5a28a9a8f97131c08b851a8e87079c52745898d421624343472780e2184c313868d0e4e3b844c846278e861f2c2f1862715651d0e3e5809b081e)) (q (ReplayFast.packedGroup 6 0xc35d85ad05821a140c8853b08aa44f2171c2d3059a0b8a180c49910910b8e54c84971091094e00182d3059a0b0445282e304a60c0440488fe84a715e455184511436094c4f2445183ce336c0f3879515990b8e33886c90d7616b416682db0cf20b0434281911a9a14ec2288455036603d40e1856521361ad412382e31066281a171c869079229dc0f382e291ff12642bc8831079227f456489e0860312642bc8bad14d60c0452848f18c42357a452c2cd169a2862434d0b71f51212625783c914051d5660d8f2d179d17d63aa879f18022d742fa880117a51e7e00186bb14e616b23aac79f0ea920a60e280028eab308460084970eaa2eaa3cfc003038a1e7c4148bfb10620f245d348298d7630dc3cf884910522eb45d4484990520d8c0be8833140e20cc24c8b47096214b407a8c9303c6079c1798a7690531aec61b8bff06c605f450c8b5317c2126c2968c9303c6079c549834105d91e7e00181c50d7630dc3cf8dc106ce2d745ad8a31215a30ca3cfcb5d186215e45ae879f125a20a424b8c08905312c407a8db115451e7e5ae8be48d570f245b946319b662daa2fac869180d008e2bc8022871f12644c7421d8c4229fa07dc48301a1000e07d80031876087407d80030d56305a15dc12316a9087600180fb043a315a07dc2bb05820b342fa80fb154e273451a40fb8bea0aec34280fb0f3e0e3c26d84c30982045c1df863110fe23c428189fe8c6303ec15d8685071e136c26181170f3e17d416688ff0a0629b21c7c79f0bea0aec16989ce81f718c452988a50bea0aec16989ed071e28444f38a290d2a126407d438f94920e3a318c8a50af217d415d82d3059a0b0452a8a8b0d2a27b48428a9e8beb0aec342821d0c6227e42fa84db0986045c414895d09fe2e922fac2bb0c6226ec2fa82d30582212416f45f5937618c410e8a4713f20aec34285f4937718c415d82cd043a26ec55b49f98c620aec16982cd114a27e42798a15951e2b844c68a1493f30aec16988a50c6227be8348b0693770b4c52c487f83ce435a404c2c1139918c6404879f0af20aec16982c10d0a21fc31889ef09ce13f44fe487f8f3e0aec16982cd043a2a045a7480990121e7c15d82d30f2626ec4f748098f3e0aec16982cd043a21fc40489f893db2b7415d479f843a1e7c2bc82bb05a62bbc4f68a250d362b7478b8a2e95df1e7c452857905760b0434286308f3f0aec1668bc085772bbc15d879e8adb161c2b64425884a1322577c21d05763112529c6ad114916262c480368197130c24f80ca83530efc0d447a787a2131a15dc7a7057620a457747a785762bbc27e84e714a62d7c4fe84db03ce0b9486b80f50f4d2bbe35682ba94a7294c5df821d1501294e15d8bbf1aa51b5636786d49377139c2798a0e8beb079c17282df01ea198c61f84c6857726ec10e85f5057621840be8a5295b32af45778a4e8beb08744dd85f502fa0874529d18318411e9e1df84c88beb2b641b242bb937608745df8bc10576147c52987a703ce289424d85f494a719842bc8a5318351e9e28f87950f4d2f0610e8abc9377229410e89bb18692efe5ac8b5e819707c40ff832901952d660918b58977307c40ff803696c70d8c0d582ee93df41a44f74b5f914a2d746f58b5e90132d3c834880913dd2d7e5f2836302fa460c5f04b4d8f262a4a452c21d0006229462b4aef931a2c2a452c21d114a293a56ec6851849229610e8c63043a2294567c7931579229610e8c45043a2b3c4528b5f186a0b3456e833905dd229610e8ad911492b7607a8115116e258256cc367071a2dc2567c21d180120ae4158ab6955f1d9437a4a7fa24a190412d8ad294eb07fc1794a538bea15e48c18c2e8beb2b242fa4a4983ce435c25682e492bf1e4c50748699e5a2ee23f0c61310711e9e57585f5a3062bc2209c32d16990876209821d000630ea209c21d0826310221ec43d0e9e1512209c21d0826370c3d38413043a0b34862833d05de03d40918c0f12a61fa45f5441390d208742fa841305a6308c6078bc1093610543f04413843a104c3d345f5843a104c43487a705a61aec61b8b61184628e460785f509361f8615d852c8f4f28e457b898d155517d65558c4303ce324a209c2cd177e087443482cd08260aec5298bea8827087451c821d0d7630dc5578b60871f263456e434994ea310a10ec21d1b86000c1c7841310d2305c6138c5115662c0424d853f05861f8462690bf0d3a25643d3834917e10e3e1c7821d1b8621a452485f514fe30c460e8b07159e257a53fc57914fe2b6424d8ac90f2627ba56cca27131a2bb253fca31131a2bca524cdc3149230c460e8bfb0a7e1e9a524c579149224b40e08a7f09323d6c4a3890715930b0c1804a7f97c22b9453f893a949315e4496853f0f26289a496cc0915e62f94129c2c30d36094a1c7c21d1b860e3c54e88691546126c0e08aee871f0874166833d1ade0bbc0c880f502460e3c6048dbd17c9104e10e8dc30006431419e8d6f125a06442a78c27182e2c042098958925b39540a287c185b60d8a2fac3490cee2d8a1c7c21d059a431419e8d6f05de05f407a812323062f8445b8946843b21a4001821d071e309c5e38c510f4a305a1c7c21d071e1f0449685f4941b0f245d9492d925a292450685e718c1283620a8b450f262a72496ca85176e28340f391830f2a) (q (ReplayFast.packedGroup 6 0x32be0c091829927078c6d94c619f7e13547e24c3f8d0619d41904c2f9c4a16c47204c258c32188c2d246ff8c1e18021abc1d306ae1bfa315c6090c55301e0558ce887b7186c1ed4bdb8c2e355238cc0d50e31055e0708156866f1a7c364833716bd1cb6069872c8823023c2084bd580ce4522595c28316552f1e2d890fd228608525e0c079000a02125dfc68d175b14646c84b6b809e41e25afc5110d690f8602e83e096bb0b441774b5b8a1a130a5acc0ff09612d5614980d0969f3bf4722814d1e791e467fd8f9f1d821e447e14b4d8122025422f413f827e0c825a4c093018e32ac5104aef8b0607cc10d82d503c10c7e3418675063d2b8610d81e095bb13dc56cc4e1171917362e6868692870f744a14acf893a128486f4acd80ba04b2084c18f021206ca528ca5116e12b261658f0e8e0336dc380496992d201d255bc3f318412a9e1ea849f098d18ae31586008fbb3f6c3ee8f8a95433f947fd825d1d81259e4b38fdd1d6609847c64a6d812a29b254fca9f1fc23afc12f8f98953f2a7c12d82611d6d2a7e753825d1f212a663808db700e92a3e08a81d0901b063c4064a8b8aa614e2543c2930c0120c64188c3495030b341774a7381d20512536c3ad006d29ae06d813894d3366c03a4a59877210d252ac4c7099219dc34284a120ce14340ec8a53a3260c8231dc2990c7528965128a4e94a32d041b48b0a949312940c78a49156214ea524c5350a6e10dc0c781dc91ff23fc7814a378d4227b434349fb875628524edc9fb13b528d68028fa704b63fba517c321145303b43434a2598c609445a04a1b821e00da50ac2cf05a200da4a1c3d5128527b616a89ec916b016445a4a03940a28dc2788a1693f328e4518853f144d27b616b8036939b11cc24549438246200c17982cf006d24fe09182f4926f32bc54384e514d1248e72283051d81246608a82f491ff23fc7a2490f86d2243a47fc14d1ca113d627a893e90ef253c29f8946906b1a7c414482b81ca039c343482985ae0c72406c4a50a6d1c9e32a86a8882715fc307860108261c9c0c883610fab0a6465547278e4e17d630780ab03fa09d2209c57f0c1e180430280950d16104c2fa87270d16104c2bf860f0c0a180423d87d509211c9e2bf860f0c0a180423d8ce7086917d60c8887706c236a464144138c1e1adc84042538826094c27c84df128d104e5f0893b09da2e0215dc83509c213ec49e4253971a138c49440cb9052094c15d892304a6136c06582bb0bea0b4c20988ff18362e9455b84ed12ba045c26483bf0e4d104e20988250f273aec60d42bb84a6032c2fa880d05761e4c415480d84a6136c065880d11fe293a3c9c7931231203640680cb159e2734129480d8bea032c15dc2d3057517d612980030bea203463181c3126d17d612980cb0bea250c4f68a1909c2289a4f6c9e709c2292454e49e78c4e2f824a1c2530196250c52789cd89b623fa4a1c0cb04a620344e64937926e138427d8942939b2b3c2fac82511f217d241ac93109de2f52406c25309b623fc065479f901a1e7a2fac4db000617d441286aa8beb1b2471840cb84a617d4065882ba1b2281a065c25309b617d441a80cb1056248e5d384eb183920ae26d882b022e380c264491994ee13ac54e48358bea094c48c8003038620d248cc5f504a60b345a488f991f2246427b8503125d246647c8b8109f6246247cc4e109d62e02415c8f910562e1c281894290572734281882a91f313ac27789230f2623e24e6cacb131a29aa41ac835131f263c27084fb11dd263e50784ef11d920d641a88fa926f2f6c277893691f7189c3e98ada906b138427d894310571e4c47d48099bea2dec2758bda8beb17d441a8809105523d622686c4906b094c26d898f106a23d433b86791376130a47ac00309b61b2435a8a27140e13b41a588f4906b263c12980031432070c41a498f80061aec2d685f504a6136c4e689e7131e26ec26483bf1d5e2ae24f3c4db00061aec2d6898f0af2136c4dd8d390991273600185f504a627344f381c31019279e4e6879314ee137c54e49cd969a2852406c80d1286137c49145f584a617d41668003038626ec17783410d571aac212c743084920d641a88ef09be23aa41ac4f909c627f2406c4f909c62e1a3cfcbdb126e13b45bd474389f2138c5c646ab97be24e42768b7e884b249c26f894484a7000c0e286ad0d56094c3468003106a109436687e10e861a1416c82d30986130408b8121077e179c106834d1f3e20343cf8ea5206a21a44e68a4703ce2ada4e6c415154221fc5174869832214ea3a1c253106a1aac4348c63157a15e43a189bb1399279624f805f07c521a62f384248933098418244258932318c12984990d5620d455e8743084a1aac24c8868939f19dc26049cd987e13224ddc1ab06c5126641a825300061aec2d6861d0932263e3428457098124b629d855491ff000c452c6c9106d126600182530d7616b441a861d09320d8a434c0f5157a1d0c1724849852a093241ac2530006142c3558c630006142c404482b9056291a404cacf149d12660d584988f3f282c0f38a828d5717d412940cb859a048c17982ef13d2032a2fac2cd16b1126622b84c888a30a441c242538d5a094a180cbb905d90b8e1e586aa84a717d412982d3059a2b62129c79f04a60b4c1668a1505c61144180883488a3) (ReplayFast.packedGroup 6 0x5947368fa91b9e01940748e69007e0a5473a8e6f06aa415c06c846b050a067c1148389198e39ca114d0570b5608a211ad0570b6222b411f4165806608d482b854700d203a4734808b045e45a401f80cf00660fec73c85b107ee1e1417b81648a8f00fc06780e91cd203b4075822f0066009401580b9037206dc73f8e7519063ea414a8e811b9e39b42a38e791106101c7f08e77139a112c4964547994e32942dc403f807e39d46348e72861f06dc11780d90066075c1aa8fcd1d5a062c23187310a3e39ec69a8d830bd6095a184c8751cf100fe01f8283804a00ac68f403f81d239a40db803f1cda0364012802b1d020a0c068847108e611bc73c8e7f1cf6149418484cb1cfa0c3c3b9877b1cdd0c3e2398e7f08de39ec29280bd0e4a1d3c0c38547033e155c4444309a1fa40f42a442839d020c2401f8e6d00660a0c2d883ff1cf10c2674085a7050703a473481b7007e39b41178e6f1f9a00cc11ac46b0e6639e201fc30f01da03ac0188ca7194a089401f8e790b921744343403f81da03ac018822501d239a41178309046a373c7f9803f037211cc73f403f994a329c2e382351b9e3a04235806b01160a0c01f90ec861300ac45842838296051a117c2790b9a3a040188283045e16fc112422f850608bc738827f0611173680482828b8f171c2e642839cda0a0c7374fdf9fbe464a10bc28b09aa16c410b50718526347a834c16316d13afe17f813b1d7d419688187ae8c9b1934248505781ae4152184c3091ce941567d48dcea07b1d3c3b3503788d6119c73c87211cf53fce06b8ff2a0130a047f9422f845e39ca01fc03f04513fce1198e70846b08d47394fe39ce228a61238e72908309e414782911cda39d40eb82ff042f085c88988408ed303ac514437f86fe39ca114ce73045239aa11fc23f1cd500463b38769214a440c09c801101093f8620485631cf93f7e0b08e729fbb058c8c94fdb80220842187c30f1ce50c261848e729f9f1c8473c4fcd811a41523feccdf1cfd000610a8785225e00043fe43f78b6211ac8b286e707ee005400c4559889615623bcc25b0ef108fe11f8e729f6f39b40b4c2371ce505960a38e7302ca05a46e784091cf93ece00c8e789f53092c73945bb8b620e9423583f88b6f16ec2db4f1385da432c02d81289d13185415c82c696732db459c83691605244e5808b6706d22cd2487c907121e244a742ce8504be096c7444e859d0a09747894a6596a2264c0818a64989723a449d476d8eda312a7ccc055025d3bd602e812e92fb016477a48e991d2258c4be4f91878e37322a8c551151603425abcae516420da45a94b2996522bb41b48b569f1f2ee41784f8d803e00d41f24ed98afa3b6277bc12307353b9e08a839a9c570cac6ac47cf8c2e0f5c5a641ed8f9e42cc001868303da1f0a545c0c9012a024c5454e1984a22b4a70bc0910d8209d26f1c25f04ba3b9a6ecc60f0ffd1e76422879c992f325c3014dd7829a3bda6eacdd71bc6375412d8dd89bc7097412f8e189ba7025404986770a751f0e06480c7012a1f0a6b7cdd30a4a378a422c0931add062626c81891089375e6eb8e1704c238aa363c6150d8d188e1eb862317b53e2e01984a31f0b065429d41938afe00cc16d86ff18f60d8c23d819308693dae04a8c7a99eb18641ee8cf49ed302bc13a4f678b0607d45ed42c783f209c207cc2c701f20b827adc68b0cda19a434485e90466174a7abc2990c01148e8c38522855b46a415646638cc60b7a7a5d1210eed205640a85929e9301fc269c4d31a713cb6227846f09193ca611983a09e4f074c790c27d01093c5e2ab848e9a1711646854f03837629aa56ec6890d1a308456e8be09c5b38b46d58d870812092c6464e2d880a102c6c4824b1921280e344868d10c921b634786890d1a21b43458a0303ce38b45f74ef58d161a344594d15934e04044bd49538096345243bc87712a53bc619c86d49a270d1c6894ee986d244c41c549c9853a2722131c25104c53b8e1908a2f23252e8600f8ba09dc3035c8d34edf87ae13025aac48116a93b3e24084791a053816032806700d63812013c035005a009c00f87f6935714342644637809a02c2315c05d098115ee35d89ab06c50f0e240863683db1614315400784c20054003873122121b9438c81ed0af60f0c2c94ecb8652333275fc2890429220e23588829d7b11c42004637853218da75dc02f07c5027601d809c9d6f037c09c4eb381be061a753c51f032d3a962d18de69d2700ec03d4e8f8d2a1a4c565455988de156272ac01d1ca9396e019801d0c1a182c1f145ab83aa096c2d54e5580660f8a71cc08d04f6096c8784e3584f60ab23c5c0e92325003e00780150f1538ce1d68ab09a0b182c6824e158c2a09c2705c42d0a7537d62a58df388de14d26f5c11d05e9379e02f820c9bc3285401b810b05dd3776353865b0b29376e09190ca9b6f1a0429b853b07762ac2564c47908691df63478ac88a8b15140c391290ef936c635b860d026136a61008d5e9b370c9c8654d5f864e33326aac05f14d9354e04991509a9b06f42668a6a9a7b11a44494d3988c60ea41fa470d807a1c32695c3990d892cee0de8b3a9a2b0e9420284ad0799341e237844f015e008421a4d058afe180267fcfc305fe4072679c5fd086d33a61b5838a99cf161437f4ce186660c6a66dc40f0bfd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95e165832b02320bc2122c1f91d9508fe30d8276846b0b2c6af8327226a0e82117c0330042049a114c229134603f4544422981fe04044ba421788de113c21c40c5812a0312108c6c10741081629f8c1e83af2d3c0eb8edb02a637fa0ebc151029e37b20cec6d50bd1066e2c2857f0bd1062e3658f2914f9062630a861b0919060e35d910b070505fe30c85a482f3037c59641738c1e18120b4c42d19850596102812505e5050636080ad08bd04f605383d908bd030e35d8d1880fb114c42f401581b60bfc1ab400f874e4252006c06f0c7211ec30240058aca05ca000c00f000239e4061807d1cf63a040008e7908e204f473785f102d239b40eb800d1fc609f40028ead0e621ce469a91c30eae095c312834f0c7a123421f841f0a3e060c00a413d801a3f8c0b48e6d04fa415c09e8fcd1cdd04f60008e790187169c75e407d80023f3a006d03702790006002800101863f7c006400182d239b40a08fa91b9e3f8c13e800120ae01f42048e7d000a3f7473381bd0ff900060b48e6d02823f8c13e8fa91b9e415c002800d0292464c17b814b000105062d8813c801b003409ec00f1d0100367d48dcf1fc605a47368e6704fa415c441846b001a102426a87fd1cf903be323864481b3112c246403f8afe1692007ca291ce239cc0408e7d20ae192423a800f1cde1ba445780d91cda0a5c01f40818c9211d42d4400f9f52373c23a800509b603bc007808081df102c2048e771cf216f483e40d9800a44bc756873b0b4e0bdc0a08e6705fe39d414c83950c6a17ac595403f8b7e08b431a8e6f1cd617ac78540258c1e09da00ad0df1cd1003e0a59193215500161088e79000a39a4007846908c639fc73d80118a6241ea007c00f1cfe004401280151cda084473c80ef007e059474085b11cde3ab439c876b21fa16ec73d90771ced00fe0678025002a39b40078e7f042239e401f8e6701b202e482b8e7104520a4c09e8e811cde1c6c2d8906482cb009400a8e6d007e399c11780d9053239d473781bb05fe3302077c025002a39b40078e7f000a39a401f8e67045e03642988e7b011e03bc0b28e81053239d40dd82b482cb0014734800f1cfe14c473d851f004a005473682111cf216c421085f11cdd03be0678025001e39fc01f8e6701b202e482b8e7104520a4c09e8e811cde1c548e180ee804b084473c803f1cce133c73e800f1cfe0094015819b019e0912062c47901a100560078e7f002a39bc14b8e81011a08bc1478e7120ae00fc7338067052a39d40dd8709018a441c077c0051cd2084473c851f0a621dec73d4015801e39fc008c0250056066a007cfb7001e39c41088e79002a3a042d880ef007e399c008830905ee0bfc1bf8e7481df084473c803f1cce03641488e6f1cea0bfc0ce8b3a80230054740800f1ce2001473482111cf200fc73380d9069e063400882911cea0bfc4218353167500460078e71042239e400a8e810b6200fc73381bd09aa0014734822f004a0c2417f8d531cea39cc73d839309b207240a58010802b003c73882930505003e0079054801b16c4006400fa0ae003c0468e6e801f00fc733822f037a39cc1088e7909aa001473480ef01b237140bf814b21560bdc17f86b31cea0e54387834c801b003400783f8800b00ac0028e71002a00940b24005800a3a04012802b05260596068800508ea3a0200ad057000a3a040b48e6d007e399c0da82111cf208bc06c80cf053239d473782ff06aa0594142818b08d2147c2aa8e7e800b05a4736803f1cce06d41088e79045e16c42358005002a39c482b83f705fe08fc73a4015800a033c1088e7902d239b42d8803f1cce06d406c82911cde39d40eb884106aa0bfc10b84cf0dda39fc73e8731225205e40c54005842239e40b48e6d0b6200fc73380d9004a00ac187800520ae0c240688e7105fe11cc2378e751ce639fc73d8393163a0622002c2111cf211ac0b48e6d0b6200fc73381b50116019c1178cf70e12440c3b583f707fa39c411a80191b9e005400283f9026a43b21fec03f1cce05a47368e73042239e423581b5045e022c0338cf7220616c411d88871cd50fde1088e7908d600fc73381b5045e022c0b48e6d0b621e12187c2111cf205a473685b105ee0c261088e79007e399c06c802500560344239846f1cfe232c73d4285842239e401f8e67011606d406c822f02fe133c73e84d51cfe2f540a5806719ee084c8c69129195a0dc40cf8389082d08fe1488e711cde415c7e64229807e399c012802b193e39d46bb82ff1cd908462388c86833b444c3d741658e461b9c0eb80eb85fe084201fc03302ca3a0407583091ce6058401f81651d020a5c736819d1cde1cec17b8146833b00fc0b28e81052e39b403480e91cd20a6473a8e6f06aa075c1498e7120ae151c067808b045e036401987310dce34d4894916904ae062c23185eb045103ae01f81651d020a5c7368e6f03ae0a4c7389057053239d406780e91cd203b4075822f194e32942d385c51cf20c3c0ce808482cb00fc0b28e71051e39bc736823f0e620a142d38eac850b08fc398803f02ca39c41478e6d1cde075c7d9803f019e0ff211fc0e91cd200fc0b28e71052239d47378355051e39b40eb8547019e08bc06c80331a6a44a412b818b0bd617c4114c51f1b0639ea0b2c2291cf20594736803f019e00cc11084028453) (ReplayFast.packedGroup 6 0x3a6e86f81b29a4f14fc2ae4d1f8a3613224f2c1231a4e13244f284c296771a043428b3a96ef2ddc43745a98b520bca437c86f1a3d35364378d4c99ef21bc67b44a590de12925eac86f17a9238643788e0945321bc5144c8790de321a195c86f0655105e4378416850b21bc142439390de0e4a062c86f018915b6437856c8b1321bc2c443f790de0fda74bc86f22a535564378d549d2721bc83849f190de27c251bc86f146d34c64378d308aa321bc2a842f990de0be23fbc86f0fed354e4378d529bc321bc6f04b5590de2d52536c86f14d929564378a54942b21bc50a494390de250a07dc86f01f527b643789ec977321bc5dc49d990de276245ec86f1179320e4378c8281a321bc068403790de00da746c86f20cd24561e589149d0f1b5c37f4e858efa17340654e818d1e0a3a73fc61b026139f634787ac9cf716143004e7989f62d6273bc68f20dd272630d80ab04e919064e48640911f223c6f44e758d1217a20d2c1a502e539ce24085529ce32dfc1718b9c8daf21bc36b4bc782160c06437830089d313a45e34cd18c1e1b1209bc1ab039103060698cd1234e030409b4e6f87a2130250dc86f023e286a736c86f0c1e08ac83886028ed31da48c948f18afa23c2441c28b11050f361d283cc9cd70e5c18d4e698c2e1bb2733c60d0dd9195632a86a6943b28741774e578d9e34626e7c1231b9d349e0918a1d1a4d37b614780029bc7048c2634dd59baa2a7c0a885c49baf147c21a4dcf9a4e1a142634dcd8c3234626cfc123099134166828f46847f02ac11f4d8f89aa3cc26c2c0b900f533fe67f8f3c9ac7048c573c4c70d0a0bba56bc5770792164a565c69d0d69278e6828f44938b0174573498186c60d8434182d30fea1bfa222cd9f1ac636146c782d109b614342228bb90ac23bb2222c3450bc2367c34287a703823614287898113c62f1451f89c5088a37324f1cd850a1e358c6cf86850f4e078c4f1917117a5278e6c2850f175526061a285e11b3e1a143d381c12196373c349869515d22b2c56b89e31f2226026e7d0e51b09363e08e833b21961e726c2c11d1b3e287634284c293ff287427589fe9b0708b47584d77819e0e1a6a6c09301a128f651e8aaa84b7096c751452f8a5e11e452c4cf7812633dc1bf4d3d908a0e0a69ac6931d35347e83384c69a2b133c266900e9a0b341426a84cd2089341682384cf209933de35c8687094b1294251803699cb05cc23d86fe998f183c660c58d0c011c266eb8e3c8277053438440eb83760bfc09d80ea996f133443a488381a6220a653c53f1719329639085d2993f378c0004c87870227641b14c698da20e82625c05701592e4e853887489d3276c5c984e9124d28462e48a1097af0ca48654bd58d0a127c2508bb91a4d2f1e4ed8945171613fc6064b79899613347a14b638156186c4eb4b4f83fa05fa570c58d15c12cee2d585d2965b3b7c3408bda9657139424d853f21992c7606a8dc495231c648ab89c09513006c75d4a5d88f610d2498cdef02a23b72474c8e9189626a407e8a92920300cc010812e91fb017c2d188b291ef022c2928465087923860f781fb006d08a61148931020623f207fc0ff11c223da07fc0fd01fe2972473c8e71a2a03fc07e8a9091cf24e44738103120126260dd8ebe8fcb0b143f248e19512262408088e09513040c07e890894fb08cc1374a6183a6001c0754297844a0a5c6824a498d1a32da517c69b161528a6086811b006d0a360df828c9087173442140eb851203aa4fdc4291f1522c601888b08197164406548c588c6231242fc66d10bd1e16365878483db07140f649f381a63a4a4d1c15f03a125d60a78d4c9267132c69e492d83620d5248ec1ab06fd23e616c81e0919b0b5c51748cb85162f1a458c01d149122b61668b62911300744f946ab91f21aaa43ac1b51d6d09768a786e71fb6339204ec25d01390dd602c83ad08a60f8a06cc46f01b10a3614683748fbf19dc3ef485f8cea1a0c33d830e8c4b1b2c312465b8d4e196c410484f8c2a3462421c77d00051ea634587a89083142c26147a3a3260cdc0a446db8f461b6c26147fd8a1a34923d7c2231d191e1634e8d848efb186c41c477b8d163a5a3b9c49716b11d5e30d8d188e9f1a346ad473b8c320adc78e47259fd23b1412e8ffe8e473174632862118c51c3e30b842907a6117a384c08900ca034c783464d88ea1932003c1d300d2098402280890e62001c88486e50db20fa407c81ea86570cac6f0811921951bb6368912289eb13d448e8b79126613b45eb46d5811a23322e2c5c51d0a3a1a0aac13502a919161268635852a0892196c32d1999189619e85d185da19e435a45cd8c1a20e201fc60b007d172650384f109ca283a039c07313f5003e233800e8b8f017472b83e48b8b025c7428f1104c23c8a2ddc09704ba1f722d5c3b707f516a600f80310251162608f810f0ad9155602e83188a930cec17640bd8ec61bac1fa80bd00f5151e1b48b4689b30374386442188ca428220fc25114c1105e19f811d09861a1424f84a11f1d100e0c984131de50ff61a08da087ef0b2c3be8588872734c4103817e86ff038c0cb435580aa02ba0aac0fd02a90d4e19690ca861f0edc1ff43098d9a0a3a178c60504ea11ec427417182e22daa15ac33f12310a4e3078274851f1adc6c74285942a0bca141c3d9098d)) (q (ReplayFast.packedGroup 6 0x46419d81f9047a02b439285c889e318945c884f109ca2f825c8cd6109262dee22b8130855b0cec3128d8b0cf20bbc0b5811917520cec0a582ad03f208f411680ad05150ab627884e517b90a2e81d8e451ff63f0c760828b01ae0ab465e4205840a30ca142c28515712dbe17682ef00b6424a57ec72315f91e4e8678bf8850b2dbc3c9844516f60a125c3cba51be22fe25bdc445038e0ff61fe8b8716f613745c843fd87fa33f426f8c0a87fb333c5f3428587fa35f45fc8c1b092e071c2498617095e12c41df80f5050935f61fe8c4f17f22e9469ecd4918350ff669e83fc9ac3409c1218ebd10ab3914203902e87fb0cec6c5867905de0464312814b07fa08f41168243015a3fec7e18e451d8221547f24d3d8a2234c6365833b02de0d0c1a982f5047a0e844c3cd7709211e4e5b78d310f26136c19e86cb0d6a1e7c33989869a632dbc1f88c6296bb1a7c1658d5f0d960cf411a822d06150fc61f88e98964b2d7417a4b0d856e2c340fc8b251935328e1e4869d895e19842c943f18d960cf42b786251b261ad433c869d05de261c1f88ba6930f0cf436586b50cf20bbc33b8625218e130408991230b461e7453a81f1130e0f4430e43f180b604a401983ff205e179412183e507e1038619e8d5f1b360b2c34f8c1101c21e02553c6230f9e0f5c30b8aa713ae015c4378f6701592f6e60b84ef12b1235e4ab88f112a9063e0c780368fa302bc651410d8f9e188c5ed810d023634c2142c2011afa3582103c2850fa2081c46b82ed023234f2273c7d309cd17562ea86a889cf139c3564ddd8b26198425a49b18c460f5c7b3820910dd0f6e0488274850b081c30d82f3050a1a0c4d84285840e1f4417982850d060f6a6b0c33f1ac1199e19f86670cfe36826b4c7cf1ece3d1476f46678d1e18542f081f905721eb408c80af04ed06a62bc85930352199a6adc3d71ad505963e8820702ca35a455383dd14290dfe1bf83629a7b0f4c50a48e58d2a0bba270c8e309c2239269ac62317b6344e09081111a612bf6037903a95f714746c84af98d1e356a401cf071bc50e4e4518e8c84170804105416590060e4c0bf868302c92ba657e8af915f623c45744cf787fe0ed426046958d0a1a52435c2cd10d528be35d8dec92871a4c517409d81a60272105c9431dee082a458c6b71ccd1e9e3658d12866300cc45842f1893e1e9a0c5c2f10c0101a6198818a802b01a400a435780d20d5a396c03b0e5930461658f128a8b06e42a245bb853a16ea26cc15309b128863078f688e1b054c38643938fa20e4a3fbca210fed23c634b88f087e30fc4722444586723f842224b5d80ba326a591c66b16ba051253ac2b7164629d24a1cef7128513ee60884e109f6242a608c90909de2c623a7c6150e9d2f56123823e964b01540278a7d049929d615b8b0d067207e449f812514ea02bc53e4b2383f2173a563c68505ce2c8a53ac1f920f20932036c06d010924ae1e483c7125504fe09f82451fe504fe2ec813e8cbf1a1c42884bd07c115565ea87a71435105e0538060830b1a3c2aa8a75063104fe20b86a10596088c194831d06ce2c9409f8d5f030a11140f189ff0cbd04fe16586a10652088c18e8321027e1cbc715916b02b2093209fc3290d42088c165831d027e15b60638d3c827f0ca486581f105961a84111831d030604fc12b88250d1e0b5c5dc856d19ee0ed41b190d50ba527fe4ff8ac6964b105c16586a10652088c185831c882f3a3c5928d351bba105c2228c109bbb430c608c6a713ff13ac27b8be0882f34d435384eb09ee27fc454841717c12c9674786ad09d6140c4a34a1f823a432a32fcddd0d4e197c3498b25143e0d646084b4383fe017417a4b238f4e1a524ffcb4320be13ac27e8e6313fe1c1c591498787ee2ee417a4695859e0fdc1418a148cbb1a9c32e8695120e2b9473c8986978f0cfc50a8bc6a07b0ce434284a1093e0c027f9cd350d512c865fd8b2116a61c1c50c4bc79bc200c4180420b8246373c263820b1fe52b6e0a2866b0942130a435c33f178e2a02279c1ff21e9139e43584f309ce2b6a81bcf3502a238f2807c18d006d286e80481ff03e2286a804c2ed05ea047c50a4a1b9436285417745a9859e16a27f9c1f71d190ad610082b49fc70f5416783f69fc308046f545f784a212bc33085f69f9f12847e74fdf84023b2a7edc619210126960e289a49f9f080c0f980369f9b0dec18d40bb817601d27dbc53f1879121624280d09cfb1aec73e4fb3914621ba185c30b06413ea67468686817702ec3804f91830241b27c7c04f098d3e2e1be80d086170b2c185919301c20bba1fbc12507ed3d1e7a284c309820f445144f45893e3a3451483d9099118ae31584c29e63140c5c649ed93da0c720edc49d03b53c8e23885aa934b04ac77e43f7822600da16bc6a104460ccc09f868f04ae0fda09fc2d7027d076e34686b9134a076a0c2c379065e061212bc1ff04ad3c7616690b1067207fc1b18a811e23038c0944f0b886605ca783cef717a93bb60918ef717aa130a586c3390bc12b667478baa958f2b645c0462f8c5a18bc06845479dda2b1c776854716193bb658a836915a932966528d029dbb39544374ded909e1a346f644178a1a105a4b8c3bf01ea25c2222c11d08893a3e74786a89db73a342614ebf823a38aa75dc2af01a13ade6bc84c30942) (ReplayFast.packedGroup 6 0x17bc0708445040213cc3ce903d09820384222856f0a3517be0ec80e11b6217bc312850b092518d639089208bdf038422281f903fe07c40fb835d1d1a13041fbc50b03950e1e39090e7114107de2228b5c83b303841c383f70da207646af82ed05ea0d7433f82cf024a1bb411a81f707a23f8c352861c83ef07641fb80e105da1a140fb41d983b216fe77882bd0e0216a63478c6c83ef15bc26041d9870e03840ec805f0b7e0d740fb83870b7e0d7407083f703b2017c2d481f10d2a08d430e83ad0dda01d41cb87008b7f07642d180e103b20e1c1fb805f0b521b44718844509e50c2e111830a8b5312fc6cd82ef06ba19fc50a88550dda0f5430e41d981c20fdc1c385a90982076481e835d908a0d720ecc6d1098219dc35a849f0d0219f457382e902260494222868f1dc607640ee848d1cd213ca2d4c56f07ed13ce2f4822d061513a62498491089a11c41de43f787ee038214bc29709d107de0fb83d504690e1e070844514e908d650a823486871b2c565429793b61f9a070c33901c2235c12180e0851f02542158bc6842327c430340e181c21a3c108821d8d9e0a3a108c343052e0ce40708211043a357c2d48b25127200fc2f44221840217a210ec29721d2038410081ff03f2084427980b50926123423a85e906860ce436883a10402038414b81ff03e20e1c10e8211044223c45ae8635125216fc7128e411c9216c45d145bf8a9216fc0a88f391d16220c7a045bf9d8240bc441903a8a933f0c0a88f1a89e722c40e5438787be0f941d683278c1a162c30242218e42439c42f8606843b13cc19c856f04223af42f7821c84230d0c14b833901c21adc2c283270a921cbc12682210b7e39ec1c382108a9307e414b80e10b0a1adc19385d90bbe1aac28c833909e622c41ef848d08e208747478b9d132e2dfc50287bf16e513ce14b81ca86870ce414b80e1057a08f46af8b2505da0bd401f86790d06326c01083430bd243a431243438f3a08cc477429786720d0c6af8549059e0a5c36786a4852f13cc1a18d5f0f3a152450a82cf06721cbc070864d049a24e449282970bd12496110892501a235dc10849398d96177c322464d81c213cc1a185491abe1e7450a81c70c9924d639085bd0c0d249e1ef8a6d19850d0e07083430d9e3a02492c62f0442340c21780d09243439c303464d892619340664343838e0d0c10085e909e6038424987ff8c1a1ffc5e388098c5e03321a1c33906851e7e00686008f270a2c845800d0b160772145c6010c06025436b40e18516038419c88d68d4b0af42ee8644867701741f2428b85160144070c33b051603842f386ab0e2e1a3c327908286770a2c07085e70a310a2e19d828b048605ac17a428b8676038436782bd0bba0a2c6af82ed059e1912145c0e109e607e4056822d0bce071c2898865057a0cec0a583890c7a1924145465d9ff23fdc2038e2e8c23407c79f82ff1f890fc687383bc86932fe41e28bce850b20245c340e181c20a146af86110f3e0d2430880e10f3e0fc2308c1c7050a357c19c82f501ea03841fe816f0c4a1842142c38905ba03841008284869319746314327864e0d22308c9ef0f26306a142c9090509139e01980210251038607086a509ce1aac484813f1b521842485c61707a6231a273c0e11216071c19d8ccd09cd242e100890901c116be06b827d05521d242d786e717811c0e38180fb0c392426352813f0bd103861c480e091e32c8c1658b6e909b1a8442648ef9d261ccc2e9430b85961a8418e82cb0d420c2a476ca17106628fa2d5c3b703ba16aa1a4c68f069123ae5c78ca7172920065c08b9f16ea20045c743438bbe3af436581c709e60d0c24984910d6a032423786770ce619d45e38b7b0779191632283a086870d0c11e816f05e90d0e36583a102de0d0c1a9898691cb014483c812505e9235e85482f490ab12fc415c3d111c91f9e3f384ff09ca25123f3c95109da303234ad03d0982130c1e881130d2a0c023ccc1d3000e3c823c2c4571a3113c63cc8ba8840b081462143f7888a072a156c683077908d61fb82ee81c30ab412980e109e20ce40e580e10a321b4411a8afc8693366c60886a1105508d62ec834905961a8411a822306150d265918f3d092e0d245ef813515c5125e3f389388693125c09a8348892f20cc57f421d90aa409a070c5df092e1e1419e80e1164601bc3cc8f410f320cf42f28b0d1e3a087446b8135170a2c4470c89fc91af278453f8ad0843b2484475821d123d125e24b87848fcf20cc4ac44978bbe01bc2f2833d01c22c8c5868f1d0fce235c24b8833182d125e2f2849711da20cc5ac898291db179409a8f410c4220cc62648d791ae23ba3f3c33d1e3a177c0708b230fce2424478813511d924260378db91e811f9e78e87e691df2504477841f1215235e41988d691e32c6419e85df161a2f6420f8a0e84a32c6c1288a1291db23c456f47e792120cf42ef8b0d126a107c47647858f0a24944ca8b890fce2df23c2cbff0f0a17944198c128f0b274c5ff87e70bca20cc4ab44f19716265c5bf8773124d0ab60e382ac869320cc60a42ad855a0d245d585d9180220cc62b43498676144c4328afc855b0cec6988d8b0f0a19e403782ef02d60ab41a4903b1c922e542058409205641fc81942ad867634c43128d8b0cf20bbc3c2806f0ce60ab427887992076))) (q (q (ReplayFast.packedGroup 6 0x217c05a81f912ae1f44249428f924a249c5f740b5851e179c2f1828f11e21224070885f12ae23c432d82e315b20f7c05a8381064e3fcc1648a51124a3b1c3aa892505da3e9416088b71fd6097c4198a46864f23c4147868f06110b8e2ee828e85933fcc52882c8851f217c47880e112ae0b8c1478ff3064e1794100890b14a20bb45e382c111a6214c1ac880e864f217c47882e3051e196c070835b064e14442e881e30b2a1c945cb8b991626280420f8b9a8e4b2ba45b38c51166a1c1c5204595a24a16642ca8ba7079215dc5f9432781c23fcc3918a4f18ca22545b8428f8cb6255c14787bd064e2f1a1adc5df01c2217c171835b1fe623c452882c90cb63fcc5288ad90e4a078c8928d3d17f11c9617a82ed01ea0b044b488b686b7255c3ff42e390be03841c0895705c6179410082f505da042c34182cf104e3fcc52885d912690b8e42f88f112ae0b8c3cb86c90a22174435a81f106b61b243478d7f1ba61c9430e435b81c2244c58089c7166a0d6c613479785c6315c3e98b008eab078c3d0472592722f1a353c4b118010b8e17186a711e21c942e881e30f2d1c962f482e390be23c432d80e105c6177c7f98a5115b2249468d82f505da03d41608ddd116d1a9e42f88f10cb6136c28886a705c617a2353cad91fe6249441787548cb714344c342e390be1c944c385df15b21a9c0f1865b131e13dc17185988d4f038439285df15b2217c4c3895705ea0bb407a810b0d0a2484353898f09ee0b8c04cc0990969263e57287d3180123ee52884f711f51a9e1ef8ad907021a9c52889252081261e08e8a1c8e4b217c478851115b2143426d872503c6196e32d89250b311c9642f88f10a222b6428684db05ea03d435389250e4925a61e48ddc92af07fc87949518c7e1894628494591d613c4828490996422b923cbc5991b661e5a3aac75517f10b265998aff189e0b244844939806610cc2528f8486931f9c4fd802b1bc109468208fef069224944938250926b1c8c0378a251fe1249e1e283c9178924961e383c9176124867c2809508662f1a484cb3306b228fa45bc8b7142d209e01f860b14da1812353c65b0d4e209c5f8465b8cb6328c5d948f181c2073a3b9cc2118021dcc4ea488380de220a477d037203923b6031901c91cb090c17648d78d921ad2463c6ab1fe6294480e48bba0963fbc2f8904e916f2fe41ac8b1e91633fcc52848a18d6e27da444ca5111071c8c81045d18d92174242fc0e1039121564448144907739442039044905744946d98c588963026425848098d061a5450a47e793f62a2c01b47a1a24a16643d08db307962fca3dfc397049916ae2d58a4e8f3b06f47bd4725896e3002384c1d712091c060588e9a8bef153c2fb46558a9e19542fb46ed8d6e01bc11e800883bb162c14581dd0c711a9611685008d2b10ac66145ef8a9e17ba326c1b108bd18963108c4c8c0f264429b45f789e640e22f7c205207116fe52789d510762f4a2d5c7230e4913ce6228c350a7e3082274c7091e6911162e1824c88473b5c28e8ac705e50cf635c89688673263c0fbca1709f223ca0ecc03307c9066e02888d681c3076419c819b01c20bd40e0805083b342a40cdc0e103ee108c19e81c103b2066c77b88551ac5108e0fb80e1038a144c222851a83ef03840fb833d038a1b2c71886250b7e1a3c11e83a103b2210c4c3435d9dee048c41541f783ee16fc0708339038a07641ae85a307a6219c804435d83b203840e0833903ee2d0c2df85e906161e7434a8a1b06ba108c24bc3b1006600d44934423921225821aec5bf01c207dc1df83390382071414b81d90bd20c2c5918b430f3a1a544598a1b075e0ec41d6835d045a1c5c34781d7035603d4174853b0b6e03344848457038a34ac67f8af115c622dc57a435d8e2e0d721fbc49712b90d76176867905ea1cbc56c879d0d2a17a40d8835d0c3618344848235153e08cc1cb85d319fe187c5618b050bee2b8a1aec68f19ae34743028909153e08d64768a46843b1a3c087811f05ce07842d541f781c207140fb83390b7e124c30b8201118d07de07081c10b7e07dc2f4833901c20c2c3ce8a1b0b0e2c8c6cf86d110ca124c10e822d03f220240018909130e33fc5718aff15d6352456c421d8da242c4342821123ba0ef2108c493084612420fbc0e1038a03840ec8d9f03821aac38b91231cee16fc2f4833906160d7450d85e90b0e0ce424884e908e211d433b86851b060bb20ecc0e1038a16fc249419b838a1452070c33901c10216443808504fa4052070c0e1088a239434781d9043a076407085ef168607dc1088d5f05da1cbc17a879d0cf20b3c0398fe3046a17a40cd86a50499066e2f4819b046618bc2e9421181c207642f781f70422111410084f30f3a40f426185ef168603840ec81f7088a0804279879d03e208d41d6903d0bd2066c35b868f05d216dc303421183361adc222851b097e22c436886ed05ea366c54088bb1512396c0f8823d1aaa0e846bb821083ef17bc07081f705ea12fc31241f78bde2d0c2f280e103b236c472a8a890dae40f45d08a6d0d96111411e81f707420fdc35a867905de124c1088df51aee24741b145ef83b203842f7819b0c9a0bb401f86850bd2130417682cf05ea04946af879d046a19e4342872f0d6e111428d86ed0d4a24d41de85fd0ba51a9611989248c9b) (ReplayFast.packedGroup 6 0x7fc07085e707023fcc52881990246358c4f282ef15521c7c160817d09d224344ae912d11e5066e0708381013202d434780ef06123fcc0e186cd05da24fc33f80a10f5a1ea42f38a5103330f7c56c85190d560942077c0ef059a2a044dd809881df026405a819914360e6c07a911b03863bdc11080e11fe60e04077819b03d6179415a83270f8907ae52883811105066611080b50d1e0a6c2f286c90332128c6bf81eb0bc20bbc30e867908521ad42b2853483d70a6c05a81eb03f212ca0f5c2210536179405a868f0d9206646bf809909461874214835c833302d404c81c3016a0a6c2f28033044203841c080ef0132051417485e105ea0bbc74d81e30d0a19fc58788410b5a08b430e81eb08aa11741568c7f21be13a44838f7303321844292894b1b662532174c099016a0a6c17480e10702066c2f280f502460bb415a822d0066051419389070ade094c67f43278ade23ba174c0b505361b2433c8326853703bc110806f01c23fcc1c08888844302d404c82e90d92088450d853d064d08860708381013208841778123016a0ba417682010d6e16b4077858b0c6a162c30683df0d9208f4116829b077a19dc193c56f0d690a6e017842f0bfa0a6c06842b596ae244c2a383c905690ba611082ed04020d62110c09901de1a0c3e18a1b00421a1405a841f04020ba4193880908660884420863507be0d6a110c0ef0442107e05a841f096715bc2e8441f813203bc34187c314360d6401f860b075a18121aec1ab0a750d6607785e8864f0ba40fc82cf85a2202438040ef813222b404c80ef05de048c6d082ed0bb2369c42a80e10702177c121822d0d56146467f8ff307022944477890481df026405a85df038603bc50d82c99fe6237a077c5df05a203841c08099028a03bc1d585c31ac61aac28c8cff04173fcc58540ef85a2051401785df0bb21a0c33c80e1070202d404c80ef0bc20bd4121822d1b06082c7f982c9059e1554355851919fe1c22167c68f0c3a15cc6bf42c98132178416880210cfe02d434790df1d3617cc554420b805e18ba077c0990bbe038409183810a32231a05ac0990d1e02d435d8845059a286c6d080030b1603bc10586090bfe20742ee85e70d4508460678384841702d404c82cd1b42000c4228a1b01de033424940ef81c21fd404c80b5059a2a040d58364816b026407084b3016a179c2ee85e31fe603bc1df8c5710263172077c0b5013203847f980ef0bc6179c56c83810d1e358c62b8c010792367463640ef81c2179c45840b5892602d4066832701de0f4c10880b50926033404c80ef064e0d741df82c901c20e0481084f10462166465181e30bf503be04c8493016a0334193820b0bca03bc108c95118a903be16480e10702405c10883b5013203bc05a8327092603346b182c9083e03841c08c7f0a6a24241e48944842303841c080991ac60b240198211055a0bb46d38243045a051428a84f506b10b2619380e11fe629442f282cf077e0b22167c0e101323fcc52885470bca244c1938d63059e2d5a20fc1f913910c9e24985d90132038405a80cd1fe60e042ef8ad914a20c9c07783ab1ac621942898c57117641041e48bf8864f038404c84931fe6177c52886d307020c9c1d6807508ae448a193c5df0b0e008401780351ac6107c1de84a5064d107e2ef8429064d0ad65ab8b29121e138c20f42ad8d0a0ab2105c0e11fe60e0452885e90e46082c15a851d00c6413a2fdc91909e902d604c80e1016a12ce50d847f9dce074205ac0b5096611fc2ef84008967026405a83ab1ac60ed407780e107023fcc52884b3064d1656100803e822b16f42f440ef812a0ecc50d40b581c20e0405a80ef00ea045430985fa822b03bc05a8099022a16542ef806e8b2b17942ca8b4306ba0f941d88cc28b2b18345a68a1b0a2f162c34a411581c20e040778075016a1b4c8918ff314a2115c04c85171b4e0454342868307360ef450d45178132358c28b88ec81df02d42ca85e7013202d42ca868f0c8e369c33f80ee8c8f026407080b5012a286c7f983ad1ac629442ca8613070214740318da50bf7191c89145958132038404a8a1b08563fcc214803300de17ec2ef80e1070229443698595224517ee22a8a8f1d35165633f88e50ded12ce7398534883f2d5c2598b2886d32cc45b0836915ed077603786d70bf6031c0ee435b8d0a1a0c1de87c314350d6667f88ef120d02d63248492813302d404c884510be21ac01982cd1de6128c29a80e1197108c65ff8db917f502d605a8099108a217c4358033059a10a477940b5816a0264103c6bb0b5102d604c885f108a21ac01982cd1de6128c8488df30919026642f80b50132255c0fc82070c323da204cc85f016a07e404c823111e10b3e1e482c99226204c59c42318a2217420f5c91316ae151c56b8b388133217c05a81f91bd6368433f81eb1cee255c70b8bc713f63fcc62b85e101ea2b6460083c9013107ae16480b510be199c05a85e101ea217c0fc8deb01c20e041ef8ad905c63fcc14785e90bc207e44ab814b05ba169c11881eb1f4908c61aa826e83d709640578ec71fd601140ea81eb0e521b9489786eb1d5a32f47e482311c950b2605a85e101ea217c0fc8deb1b420b3c070838112ae0b241a48ad906b2038417143599fe60c9e28988650a9e13cc82642e392262d5c47d8e9c8593)) (q (ReplayFast.packedGroup 6 0x1b2039c05904e9018e031834100e601b4165869f104a2f5c196810f043901ce03680730226042c17980630d3e095c2f382cb048a0d042f2809901c21a3c6668321063a07c40ae856d0dda0cac0c28e31103a0502085c06d00e6044c08580628227018c34f82cb0682044c08e8a53045a0cb2085c69f06820bcc173407380c60d4c036406380c601b41948245108a026434780731cfa042c3f08a1b0006192c066410b80da0ca40318073013239f476581ff03e2432c166884506fe0d8c25280e303f20c02039c06d1fbe17a2031c1250132042c03980e100da0914194882517ae3f7c76580f5023e043c0f181f1027e06640f5847f00c6286c3538201894a07e621481f883d7184c5eb810f1d962094165832915f208b43398a5283331c8c0cc8b3d1496314c70c8c5e83330b243918199144a36cc1284199966628fc1318c4e824b0bac085c125021601b4194807301320b3c07a820703e207fc244886503320d2417182f509620bb2092c10b01321a3c10381f103fe0b3c08981250d721eb43f34125859e042c04c8489023a01b41948073052e146c2fb4119956e2eaa085c0730216081c0f182011056315a085c0990c1a01cc167812503d6042c08c80b50f861a545e34125813201b419480e1023a044c092813f03e23b2a17ac9a7136636f44de42ed97be2f8c6578be885c72c7c5938dbd165d0b263188b6481330bb4171819b00e602641658fdf104a2f5c76580f5021e078c164869f04390bce1168eca85db0b8c175c19b1bb601b2173c09905962dbc19042e385d6066c04c82e30bce0b9c19b849285cf0b9c19642eb83360264171869f059e0b2c089811d14a608b410342e380e6066c04c824505c60b3a174c28f1ce10b261648c5685cf1a7c1658b6f0f010b8e07a85be85a3087c3cf42cf8336432c04c42c98592165c3308577096a2fd2164cdb30ed90b1e30086030b1610d215aca2100aa0a4a039c0730bb201cc7ef85d48443327c77241f98b9614d209fc2210dae1a5401b407383f201b403980e1040e04fc015856d0d4904fe10381ff03e2078c35681f9027e3a344cf83bf0b322f6a156c4eb181108862b687c323260c7a10ec22d14a507e60368073143e04fe03682cb00e61a3c39386a1044604fc35b85851dc6038409f86b704461a843478585119a0b2c18e88250ada07e45dc83b70ba618b44f841f985960c740708d590e5e45ac0fc42079d9601b20fcc3210dbe09320cdc32900d901ce1948ff280db02641a0807303363fcc03682ad03f23a2451241f996824184585419b8d6e16a40364073840e01b604c83411fe631940708099068201cc7f981f900da08040cd8619044107e615680731fe602641a0821d0e4622540fc8a4e855b03847f9809906822dc210ec5d900d901ce04c8341056a038410e8099048e0d041568a5116e242b40398a4e856b3194156c06d0bb2175210ec06d0b2a08046b3805d01c215fc166821d077e3dac2ec809906820cfc2ea82b514da00dc1ea83af1802139c43482ac856b0efc08980e701c642e46008e0b055b1094418425195a631620fcc1f91ace0b34070899d06c60abc2e7826f035e0d52110cb4116e23ba4585421d83c208644ce41f794e60d8a0f5cc2112c2300427181998ee62582036c099068201b42f440738c1e0b1a036c099049601b40cc82ad03f207ac179867901320d047f986830736091c11b826f014a01cc2e9861f0c7e31920f5c19903f201b4156809902462f541ef419980da07ac1568099067e0d040708247048206646b382f303ee3bb426d86ad149e31948318b7083ef19fc34783df03ee0ad484341f785a21a0c1cd8cc3085a08820ccc68f05ce048c08f833b075e0eb454c84970b6e14643558ff313760e0452888bb146a291a036c0e101320d040cc81f903ee359c56c8381055a096440185a705ba091c11b823f1fe601b20fbc2ad01c202640cc8ff303f2096440185a706820b741238237047e07dc1c08ad900db29441478e4b1f4a3f2480088bf03a609f403641f781320ab417389ba83330ab40f5821d073603841678ff31006026419f83410d1e091c12082371ace0bcc1c08ad914a219fc1fb81f704a228542b785a703323e9c8028fcb1fde16f41d988bb0ef109461cd82e3082e033c3818250843b0ab404c82e701c23fcc1a08803067e08dc5d589bb07020b2452885890a321bdc17581990b820872167c2cf0b0a0ab404c8241046e0bcc33c82e90c5a11c42e942e985e60e6c171880909190b8e03080a709190b3e156809905ce03d4070834110062b6435b833f0d1e26ec1c08519059e0b8c0cc42cf8b823c8a15ac4570c3907de0fb84f917fa418c5a842ad81c2026419f81c88537115c843423589f230020f5c099049607aa110c2cf00b23a6a0f5c09906820384369833f0d1e091c1208237092607ac110877d0da61a3c0f582211ace0b3445086d31086018c28e8ff306c63c4402a8a9f046a2812110c0630a3a1c5c3698381039a067c8918ff314a23f2c8028fa71ca21cb422d8ec883d707346e78eed0592108a0eec917122a247a05ac58d0169066e7f98a4f1fe6318c5a08b710e0e2c2a0ccc19b033220ea0cdd03f1c96102482041998816101472640ef9d52117a05ac1dd0515026604c88ad016a03bc24480b501321a3c0778309033608040fc81c310aa) (q (ReplayFast.packedGroup 6 0x1861978051001a06542f2873b0bb2178c0e2822f016601840f98203047a16742d085a310de0c2c1024061865e17642f181c50166179412682b3030a0672006c239044601442f2800d0a321aac2f18727065e088c2f28afd0afe182c168400d801a088c393400d80a206540e28051001a01820cec06f0e463fa47d1819d1d89003619781950e761794111821f0bc608cc116822f016608542cf859b061600342d54215807e081603785aa832b179428d81db0bc6124a030c0510bca018435586ad0bca1aac28c8223043e0cbc2f18afd030b15fc305879e827f0adc0fe823e80c3014409f81c500a21cec10d8233030a0c4418b868b045a188c05980610b360f747d4406180c221ba0c2c32f00a231a409fc2230bca0cbc28d82971af21952003c0070f5503fe33b835c80d31c9c391405184de088c10a8379030a01a41978389038a0e5c07f8b0f00a242a483c80f3003a464c0ca87df098e1464355813e81ff08541bd818501a20e5c0e2832f04de1a8417a82230b4e01a41c4824d04f6096415280ff14de1f7c39a84c303ae1aac7228ffb0b5e3f0a07fc379065e1e2c0ab919301da37d426186ab1ef23bf410280ff030208a2152c56f030909ee19781c506f2312c1068ea5003a016c8c981950fbe131c28c86ab221a0812137c21506f606140688069090e17a210ac32f064e085212ecfbf08d23f1210ac069042a0af42f44215830a1b448bc419d84be293a0c2c069065e146c14b81cb033e06140ce85e90b4e1a8411182f5040b0cbc7e1838905ee0e5c7fd827d042a1b9c3a48205161e01443c842059f863fec13e8e45049a035c154825911322a820cec37b033e0cbc1c482bd1ff603440ce8e45161e01447608f9f0f1e09ec7f2419d88c23fec31e837907123f9406b8065033e0bdc046878304f638d47e187470e8a2164884876f1e7a02740da8ec1035a3de20c2c32f030a06720c7c12b11d23bf20c2c32f064d01a6034856f218d01a6197869f0bce177c36590c70d12145416a818f0726072c68c8201040a01bc1de806907e2124a034c32f218e14541008069030a0eba102d0c70a2a0cbc034860f030a1efa100d07901e63e3a0c7c2d506f6431c28a832f0d3e0bd42f385df00d21b2c344831110b208e4116823303960344252806f031e0fc4137825d014a2dda0c7c06f08c234641878e050712063c30e854f04021a1c2c78f6121820bc442890df21d60b8c25188eb040a19744fc82a50b761f7471c8ea28947391c7fe80d7094512962f38db10925128e38284a285ab0cbc16a44a39ffa3f9c3718fa0892f144c3698dcc88ff13041ea8a2888bf1a0467a8e8c88bb1ae473f445587ae0502217c11707ae26aa214c69f07ed0c2e8ca830a845f17942ec8dc3045e0ffc214872300de2eac6108c5d144a0fcc7fa44298c2e0f5c2bf803f0616080c8ca8a5486170b447e6879e805317642bf83d7021a00a41018e8d10de0c2c51441db84ea2cb47e78ede830b1a7c0ed82f5041a22640c24425938e2acc0818bf088472a1c3c9437f8b160dfa0d7c1af04550dfe785837e883f125407a8b5a882f285c081896e87ef1b2440d40ef81de124a0c7cd7f031e1872000c001193e0984777437d85a60d7c1b1837d03fe162c0c686d711c2029414943f18f4e002473f43bd8ed243048c9406985a60de403442d58d963ca41de422f845e0bc20f7c2d503dd0f4609089c5098d0ef641a8500876f1e2c3034201894212e425d83b6831f127469b82010c0e0f440c743b790de029c74d43af9cd609321cdc9471252352449d43938d3e1a241aec6810d0a3b8a100cd6b093a34dc0888201006d07760ee881286b71c84639845e86b307e450641ef83de2b821a9c8e107250d2608c8c5c868320bc2cc88131572079c521433f994629da196c62f20350b5e35b82d686571adc66843298492090c11f432784461a843d7882923250c7e00d802f07ca2d32185c3d1019a10ac1f84301a24a2ae212ec1b104b90bd601882d50436294a179cb5720310bb6115823d05250bae30682e7884e11d430142e385c61e7478442e3836a06e479f4245848a36d20a2ca73028a0b6c1b242cb8332305a164c1990592189c60b42c980c60b2417182cb0c4e29ea171c0630592205417182e71bd2040c5d942e794f21f8c53d42e392e6223c4cd42cf86be3e5c46042c980c60b3c16442d78b0a28da167c8151bd20efc07a8787102a0f2c4f342cb902a37a44b886ac8593354435441dd9256077215ac4c30c56130472a812684af0bfc12b4275893e39ba131c1b911ed0056024801484bb08b453e40ff833e03fa114c19f0451095e144825c84a3131c0308fb2848b101c6d6421d9442047415a801d004235ac10386831de5081e0b98ce5086907fe30786ff0c5e1e7a0fcc3cb078e2e020f8c63f0886187c66d41eb83d613bc275892883d73cc44a3419b8d02344c26341998bb21c9a0aec88b02ba2e520c2c01d02423a6a0aec4eb181d002615b8008828305fc6898c24827f44343c841258a4632f208fcb290a8e0fcc59c411d944201641494113829205ea00cc1d3000e0062087c5851949042e2078c7a81331a042ff406d9ab62a9a031c06301320b340368329044629bc0ab90ca8133018c070868f013201b416586a1044621342b6818307060b5c0678299167502660cd80630616) (ReplayFast.packedGroup 6 0x132c2a2851f20ee3ef4023c933167e2cda01dc30b0076039c072803306223efc69f8d41065d00ee1888fbf02b23ef409c8fc3008e00ec2058e25009e018c09784c1093e1cca01dc03b0652016c7b181391f86011c01d85570016133465b871d214a1d7c3778505095207f4023803b001635044f98eab0ae6026c1aa8e771f31016e03381391f860c9c7e284cd037a011c6718159027224746cb812902d6389401d81c7069e147c1888fbf0aae002c69f8d4108e215cc6a6827900b62b048438eab011227cc06986e921f610f47e0846d076623d46798fc680b709e4005805500b63aac7c389f30dd222bc7bf8fb4864f15a401d4129825604a402d872e862304e47e181591f7a1014188415982723f0c023803b001631cc7df8d0b1d560d347e081591c4a0534152c4cb065105661938c731f7e04e47e18159054a3c6a193cc731f7e04e41938fc2869b04e41d6844b20ee0f842fc85e301b107f6712816b03f90cbe23885b8827315bc01d4047808e04e204ecfb5013a3ee2023c0471f7a067c01d81ab1ec60c2c00581b50ad215bc7e28fc3196e1c548948eb30a3e149483b8fc082f33f1c1408fb8808f00ec02380d31c4a013c0b8c1c320f1011e01d80470ade3f0a023c30b02f2133c2668fbf1f8a06ac23e8047033e3d8c0da80df02e210fc04f86f5016e33740c341719ec600ec0e28047033e002c0b8809f0df21bd48a780b70e6e42340e1911d122105c6220817082f300ec023819f00160d343b386fb065e027c7df843f08823f04844851f03563d8c0da8178869b002c852887503563d8a197c933065315a47e241b193e6034c664416f8c7a195c3248fb91f8e0a044e0413983623aaa009d1210e260fd40098138807700ec0b7803b065221947e14329869a3f147e183291f7a42a40ab8e251e36102c2668b8c86530ca47df832f1f860d747e284cb171a0c9e204832686bb0cbc01d8fc310ca0d362f3908e865f00ec0b7c16f0a290ca601d805d1166178c8ee4327a1523892188cb8d099e0c2e0ab8f1a82e31c847e0413f8016153c09f40419e96142201dc311008200ec0b88fbe84d30984092417184ea1cca0acc15901e5053620481708077010401d8d410f0a05320c1c409099e05c626989f2829b3f0c0058fbd1b2e41ec48e81571f8a3d8c78d84cd172624ca020c03b087e12a40058d4102e212fc7128fbd008205bc0a68fbf0fe20f343ad86f313e601ec75580d704d23ee20a6c4711492124201dc03b02de3f0c13a814d1f7a365c3998fbf080a2e342658182829b3f0c01d843f08b2112c7e0816b02990a962678b8c829b3aac0058d3f1a8238940a68fbf08120ea423189f30dd244843b283f5118a132c28f81838a9e3f120a6c471137104fe43b8fc48077002c01d84bf08963f0c7e0813f097a14d47e2891d1ec614944a4891b09ca24f209fcccb0d9e424201dc6c11a7e35044dc846f0c9a072a005c2a51c4a04fc0a5856f0396067c2b7814b1a7e35040a681ab1ec643bc7de8c6d00163aac1528e250076034c84784911f8a11bc0c1414d8ade0a947128d3f1a823bac0a68f1b20d20c2c24584910c26350a185c2a51c4a3bac0a68f1b0296350406482f580c600340a342f18ade0bd417880e903650a96005814b1a7e03cc15281710ade425c183c01d0a9a0bc417acd1f0a390bc62b785e703a2423c24884930d9611bc0d9884321be34bc28a42a59f86052c5b590791dd600740a782f482a7335483c400b82960c1c193844f1f82116c21f830b054a06b47b181b11dd603740cf814b1a7e35040a681531e363f0c83482f105a234ac66b8fc51f763ee4232852504fe035c005432786160c4669f8d41061f31b4249430b854a06c4775814b0ade3f0c0a98307961e3892152c14b162e38940e5856f1f8615240a982a51dd50bd68c98f1a85e3052c0dc8fc505a33f7407683b70a9d0a9602a81b10cb2038485741fd80c604aa0c1c2a51f8104fe7e1814b0a92054c8ca8eea80fb06444c040098c3219f435b86730cf619fc35c85d90bc607f403782d1001201d403e82770492091c1a840098012060a084c5f50bca04fc1948108827f07f45ea410985e2070c2f1886705ea052c09f80ab033e0964084845506a2125c4328922821302ac2d1822f02122d8a17ac3d30b022d3a178c0ab0c321a2c178806305ea00cc01083d30e1e301c843856f07721aec43c8e9a85eb0bc405586190d16120c843912b14d10bc609f81d085ab300c0f1838b053a3852085c10b0a590b4634585a50d7e1a1a15ecced03862c3a159c5a307bd07660ec89e2855314c456442a5874e11042108aaf013d088625f8acc83bf08640ef899c800300041104297882e2772090c1211d19062e3648b5e823b1aa43498b8c807f18642bf8413007e062c0b4811c84fb0cd4214427b9b9242b2137c307069909363548691174508be10481f5006d08a60f9900c80e7017c03942239c86391c2928e10843f3fcc27942158c421902102c1531979080e80981f39a2a3ccc2658f2e83b32de4682419d91fe24c40a9814f1c0106565cf81f916e9061600e81d880c31a7c46b40079ff63e7c13e800680a311d431c400d80a206641978051030a179400685190d56071409588e71df9003619780510d16003407f820100c106162f2832f0a360a5c2ec85e3092617dc57e857f02d1))))) (q (q (q (ReplayFast.packedGroup 6 0x147e08fbf0752118c035808f009e1c548e19109118a107428f804d1f8a14947b18011033e06b4755804301461b641278fb4802306f401d8eeb01b600147e08463011e002c0cb801d212e3f0c1558fbd0492342c0088fb9163a3aaa026cfbf000a3f041d484631e36004c02683f9009e1c548e1841d0afa17ac462851f0e36084c88491290b4e01ec7da8093197202c47dd80b31ec6065c88b801d00661fda059c3890c3e0dc434c85b48163120431d4093833e024c7b180b1038a3402049c19f00763bac04981ad16aa3aac7dc804301aa027a058cfb500763bac06d800b0efe32b41a790d51f7501ee7df80051f820ea4231801300f6013e0028fc11f7e3c6c00983a908c6010401d8eeb01b601ac047800b05fa21d47818fc51ec63eec1218f870092013c20e87710dba07547da404f8126320c00287ee809b00ec77580db000a3f041d4846300161d8c3b391c3214a107417e88751e063f147b18fbb0126320c3f740419e363efc0028fc100763bac0058e25007a0104027804d1a71013e01d8eeb1c4a004c78d80db000a3f047df83a908c6002c2048fc30102013c7e282fd00f71c548e187ef0839013e69f8d41113d010678d8fbf09aa133c7e28cdf1f85004e01d8eeb1e36036c0028fc11f7e118c005843f00823ef42208eab00261fc402780599f8a015e2b485ca809b1d9c3b590a50de63614535401380763bac06d80051f82118c005804d19da157c84b819f1ec63f0c0da8405099e2cdc009870a80833c6c21f8fbf00b23aac03d8e25015e3f140de804101aa015a057c5691399010603d8e250e3e3f0c267803b1dd6036c0028fc108c601ac047800b14d637148a7824900823ee4246884708ea3f1a03dc0051f82002c03d81831f8501ee069803b1dd6036c0028fc108c6023c005856f092627340728fc5037a01046e240599e3610fc0028fc11f7e118c01d8eeb001634fc6a08d0b035a3d8c0da80591f7202bc712803d01ae01ec7e1856f061d01ee20484cf00f6004c37440af857a0c3a02cc059157e19448438492813b11c404d810518e1026e22d8189016101962ed85128083195c32481788023024c13c80d108ea3f1c1438fb4800b00440028eab08de113c5154005812e0104008803b1a7e017c00287210fe1001669f803b0022010404b8eeb000a3d8c0d0805f1c4a3ef4025800b036210fc094405f8ade425c0bb8306800b0224008803b1dd6002c0238f1b01b600147e281bd1aa609e43908fbf04ba13546e280d301aa389402bc2491f71013e17e84d50e3a1dac647404781d23f72020c01108de04ba008c03b00223aac020804d008e013c7de845303f9013e027819f008e0ecc23b809d1ec6015c7e281b900763bac06e80111d563f0c0058b370e1602dc0c3851f089e10d2027c0111d56010402686fc808f00447558041009a1bf402b8fc51f863efc020803b1dd602747b180dd0016067c023809a8083015c7e2809d1ec600447558fc3081e34fc6a08e2500be035c7dc846f089e1c847df84090082067c02786511e2d0106265803b1dd6002c68582c91f7a12b4020893280af0044755844f08f200ec775809d1ec603740088eab1f86002c0a98fbd00ae02cc0588637033e00847128b3709b210d438580b90a3e31da02bc03b1dd6054c7de804b013a3d8c06e808b00223aac12c80af0042013402b8ab11c4a3e1c2f58065018a09e47da81d504aa1cfc36e83a502b102be0a98fbd0a5e11e401d8eeb013a3d8c06e80111d563f0c0058d3f1a8202bc0cf8b370e1602dc14d8439066236dc28f8187017206d40db870d1e363eec71283130bd90a6e30785eb033e14bc23c8f63012a34fc195856b1f6a32cc7dd8c830c0e0b1a0a9c47900223aac69f90ff1c660cac2b58552813b0044755840f1a7e3504237844f013a3f140a9819f19da02bc0598e2500be008406b84371f72183c66b9087039d054e0a9803b1af235040088eab089e11bc7e18eeb053602bc0598d0b00423ef41648437095a269c30785ad0d8e123a14dc011035a3aaa0a9c0111d5606b4683409d889e14c415482170042162c058860f0dfe159c68040119f86025401d8eeb0016054c71280d30e423efc20489f300223d8c0d084d9013a016c7de401182a6103c14d80111f89054e390803b02a6026e04d8fbc82a73efc7e181531e36133c01d8eeb0016101415583111f8a224c848846b0c923f1a0a9c15f02a50c4625687670e7a157428242ab92ea429c499429b9c4a034c02fcfc11f863894237805f091611bc01d8eeb007a002c69f8d41087e113c225844d1d563ef4205807b03621ba40cf81a10e9a1c4c7b189751a9a073c78d8279071234ac6758fbb069e06fc1b9405f9f8600ec7758e25007a002c03c86e92242017c7de893302b1017e06c8e2500be3e1c005863d0cae12243248fb91f8e035c1408ee10de21d2c4e082ab1d56096487f405f8b46017c01d829b07be2a245d08e8d061715bc261429b9a7e350414d41fd875a201484441598e423efa09cce251f0e002c24c8fb8825f112c515409d80763bac0d080dd0dd21bac05b9109013a061a094c03b1dd63d8c0d08e2501a63ef426c8fc308de28aa04ec03b1dd606840dc81b71f8a3eec23c88bd0139039e2ee8ebc81cb31c44e68c6081370eb4029885a80b7147c83b404f80763bac06e84690016) (ReplayFast.packedGroup 6 0x71c55584e512ca25ac5428ab902d228f42a780ff9d7a416a023c01d0056011c1a190c7153a29dc0a5813507e613b475e8f4f0cd63c12020c063157600762f3801d008e00ac02080ff17522f742f28c13079215dc6f28f89180a1ecc511845d176903fe00e85e70d962ea42f2804101fe00ac35a86750236071c5f581390251046e015801d0bce2ea42f28ad70bce007462a404180821b2c3fc40ff80821b2c35a86770982094c16e8047134a00742f386cb05ba011c35a86770bde423c77e812b035614da020c5e7008200742f28c548083007402390c70082179c07f8f8913d503fe01585770b220efc07f81e30b2d03fe36586b50ce639fc15b86cb0d6a19dc1a190c707be2e8432290a909850076020801c81bb115c249405d81ba395200ec5e5218e00741df802b10262c0200ec6cb0d6a19dc863804115da00745808ad51a92017200ec0410d96431c576863d00561ad433b834315aa0fcc00e84df00bb1304572401da05e439c1c3801d2075010602387b8805700ac1a18c19187a156c5d1402b82360b7436586b50ce619dc0e2812f038e00ac3ab8041056900ae09786cb0d6a19dc0e2811b05ba179415a80ff108243ac260805d024e00c4752802b0bce0efc08e86750686120c06c845705f2181409f8a3b1baa255209fc2dd068104be08d834318322fdc41681c712b5047686381c715b5046e03183431569011e36586b50cf203d41778047068604bc53880470d961ad433c80f505de0d0c08d812f151a047426f85e519462ab2097c11b008e0d0c09781c11396040c5fb412f8236011c1a1895b02022fda08ec0470d961ad407a8677068604742618bd8823b1b2c35a867901ea0bbc1a18047152e040c08089af03822502023c6cb023a011c35a80f50cee130c5f0411d8d96179c02380f50d6a19d433b811d025e130c5f58b8102732ffc4b58bfb165605a45f2412f8bce04742494129975e25945f6411d81ea1b2c35a86770986071433c82ef038e23a2023c11d0206040402389b50382251a023c4a9023a040408186cb0d6a19e407a82ef0bca04a40e08046825312a44cc8d490849047636586b50cf203d41778a9d0bca29dc6a48ab282371b2c35a867701ea130a083ca570206260a082ce091cca135472f40ffa1520a0c83c406d9fe6189c0cc806c807735a4217803a80db27fc0f584db183a305c4179125077e078c2648ebf01ea37a454e403b84ea01b41eb86170236365c01d40f180c62aea076c20f166103960808bc881bb00c40158f470309027e307809e81a7416426a8f52818b13fc27c8bea807b3dac01e40bd8f9e26c205cc7cf03b502160e98084816b161405a40b781462e7a059d0b3201e0d8a051c5e5014502c608e8baa81472eac2ec824c813f20841e3857503e102762578bea81270ac4139403d807a00fa03fc2a1099101ee0d681c880cb277450b82971791017e3f48e95078a2e3202cc5810b49013e06a8262809b12242e5404b8c5e339a023c39b12b1010e29980f080831a2c7ed403d8afe05cc0fa8209032610cc01b403b815a275a00ecb09160618845834017814a09ca009cc2f1c9100460a584f480172f0c18040058016001402c400b802200741fd83b50802005c7de80131c4a00ec2058fc30ade12442638064800b00ec77580131c4a00f4005807f000a3f042328041002200741fd8033002e3ef41d3800b0dd21d9420d84210a3e3d8c0cb88eb038624a2020c011003a0fec01080171f7a00147e08d3f1a8210fc220809d1d5500762388010802f31cc0084013807634fc00981770e3e2c3c02f4013802231cc008847100263c6c0af8c8a80273f0c7de801108e234fc6a082431f0e004c1918eaa802700ec77580db00ce00147e083a70096023c00e80170db21d2c38a8012803b00147e083a7088200ec77584ad009601041e780db00160794083870b003a1c42020c03b1dd61d743ac801d8e961c4c009c9751f8a05bc848401180763bac0058d3f0022004c00e804102be03cc7de80431f861324256892e8087057c079876105e1010600e819f00223efc01d8eeb1a7e3504712803d008210243f88fc302c615bc5b4808107123f1c02180471d56013421f8457013e0b440d98d2b0dea3f145398fbb0e9a0bdc146404d9a8234fc00e8e2500821fc47df84091f8615bc0238eab033e124c32786570ca634641598138808f15bc22c830e8087035c0698fb91d56195c22c8492808300ec775803d002600147e08fbf00163d2200ec01300223efc0028fc100763bac00580410aae15bc7e1801d028e057c712814d08123aac69c8d0b0ece3ef439e900a803b01042b780111a7e350400e80410ade3f0c00980111f7e057c7128409171901060098011000a3f047df83a900763bac0059099039638940b1803d1f8605342048eab1a7202f468587670e563ef439e8953095a10fc164850880273efc0098fc309963f142e58fbf00260a947e1401d81fe00ec2618fc3000a3bac00581c9028e1e2c43090c71b363d8c29d88e709c20aec0c084fa8027004c0088d411fba058c01582f50391004e008801d1fba058c02380ed0ade004a00ecfbf1f86132c7e28011007634fc6a085cb0386051c07f806109861aaa009c607027d00467df8f1b008200442678fc302ee2c3c38f803b1a7e017a008c041002600ec7758f1b01b6)) (q (ReplayFast.packedGroup 6 0x360469d840b110e35cc897845907560cec3748cb1040a334a0adc0ad0d860d6c00d8081088a01fc4be815b1a8a102c63c415b8b4e074c790912f0dd206546468c8902b613ac56e415b8d121a3460084ad09f2137c63589611312056c63741958d121a3477085030469056600d80ad0b7a170c2d38c991af6368c6e58d4f01ae221c3cc87310dce33148e18f2d12fa43846df8dad087e0e9c233841b02b2147c83d8dc6832701fc346819310d902b63458e74810309040ca8d87190a1a3447e80ad00fe362420480811b21065664286890d1a01fc2058d91022b15bc28940ad8d1619b433486891b0500be203807e80431a2c3448114803700bc010801b08e23aea051cd8708b232d2048c689177d0086017873300421a2434686c3048e08cc32b90e323ba0d6c056809102961aac5d64091838a1a2415f80a303862582017c01b0cae3a4c7ad401b8d161a34347802d003600bc04883e5032a08340dc81db03aa32ea0edc68d0d161b0c18f807f111a0f1443e41d59a52097c6ae41b9832a1a3434586c30cda0254302807f100e202c41987fa832b1b0c11e83da8217365426a8cee81cb1a2410f40a38cd219c414880a2816f31443108c548163311c3128c4881470c747f9400d80c6003203fc1b9174602dc03f8ba703aa039405885e7042a2ea203fc1d503b62d1c0f5807f05a60b3c0518c93173d01fe0ed806314ee028c5cf81d5162a0b146d9881305c2078c1df80f50216272403f81948217018c53b80b11332042c7f689291702143c26441eb95aa018c53b82c30d32028c5cf88131b761ee41df84ab092a03d42638b8083b702c400e84db0d96028c35b80e50d12076c6bf8d191001076e6d880b083ab028c5cf81d500c629da0d4c6bb0b5903960318a77016e03945e88a0681cb186c05886bf0d8e124c058861b03520cdc4948b7504fa03920d4c61b16ea02c40d4850b0a2224a456a8b83170106a60ed857915aa06a40fc859283530b0c5c6869b035103965c081f901c9076e3078ba683ab1fac50341b98bbe02c20dbc1f51ed106d604a8cc283630b641b1419389ee064a044c7dd0112096c75c41a588ea12320ccc15d1fe501661ea805882bb1ab44ff80630d521a4c54e8199144e22a4356806d09b607ac0ae81c3059207bc7a341998d521a4c40b82ca832713f45f541878cda1a2c758405f80be1b8200ac05f0029060e02f91a482f3017c1ab416f80be1d020acc05f11a1054e02f8dc48273017c36c413580be1dba094c05f0db9042e5a3899901fa0b8410782c1059e2c52070c3d91d19027e03780d90c09023e0c0810a811b117c23f84c28117142c00e407f829a131a015cb8f01c230d404f80e1186a177c01580e1186a023c5798337011900ae615808f01c230d41a58063154601fc161808b17ca143c60483f3205e44dc015408f811e30d4070c07f0d59023e0478be50116027e2f28c26811f023c285808c811f02342ef88a5181230ac1f9894f00fe2bcc09a8138811b175c611407f80fe309c15689c280ff01fc4a784ed181101fe046807f15e502361568c35066e308c2728c0880ff0bdc04680631546136c2ef808b18562f9440983bf00fd02367f98c348117022c61a87e31811022e2f3808b00c62a8a045cc33171e0f242cc81e303ce28c4046808b177620cc04f8c30811b298c4db408b847e0a7432140898fba16ec12f8f92810f198c2cb405f80be1aa434988a6807f183421384750bfd00f601f81e305ca0b7c07a82c1017a00f4201405f9a221fb446e805f01c2021c4318811011202342f3826511b1021e043808f0115021e0ac81530d7630dc043844b0251021e08480871cda05ba047c153021205640b7808f011202342168eb482df023c04688c91a1e2352045c8b90116023c046852d1a8e215a08ec0b502e501f605280ab00fa0634460804b023a02d421141598156054e68b887a81c3022404680e1119e41aa070c06302f1017e0a981c502a62374070816f030e017c3f9813080bf061c0ac801d01c2144426d86d1032639fc02f81828327022c0448d210f8d061e88c906a80bf1a241f38d7f00be352c3db405f8202017a0c1c08b011234843eb416f82a6237400e85110a1603840458089103e05bc3d84159803a03842858511011602240ac881f0f6207140b7c5290fb5056600e80e10a2205640b781c50f9905be00e851101c205640b781c50f3505be044808d04ce05ba0bcc3e70b5905be00e84db0202352c34486d100be1fa4448889b10e6185c6bf4159811602246908963034d054e0ac815311ba018c0b7808f168a229a0b7c891104605e4411816f0f6e20b444286cb0d760f9c68c416f82de22e20bcc85d109505be00e850f0116023c6868b45110105660a988ab112e126c045808f0a59054e46e806307ce1ae4098414f829e0dd46aa8292829f183c56281a4829b1a0424e849f040d04fe346886515f504e62858adb1d7a3d3a076c0ed155504be04a80c70192325a095c0ab01dd04a6249861b01dd047601a860f0b1a0472093c9d906c50486367884e823b180452e86048237132426088a30241014e26480531db5011e4a18c2080833a442678ed08003000454f814f0b8900761a3801c80570ffc83f84c4803b179c031801d218e296c00e804712061794015801d0d962a7453b83f300821ad433a83431566) (ReplayFast.packedGroup 6 0x1dc03f42d9881601fa16bc3c100fd0b46202807e859f13b403f42cb87e601fa164c4e500fd0b1e28f84a6857b147c21c42bb8a3e10ea15cc51f21bd00ae29b802a856714e401542b18a7600aa157c43100550ab62a5802a8323064401540938d7200aa014cf6b0051012e6ec804a80cf1854049405f80ce017a0efc21b03bd0aae10f82a999f2082a152cb5b050d0a8603181f0853f3a0c26a84cb1e3d0a6e8018f6d0a4a401a14bc07f1652047c5ab87bb122509de4b2807e843b2a9410e41eb804202540548453006e07ac07187c084270b6c4f441a786ce0b4c1b1838b02fa084c13b81a685230e345a9425d871a0972147c82f0409031615c80c504823852062c28f06a20312147c2431c2906de1268187830e07c2046c82100fd00ee30c850d0076023431581b6851b2f440ccc19918ad0a1e0cc8960808f0664023406583320192142c19918b90a0e0cc83488503066457e427d8332274208cc199023109de0cc8a6484eb06641c7426d8332237a134c19911b5099e0cc850684cb066454d42638332282a12fc199150509760cc8b4a84b706645b8425583323192127c19917a509360cc8b40848b066461042358332311210fc1991801085e0cc89f4842b066459e42138332264a106c199131508260cc89d4840f06644bd41a383322612065c1990196068c62b42058332318a0fec55b00fd07e616182e101ea349c01589791af107d60cc8a4e83e3066455e40b7901a00aa058c0b7016107be30d80ab047e0ae407741b5893a00aa0acc6b7014633940b98a5902b205ca0bbc585036a0cb2085c6b7021605da090cd6b005501d603a812083d72d3443741db8a6a00aa0eac633005506e614f8ce880eb01d435f82b704e101d612183510d721adc1ca8075042e0adc893419b89be01fa0cbc0311db9065681490250a4a3dd20c9c0ab052608ac1be851703f60abc4ec899c830f300c0f189c8801f003c7914177801e0b5a0b4c00f0655059e007865e82c7003c74240a1801e02820b0c00f0b990576007884282b7003c1844159801e15ea09fc00f20dd04960078318822b003c840410f801e20e2085c00f1e1d039e007826c81cb003c66b40c5801e31b205fc00f10a102ce0079086815b003c36240a3801e1a1a048c35900fd0216517849281030f1c03f40238f72107c011406d879201fa014c60b00510136007877c808b145400e40218b1a00c40d88169032d006e0cd85810b060f74059400f808a01fc0368021001e006c345868d1b3235b414080811b1210146c3804d04860f7c31e8d23087e2a440514081801e00846cc806d0cd21a2434686c304723af4390810f1b1a0a142f88d56809b0084026406d801e092c048800f049605dc6c8404d801e19a43448239030d008601080458496003a010c02108ea1f22010c475001e192400d8d6d0d161a2403f848d048600842f48d231b1208e42d380050f323c9c65a80a30e722c3c79683a5080a1dac6c68d9108c6158c0b3810b07f1003e05f8045009a003c2448084808b280c022404d808a01fc040800f0d1619a4344868d0d86013464684051922192463f886509a2043c244806d051d0136022800f0d161a2434683df09122192022c045017e0134042c07f0d161a341ef80c50d12144c2b28080809b0204026800e8103003c34586890d1a19bc040807f010a02b405f80c507be112c244853501ca057427940c59c5a091205fc0e7001d02160428081001e01fc34586890d1a05646e3840b022a2192042c00f010202fc042801b1ada1a2c34690691b2201fc20584091b0e36241ef88fd087e12240518d23018a09a2042c68b0d121a3403f8125027e12242b783df010a3642092c1c702c6280c6c8411589120f7c6d740bf8102003c344868d017e21940078081017e1a2434685131b2102fe345868d09120f7c03f86690ce21a246c3840705d2362426883211fe502162058d86810332740408c6f015a32642668adc81031a243468081010a146464c40858d121a34355408182c23212022c6890d1a326408a8c84801f0114040801b0d161a2403f80ad0bd2169c0428c81193231d405f8c8d080a324423885bd0b86328463c8f270f321cc463391c31e5a123464a843f001e31f205fcc751932006c640868b0d1a1b0c1ef8459087e0c7c13b8c6703261c6424186f90dce0344793829518f102163458689010202b42f485a700fe02fc238815b0d161a2404080ad0bd2169c05f8471185201fc056868b0d1202042f485a7017e16f42e18085081606e46a28f27225e1ba40ca408588e2006c6bd8dcb1a9e02143cc8731198a470c796897d091a36fc6d6843f001e359205fc07f00361a2c34681d5024a02fa022c0ad00890566344868d022b15bc84f40ad8d121a3408a404582b202b42d3808100361a2c346807f03aa011464c80bf9af636d42038dad07be11646628d910f3208dc6a7404580fe020400d868b0d1a04946408c89192209fc0358405191a0f7c2258459087e32546338463008a035413080bf037e424464e412580fe006c34586890d1a1b0c20584091b5635d41ef8459087e09dc65f8261024a052c19c41d598ea34b42048d3282b30204238807f02b231d40adcd33081630a46944159815a170c2de847102b2056c24641b9803632042058d7282b701fc05685a700361a2c346815b1902))) (q (q (ReplayFast.packedGroup 6 0x282434e81988097087c023806300aa012c1324055808e0154531820f041204040e1828680ab178c0cc804700b2032c0328055042d01962f181990d9a05a414740558bc6015202cc04700c6298c043820d03ce008403240559d5e0662023c21f0bc601b40cc4043859601fa01ec073024900ee8188f770a4a40b201bc5610139008e7db8c188043031400bc023004208ac149823b00460084115803b10320a4c307812f002e07fc1138c3e802f008c010829300760b4c1b1801701d207ec01b4021804600ec6e0860f002e025c01e80212196010c054821d177a0a740d34043804600ec16983631b82183c097855f05ce3e2a01bc2d306c62064307812f0dae04743cf80430215008616983631032183c09780e306fe015401b86d700421e7c3508158807b00ec1698363066601ea01dc017004600ec03181f10556082201dc03d0d06183c30282ed0c1e00ec10e403d8c1e26741af845105322ef41158603007710ac0f540238076011c011403b85a60162011c03d040a082c0318245002e082401d819903e2149c143802303f208d202cca5f04b500f6031803b0332005c0f8821f00b201b45e4403b8bc6018c0f8825b05ba00ec1698a5e8077019c00b81f10412087c105826d0586091401e8205065e1e5407a831303c602f4143824f007602ac24d84150aea41b40bf81a11ae100ee00b86bb036a1dec01d86d280cf005c0f882a904110166195821e80270a140378069045a0ca4009402b8246059200dc6bb00b20454015801b043e019c0be809480b3016404c825b20c6095202cc5e30195012e0cd90ba8037005c03e80cb0096078c02c801b0b4a0f7407380c7031a2bbc01b40c78196005c03e804b03c634d400d85a50bc6039c02c83dd13b2018c01586bb15520d945168111232a059c11082872152031c3da86a1062e0c34142806f05020cb40a8801281cf032c02581e300b2005c03e801b0b4a0f744ec8d3500561aec0738aa906ca04440638003022a321a073c6bb002e032c02581e300b201f400d85a507ba34d4015818d018e000c08a803713b2077c0f0401b8d06006a025c0630d76039c08a806702fa00ac18086651556012c13240e78196178c04c81f104b609543ca820b05a609ea072c1e70541028e16380a28197018c1938098818f0a2c302847b1bad028636080170c1a032a04cc01703e9025618090dc805706440154067812a005c35d80ad08de21841c4800300ce06c4015819f069e0e640e080e5073a0d940a286830bfe18b4240822506023cfc7fe901f1ef6184406f827f2321025600b800300ce034403ec6bb169204540f6812f000500ae35d802b012a031c0648b49067604542a8402b8d7602b403e88710ad600aa03ec0170006019c06882af06760ac4240809880cf0d8c1b086831ead012e0be91830321005e00b81c504b625dc025819100ce005c0e280e7009606345a486bb014202dc0cc835f004e1a14160868305a6011c61c820519ca01f40a789a110de3aec0d740e786be012c0c88275059a07c402582c1032205f4073820505be41b40f189c9049d039e00b82cd03e20b0402581c50d7602847ac807d8c1e2d2403e82928097012c1b0406789360912025c017038a019c0258ca904223372033c017038a2d2405b819910e2019c1e88319024e065c10280e70102093a0cbcb490faa3a1a073c01710e2019c3fe81c516920f4405b8319024e018c143804b0bd6039c854836305a609bc108824f057a105418382210329039e35d801710e2019c3fe81c500c606cc2618b0f0ae2043c073826b06c632ac1378848824f04440cb4067802e1aec1888367002e07140338291002e02dc0e2819907960972033cca9002e07145a480b703320d8c108868313e21bfc147404b809621c4015404b86c2012c43882b08097005c0e28b4900961aec0508981055a2ac41e18f25077603441b182950cf209542e9821280970c6400bc04b002e019c1278235048a049c158896d0055049e05b8199092a06d410f84dd1e55012e0338235024e012c10240ab848a011c78a404b849e10545a28244802f005c025819100ce093c1028301062a0912033c06702ba1b4c055815d0c360e7c1394017818a095400b821380d218fa093c0c5002f09b412a82130c1e18fc321861f053a005c74340b7816e178c20982050212176418e8284816f178c39d86bb016e1dec2b586d2816f064419d80b70056025434083b90c32049c11789c50b490cee0c882b28663038c7534067809a1b3c5a480ab00ce121218cc6bb0623186c0594207838e068e1038319038a068c14383111b86149c1054311840e0c64198420786320a820d1c31900c6081c188833b041a370c0d1433b8622083a19ccb6b06a10cc61888330866f17741784331841e0932197c7b904150cb66ff8f3d05b63ce20d1c7b903450ca6815802f20650c662b7801c8623071418c83110652018c474432b83e2040c10443298a220072193c19906472f440f8431d80d23b64127431981160c460e2806303e2071c1888286862707c4188c0fd04110c3e35b85590ee90c260da84c2860f40d4721815102ae3cea180c2350a7e0912046c063011a097e12f8bd104c50bf612f85e305f302040cc42f5836a076a178c813050901fe206807e85df0fb403f42e987d601fa172c3ef00fd0b6e204807e80ef) (ReplayFast.packedGroup 6 0x22045c34b001101a6034897e810f01a44714085801a074203ec0b100da08c2023c0cf08e6011a012c0090bce018c555805518762f0c03e8085077e015461d8c4315563abc51c81e3010e0294321829d004a022a043c085077e015461d8aab00fa021c7578a39174239541f18a6d076205cc045c82f1881021e1df859903c6079c4e48a38810b00346218b61010a418c51c40858012015461d807d0bbe30f464981ef092501f655589bf00fa01a40818bcb0336303a03ecaab00fa020600681cc80ff41fc67b407d8012177c61e85e50012310c60782cb0d2e230c2878c3b102615dc3f583bf0b6628e426084c912d6187c24f8a29198e310203dc00d039101d60068a6680e70fdc004406997c201140fe8bea808b01145f0800900c62a4c57280690bca0d2c5f885df17ee0b2c4c68a1900e609dc5d9407380120034364804d1d7a0e04179406992760b3c0aa40458012011419a856f00c101165f581fd17c1007619a8008801b00240068207008a2fac4bc801c808b002400e820709b6015403490bb00da011461d4069840e303c0348c16808b0034022806300aa10946de8c1680430084159406780da204a022c009038a0704006804480cb01b425b40599cc239742928e1280ab1794004400d80120074006850f0116072a023ce9705e900ee753822280530574042400d80121b2c00e850f0116179c006820120f245fc567815d0925003600486cb003a1acc2f380471a32177c01d808b211e00a400680551d7a124c248845b02ba11346bb83a1046608f412881ab004300840ca40558012022c433400d8012007435985e7008e143c0458867001900a6004808b007600a40904047801200ec00e850f0cfa0ce4263403b80120074287803b02621acc079835080770024045864f01b900be01d802f1c9a0b64822402f85a200bc728403ba082392c16d903e805738f480e82db05b2406483f90168043088c017803a8037164c4098661004614aa00bc5df0011004e2f380088017002404581c88013011c11a80630026002400d800b002e0084104824d03e20154143850d1ad200ac1274055803607c40058021049a0024189820e8057004c00b808d092a06d47c8808f04090026023801b002602dc084824f04da093411a80170026006c01581f1016e44ec107814101ea00241df8dcd0892025c2b88eb6808f07f4122401b812a01642f180138036011c009830100aa06642c98245046a0b2426b401b803601f2009c0630026006c0cc825f010201ec2cc4013808e006c0cc8017049e020413b882f08860a14102840f0c1e004a023c065002e011c033801b06ce01cc19e874e80e7005c02380670d6e1d3a033c04702b607d410282a100360664127808110fd019602385dd008e018c032801b05fa0bc40cc406580ca011c04a801b0332093c040808705aa01ea032c24d00c607c4146800b0042006c023819904c6020419b40478016011c01080590129011e03181f1008e070c143801b00aa0664122824f059e020403f4047803602540cc8017041203e4134824f049a09540408c03071a02340dc806703ca07a41b681b50822110a00dc245003607f411a401b85420194244801b008e09540058021012a096403a820900ce091424d8073107a0932039c1bf03322f0c0f2849b0a8209a412681811bf20dac039852d08321b52032c047002e018c0f8800b003600840da824d011a082200dc01b0541015603280cb0542011c02a82dd036d015614185dd00160264032804703321b4c0b48205048a093c11a87a500a9026600b80650386027405082830332131c1df824505d20b9408c800b04b60a1c150809900d6177412a8c0303ca07a410780f702521e241c6882f0c7e0dac31440a181323964150409d808e19f41888017008e0664127814d01020a3a04cc0650196093204ac00b04b5023600b82c505c203d407e82a480b3016412a407d85f2093a03dc1f501ca0662032c04700ca01d6005838d04b50196005806b00c607c4032825b048a0a0c10482e505d21774039c36b06da066412a8bc303ca07a403380f902dd019600580210499015600b81b51c061f2a005c207001500a60da81ab03aa25b4158401385ea3b3c2a9400b8052124c00985d90015012e7229027005e40ba005c013008e05dc03182b70332002c0f185ce808f06640fa8063064500a62ee8013802e004c03a81f50052178c009402980c6066414287eb03e1004e10380130926146c0234013868a081c014804b0bd2005c1eb810d23ba090c009404b840e124a023c055002d00a6014860b008d00a600b80290d6e395a014c0170096081c014851b00ab02e42f440298096005c01485e88097012c02a81c70096124a02ac1a30925012e2f18199050a15dc00b80750119011e30485e8802f005c1038235043e28242b04017808e015407880650096011c02a827d041e005c10a4069941201b434e405584b6012c10f8055054208246fb824c80cf0a9c1c84055808e005c02c404b8096015412d8047043e093c02c8021049a018c0f887e518060a1c0f18067053a01a4102816903861b4a034cf950332186413840678722096a02ac05500cb012c12d8059a0c607d200dc0550332006c0f381f48037300c00d405580c6061c00dc01b0499012e02382548037028400d4047808e012c10f82350bc6)) (q (ReplayFast.packedGroup 6 0x340be801b0066033c0008061000603f40318013002e015400480c50d7a0014360800708ea1164006817d1876460c60b400d877e02a44e281b307ca049407a80cd05820b4c07682e11a4e0d0454a400781fa04ac848846f08e203bc053883f0041001600080610026124a001c0a90472032c01a40018066033c00b801300a200141df8033000203f4085800900aa005c009846f08e2124c603800d00fa000c003806d05a24122006c2eb0925001e03e800300da413a002c0010012001400f802514122f82002d0270066042c80e80cf002e01540048f8d044a00141448185000202140a5907f029240bc79e8cff022206ec12b834f0ea20dda000c033021600240678055002e004c03180b7012e19cc006807b028e00041128007002a409c2e383df01e604fc07c8142802b00241294007801a00241298033019e005c004800d00f600041128005028e02dc04b867902160154230901d1e7a33fc036828903760d9401d81ad1dfa3b0409d8e450492090c003400d8066042c004805500c6070c006802702f6008c1218239000a00ac80e8efd1e7a3e7c67f801500d20b5c083402b80660b442388082804f070c0048055002e057c0a4802d00ba01bc0254023801a070c0a58033021600240bd82430472001401190271e6e3e6c80b82ff03a603ac0cd8068804700cc004805509060f7a006c06300aa002401190a9016e025c33c86770066042c00b8013038600b4017909108de00340ed833106c5008e0c285c703863bd2004c0330026002406280610d82021407e80491a4a01c434080c908ea11bc24985ff027a038422c821b1d6e128424f8353000500260048033002e042c36d802300560444013804900e6011c4e74049810a045c07e404780661b6c013810b00aa01cc33c803b00ba045c1b18ea7008d00ee07b8364804f130c0bd867700e60212011c0330216032402a90a90492090c02984c309922e8433b807301fa009c11f88b51d6d0026024801700fe00cc02a8013212211bc023800905ee042c36d9031205a406479c852105f613341818c191b76305a004c033008e11d400990910092005c03f80c9206240cc02f80c500c21b0404280fd092600240118d2500e2038460f8cc10075017e36d83251e71012600b807f205d00fe07f85251f0100ee3108c1c806700cc02a80170026018c2489091091a070c200803f00de020c16d804902f601ac02e80d91dea00ec17a40498106015401f806f021a19d433b81c3002642440a58017048605ac124823906160014024805d08ae036422c831f013e076c07d8ea704f20b8c02f8ec31ffa1f643cc8fa080bf132c2348c190b623bfc7ff8f411d8a036c06a815280930b4477c8f9b1e6e40a406d81d3009213340de805f05de3062041c055007e01bc08686770386155c009909102963ce481884cd037a026c121808302d608e47ce830b1df600140e9804901b625d402f871d07461d7c1f28267095a408a04dd03100aa004c031817b1c820b64811805d01b23bd481682f50a4a3a9c7bb406f838602f4078805d00d6390416c902280d70b4416d8e3e807f070c009909100aa40e4817806f007e02f4078805d009500fe03580171e7a06f426a8c1905de00fa037c013212240e402a80632152012c02e80d91dea40d417a85251d4e3de201fcf3d029605ec77e82430472036c5358f9f000a1c540e98049027100d6190831b05a60292019c0130922123405b80970cee19cc01984c108ae02ca019c0170802004c2468491016e00cc01a803f00c6094c0c7403f80aa005c009810f02c6058422b80b1205640cc168903a806b05840374033806a004c2488061028e424400b840100aa02840198243161e03cc124800d03b2259c51340338142015400b80630066171c05a40358026124405b80970ce60624059403383ae0394015403181a64172016c06100c601ec1ff80331202044a00fc19b05922faa004c53f0049000602a8031005a00040688013007d00060008031019e004c071848c800302dc02a8035006200b400f8063012e004c120808b003a091c096803f023200244ec809b03ee12340c4816312b200045204119806a005c1ff80b7012e0074050824b002e01547c680b481c702ac33a8679002e015407180b7006a0ffc01f802d01a203c410c811902c623e41b18243038603dc0eb89588233005c02a80b7018a3e3400f80a1001a05c401740e380aa00fc24840b5801a00ba01fc471002e033c00f8f8d007e124c05b81c3018a41e404e802f004e003201fcf8d08e611bc23880cf006a00b400f8483180e00fc00180a5016a02a400e821b13d902d600b8149019e3e34603801f007e000c05280631f1a301c01f8003001a0764607856107fa30b449b8a0912bd00fe30680b5007d01b6071806d01d100360068296822b00340c94111801a047a004c1a9001104360c5800880c30184004410b801a0842084c00d06d1040e0068b2881fb00340e740f9801a0afa07bc00d026d03c63d1800881d3003448940e7801a2ce2072c00d121d038e0068b5681bb003466540cb801a268a063c00d169101c60388008818b20dc00440bd801a427205cc6b1001102de364800881571abc00440a98d3e0022052c00d070502860068380813b00341c240998d66002204bc6b5001102560068b66811f00345b6408d8a16) (q (ReplayFast.packedGroup 5 0x1a140008363035a05f424a8309004e018c002804d05262ae48368a84800b004c03180051575003e006807a800f001c70f4001801200042ab800d0109000600b80010212023403f811101ce1b6c081800f2152007400c80e50042009c02a82cf006601dc0748f4f20a63eb47e982ff02660b5c0bc400f800204242b48017011a01fc088810306121324261805b159e007c167800d01c90006050800f0056005c254808d0db601fc2b4802f06121324261805b159e00ec000819d006d00ee825904d0a4a3df201bc2670eee1c4c01b82db208e3d0c4ba8f00806f394c70089751bdd00be00b807f003200ba015cc0f001f028400d802b006e1304264867d0d0a003c0174037803600dc0508c73001a2b6c2e581d8806f028401a402fa15200ba01ac08d002e15a436d807f03b1000600080f280670b2c1678e5e800305d4000403184960002016c0b9000100ae0558000804f0904000401d82da000200dc09900010066854801907ae0f5400d86b701260aec05d401b8032000405c859f015900660008019215212f40b6844b08ae037407b82b10eea02e40564019800242a403184bd02ae05b400b8e55125a111c15a819f03560ac4057830f010a02cc01182410c9e336424681a508c20084000801d013a006400d80271ade33ec02c85571c0a00ac711829f1c52013c706402b99f601646848e05005637f400a829b1c760bfc465402b81aa227409a876b0dea0fa4710800721f9009e71b8e1d1c9e389c6ef8a611c0d006600f8025003214947a990111fae3b4c825803101aa1d4a00ccf651f063dc47af80191d4100967d88f552026413476a8a611fb1007e01f905880370b6c00d80271fa23b347a69043004a3eaa00dc2db00363a7c7ae8f0d04c2007a013c5251ea23ebc7ea8ed1208e009606f815105fe0302011c2470001008611b8000803f0544182401b9c1e0b6c7b740158452080c0f98d8e801b022c0004009803a0002003ce1b099e03c46fd400580ea418c4ef4003808a26a2000c003004a25e400040038ade000602a8009002600cc0008061002e031436080cf000600140038f8d030a03f435e80a901924244237800d002a006c1698115017e163c051401b80aa002400080a90026031436086bd0066018407e80cf00060014003909108de003400a8459030a021405282b90366055c670823304e500560ed8685007900360028013006600040308055002e031436080cf0006001c22c846f08ea42440048f8d077e018c07c8de7001a076c24a860301120d0401b85c91465003601980cf00260004030800300aa002400b80c50d820014003806308b211d41df80fd0d7a) (ReplayFast.packedGroup 4 0x18c02a8017000a000c0004005801a001c0018c4d000a256a000c00117ed0016080874300c9000e00280270046001c0018001000e01545f88cf10015000e000800900ce000c2b08bea80070004001898d15c9001600380050e86019c005c055001a2562002c00100aa2fc43f5800100aa2fc40138023001a000c0088a11000a08fc0ee40038002000c50c823f0122204a003c001001a01544818ab315261d0c19f4005810e000600280c700010016006800501020004002802d0051001600d80270042001408d800d0015001600d801700fe006400680850002003c01680c3033e006c261849f09421a142648309002e01fc006800915b6009c010802300260154018800500ae115c24681a506c60f8c230810b035a00e44a38035002a001c13f80d700f2060c375854303764424012804107d23c62003ccfb020a001c02084cd1ba1001e7028015000e098406a878d07d21bd409a836f120d0016000800f005a030c00d84c30d0a0d8c0d680050036132400984572122006c26483bf002e007c5db801d1799007e00d84c9077e0c2400b807f001a002456d8023002601544d6801f05da00ac62a8a4d131a2c22015c01b0056204c5209063012900ae60c8a45011e0a8c00a401f983a316c00ec2cf0085001600d802d0986)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32735 : (runProg 6 (evenMask 217) (s32735,get4 s32735 0) p32735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h79 h80 h84 h85 h94 h100 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32735 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4224,Z7697,(R u1 Z4 1)⟩,⟨(R u84 Z905 84),(R Z5252 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5788 u63 63) u127 127),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2767 u85 85),Z6755,(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4555 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1139 7),Z5369,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5986,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6900,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z456,Z4797,Z456,Z456⟩,⟨Z1359,(R (R Z5498 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2261,Z6220,Z2261,Z2261⟩,⟨Z3384,Z7138,Z3384,Z3384⟩⟩,⟨⟨Z609,(R Z4957 u107 107),Z609,Z609⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R (R Z5671 u63 63) u100 100) u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 Z2541 121),Z6530,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,Z7379,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4276,(R Z7740 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R Z5281 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1897,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1897,Z1897⟩,⟨Z2826,Z6805,Z2826,Z2826⟩⟩,⟨⟨Z270,(R Z4614 u107 107),Z270,Z270⟩,⟨Z1196,Z5395,Z1196,Z1196⟩,⟨(R u121 Z2119 121),Z6026,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6928,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z484,(R Z4844 u100 100),Z484,Z484⟩,⟨Z1391,(R (R Z5550 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2306,Z6360,Z2306,Z2306⟩,⟨Z3443,Z7224,Z3443,Z3443⟩⟩,⟨⟨Z657,(R (R Z5011 u63 63) u127 127),Z657,Z657⟩,⟨(R Z1654 u94 94),(R Z5698 u100 100),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2599 116),Z6580,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3984,(R Z7528 u28 28),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4344,Z7772,(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5302 u63 63) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1931,(R (R Z5849 u63 63) u127 127),Z1931,Z1931⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z6841 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z314 7),Z4666,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,Z5427,Z1235,Z1235⟩,⟨(R Z2183 u110 110),Z6076,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3201 126),(R Z6997 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4871 u107 107),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u84 Z1435 84),(R (R Z5586 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2412,(R Z6412 u28 28),Z2412,Z2412⟩,⟨Z3524,(R Z7256 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z796 80),Z5042,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1715,(R (R Z5737 u63 63) u127 127),Z1715,Z1715⟩,⟨(R u116 Z2647 116),Z6660,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z4042,(R Z7591 u28 28),Z4042,Z4042⟩⟩⟩,⟨⟨⟨Z87,Z4454,Z87,Z87⟩,⟨Z1088,Z5345,Z1088,Z1088⟩,⟨Z1977,(R (R Z5870 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z6866,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4737,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5469,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2245,Z6160,Z2245,Z2245⟩,⟨Z3323,Z7054,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4903 u63 63) u127 127),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5637 u63 63) u127 127),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176),(R Z6468 u85 85),(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u16 16) u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3642,(R Z7320 u85 85),Z3642,Z3642⟩⟩,⟨⟨(R Z859 u85 85),(R Z5210 u100 100),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1760 u100 100),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2703 116),Z6727,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨(R Z4088 u107 107),(R Z7639 u85 85),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4239,Z7705,(R u1 Z10 1)⟩,⟨Z909,Z5264,Z909,Z909⟩,⟨Z1827,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1827,Z1827⟩,⟨(R u126 Z2800 126),Z6760,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4578,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z5374,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2070 104),Z5994,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6906,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z467,Z4816,Z467,Z467⟩,⟨Z1372,(R (R Z5507 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2266,Z6244,Z2266,Z2266⟩,⟨Z3390,(R Z7178 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z623,Z4969,Z623,Z623⟩,⟨Z1606,(R (R Z5677 u100 100) u107 107),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z6542 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3821,Z7494,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4290,(R Z7745 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z998 84),Z5285,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,Z5828,Z1902,Z1902⟩,⟨(R Z2851 u63 63),Z6815,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z292,(R (R (R Z4620 u63 63) u107 107) u127 127),Z292,Z292⟩,⟨(R Z1203 u20 20),Z5401,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,Z6040,Z2136,Z2136⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z6959 u85 85),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z488,(R (R (R Z4848 u63 63) u100 100) u127 127),Z488,Z488⟩,⟨(R u84 Z1422 84),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6370,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3488,(R Z7234 u85 85),Z3488,Z3488⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R Z5020 u63 63) u127 127),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1672 1),(R (R (R Z5706 u63 63) u100 100) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2625,Z6600,Z2625,Z2625⟩,⟨Z3996,Z7542,Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4390,Z7781,(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5309 u63 63) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z5854,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z6847 u28 28),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4691 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R (R Z5442 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u110 110),Z6100,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3302 126),Z7005,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4876,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1439,Z5604,Z1439,Z1439⟩,⟨(R Z2427 u63 63),Z6422,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3547,Z7265,Z3547,Z3547⟩⟩,⟨⟨(R u80 (R (R Z805 u72 72) u79 79) 80),Z5047,(R u80 (R (R Z805 u72 72) u79 79) 80),(R u80 (R (R Z805 u72 72) u79 79) 80)⟩,⟨Z1726,Z5743,Z1726,Z1726⟩,⟨Z2655,Z6692,Z2655,Z2655⟩,⟨Z4056,Z7597,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4482 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5353 u100 100),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z5956,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),Z6885,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4750 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,(R Z5475 u107 107),Z1322,Z1322⟩,⟨Z2249,Z6184,Z2249,Z2249⟩,⟨Z3351,(R Z7095 u85 85),Z3351,Z3351⟩⟩,⟨⟨Z582,Z4931,Z582,Z582⟩,⟨Z1554,Z5643,Z1554,Z1554⟩,⟨(R u104 (R u80 Z2489 80) 104),(R Z6484 u85 85),(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3649,(R (R Z7333 u28 28) u85 85),Z3649,Z3649⟩⟩,⟨⟨Z884,Z5218,Z884,Z884⟩,⟨Z1765,Z5772,Z1765,Z1765⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6735,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z4116,(R (R Z7651 u28 28) u85 85),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4251 u63 63) u127 127),Z7719,(R u1 Z15 1)⟩,⟨(R Z938 u20 20),Z5270,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1873,(R Z5803 u107 107),Z1873,Z1873⟩,⟨(R u126 Z2809 126),(R Z6769 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4591 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z5380,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),Z6002,(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨(R u57 Z3020 57),Z6914,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z473,Z4827,Z473,Z473⟩,⟨Z1378,(R (R Z5523 u100 100) u107 107),Z1378,Z1378⟩,⟨Z2287,Z6260,Z2287,Z2287⟩,⟨Z3418,(R Z7203 u85 85),Z3418,Z3418⟩⟩,⟨⟨Z635,Z4985,Z635,Z635⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5689 u100 100),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,(R Z6554 u28 28),Z2560,Z2560⟩,⟨Z3854,(R Z7508 u85 85),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4306,(R Z7751 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),(R (R Z5291 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1911,(R (R Z5834 u63 63) u127 127),Z1911,Z1911⟩,⟨(R Z2872 u127 127),Z6830,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z296 u72 72),Z4633,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1212,Z5406,Z1212,Z1212⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6058,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u116 Z3115 116),(R (R Z6972 u28 28) u85 85),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z492,Z4860,Z492,Z492⟩,⟨Z1427,(R (R Z5571 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2336,Z6380,Z2336,Z2336⟩,⟨Z3500,Z7244,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z689 80),(R Z5025 u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1695 65),Z5715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6620,Z2632,Z2632⟩,⟨Z4011,Z7561,Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4402,Z7795,(R u65 Z64 65)⟩,⟨Z1032,(R Z5315 u100 100),Z1032,Z1032⟩,⟨Z1956,(R (R Z5859 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u104 Z2920 104),Z6852,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z4709,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R u121 Z1271 121),(R Z5448 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,(R Z6124 u85 85),Z2200,Z2200⟩,⟨(R u126 Z3306 126),Z7019,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z555,Z4887,Z555,Z555⟩,⟨Z1458,Z5615,Z1458,Z1458⟩,⟨(R (R Z2451 u79 79) u127 127),Z6440,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3609,Z7275,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R (R Z809 u72 72) u79 79) 80),Z5054,(R u80 (R (R Z809 u72 72) u79 79) 80),(R u80 (R (R Z809 u72 72) u79 79) 80)⟩,⟨Z1743,(R (R Z5749 u63 63) u127 127),Z1743,Z1743⟩,⟨Z2659,Z6714,Z2659,Z2659⟩,⟨Z4064,Z7612,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4518 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z5358 u100 100),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5964,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2953 121),Z6890,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4777,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,Z5486,Z1338,Z1338⟩,⟨Z2253,(R Z6196 u28 28),Z2253,Z2253⟩,⟨Z3357,(R Z7109 u85 85),Z3357,Z3357⟩⟩,⟨⟨Z587,(R (R Z4936 u63 63) u127 127),Z587,Z587⟩,⟨Z1574,(R (R Z5652 u63 63) u127 127),Z1574,Z1574⟩,⟨(R u80 Z2499 80),Z6500,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3665,Z7349,Z3665,Z3665⟩⟩,⟨⟨(R u84 Z892 84),Z5227,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1771,(R (R Z5778 u63 63) u127 127),Z1771,Z1771⟩,⟨Z2735,Z6740,Z2735,Z2735⟩,⟨Z4192,(R Z7659 u85 85),Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4262,(R Z7734 u28 28),(R u65 Z19 65)⟩,⟨(R u84 Z944 84),(R (R Z5276 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1888,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1888,Z1888⟩,⟨(R u126 Z2816 126),Z6795,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z265,(R Z4598 u107 107),Z265,Z265⟩,⟨(R u71 Z1175 71),(R Z5386 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6014,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6921,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z480,(R (R Z4840 u100 100) u107 107),Z480,Z480⟩,⟨Z1386,(R Z5542 u107 107),Z1386,Z1386⟩,⟨(R (R Z2292 u100 100) u107 107),Z6284,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3427,Z7212,Z3427,Z3427⟩⟩,⟨⟨(R Z649 u79 79),(R (R (R Z5001 u63 63) u100 100) u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u80 Z1642 80),(R Z5694 u100 100),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6566 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3974,Z7518,Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z35,Z4328,(R Z7763 u28 28),Z35⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5297 u63 63) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1921,Z5841,Z1921,Z1921⟩,⟨(R Z2876 u127 127),Z6836,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4647 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1221 84),(R (R Z5414 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2164,Z6068,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6982 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z515,Z4866,Z515,Z515⟩,⟨(R u84 Z1431 84),(R (R Z5580 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2345 u110 110),(R Z6404 u85 85),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3506,(R Z7250 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),Z5036,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5730,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2642 116),Z6642,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z4020,(R Z7578 u28 28),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4420 u63 63) u127 127),Z7819,(R u65 Z68 65)⟩,⟨Z1076,Z5323,Z1076,Z1076⟩,⟨(R u104 Z1963 104),Z5864,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2924 104),Z6859,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z387,(R (R Z4727 u63 63) u127 127),Z387,Z387⟩,⟨(R u121 Z1279 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u171 171),Z6136,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3319,(R Z7041 u85 85),Z3319,Z3319⟩⟩,⟨⟨Z574,(R (R Z4893 u63 63) u127 127),Z574,Z574⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5628,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z6456 u28 28) u85 85),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3632,(R Z7308 u85 85),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z840 65),Z5202,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R Z5756 u107 107),Z1756,Z1756⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6720,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z4082,Z7627,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4540,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1129,Z5363,Z1129,Z1129⟩,⟨(R u71 Z2018 71),Z5978,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z6894,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z446,(R Z4787 u100 100),Z446,Z446⟩,⟨Z1352,Z5494,Z1352,Z1352⟩,⟨Z2257,Z6206,Z2257,Z2257⟩,⟨Z3375,(R Z7129 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z591 80),Z4948,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1580,(R Z5665 u100 100),Z1580,Z1580⟩,⟨(R u57 Z2512 57),Z6512,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3729,(R Z7358 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u84 Z901 84),Z5245,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1791,Z5784,Z1791,Z1791⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6748,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4214,(R Z7690 u28 28),Z4214,Z4214⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4228,Z7699,(R u1 Z5 1)⟩,⟨(R u84 Z906 84),(R Z5254 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1817 u107 107),(R Z5792 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2769 u85 85),Z6756,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4556 u107 107),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1141 7),Z5371,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2058 104),Z5988,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2962 121),Z6901,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,(R (R Z4798 u63 63) u127 127),Z459,Z459⟩,⟨Z1360,(R (R Z5502 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2262,Z6224,Z2262,Z2262⟩,⟨Z3385,Z7141,Z3385,Z3385⟩⟩,⟨⟨Z615,Z4960,Z615,Z615⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5673 u100 100) u107 107),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u121 Z2542 121),Z6532,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3757,Z7394,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4283,(R Z7741 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z952 84),(R Z5282 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1898,(R (R Z5822 u63 63) u127 127),Z1898,Z1898⟩,⟨Z2837,Z6807,Z2837,Z2837⟩⟩,⟨⟨Z272,(R Z4616 u107 107),Z272,Z272⟩,⟨Z1197,(R (R Z5396 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u121 Z2126 121),Z6028,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6949 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z485,(R Z4845 u100 100),Z485,Z485⟩,⟨Z1392,(R Z5552 u107 107),Z1392,Z1392⟩,⟨Z2308,(R Z6362 u28 28),Z2308,Z2308⟩,⟨Z3445,(R Z7227 u85 85),Z3445,Z3445⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5013,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1659,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1659,Z1659⟩,⟨(R u116 Z2602 116),Z6586,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3986,(R Z7530 u28 28),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4348,Z7776,(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5303,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z5851 u63 63) u127 127),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z6842 u28 28),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4672 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),Z5429,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2185 u110 110),Z6080,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3204 126),(R Z6998 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4872 u107 107),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1436,(R (R Z5589 u100 100) u107 107),Z1436,Z1436⟩,⟨Z2414,Z6416,Z2414,Z2414⟩,⟨Z3525,Z7258,Z3525,Z3525⟩⟩,⟨⟨(R u80 Z797 80),Z5043,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1718,Z5739,Z1718,Z1718⟩,⟨(R u116 Z2649 116),Z6664,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z4044,(R Z7593 u28 28),Z4044,Z4044⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4467 u63 63) u127 127),Z88,Z88⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5346,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),(R (R Z5871 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6870,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4741,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5471,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2246,Z6168,Z2246,Z2246⟩,⟨Z3324,Z7057,Z3324,Z3324⟩⟩,⟨⟨(R u80 Z579 80),Z4921,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5639,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u104 Z2485 104),(R Z6472 u85 85),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3644,(R Z7322 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z864,(R Z5213 u107 107),Z864,Z864⟩,⟨(R Z1761 u100 100),Z5766,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6728,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z4092,(R (R Z7644 u28 28) u85 85),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4240,Z7708,(R u1 Z11 1)⟩,⟨Z910,Z5266,Z910,Z910⟩,⟨Z1833,(R Z5798 u107 107),Z1833,Z1833⟩,⟨(R u126 Z2803 126),Z6761,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4584,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5375,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),Z5996,(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6907 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z469,(R Z4817 u107 107),Z469,Z469⟩,⟨Z1373,(R (R Z5508 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2280,(R Z6248 u85 85),Z2280,Z2280⟩,⟨Z3412,Z7179,Z3412,Z3412⟩⟩,⟨⟨Z625,Z4977,Z625,Z625⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5678 u100 100) u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2550 121),(R Z6544 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3823,(R (R Z7502 u28 28) u85 85),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4291,(R Z7747 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z999 84),Z5287,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1903,(R (R Z5831 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2852,(R Z6818 u85 85),Z2852,Z2852⟩⟩,⟨⟨Z293,Z4623,Z293,Z293⟩,⟨(R Z1205 u20 20),(R (R Z5402 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2145,Z6048,Z2145,Z2145⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6961 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z489,Z4849,Z489,Z489⟩,⟨Z1423,Z5562,Z1423,Z1423⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6372,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3489,(R Z7235 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z679 80),(R Z5022 u107 107),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2626,Z6602,Z2626,Z2626⟩,⟨Z3998,Z7546,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4391,Z7783,(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5310,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u104 Z1951 104),Z5855,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u104 Z2912 104),Z6848,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u71 Z328 71),Z4693,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),(R (R Z5445 u100 100) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,Z6104,Z2194,Z2194⟩,⟨(R u126 Z3303 126),Z7012,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z546,Z4877,Z546,Z546⟩,⟨(R u84 Z1440 84),Z5606,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2429,Z6424,Z2429,Z2429⟩,⟨Z3550,Z7268,Z3550,Z3550⟩⟩,⟨⟨(R u80 (R (R Z806 u72 72) u79 79) 80),(R (R Z5050 u63 63) u127 127),(R u80 (R (R Z806 u72 72) u79 79) 80),(R u80 (R (R Z806 u72 72) u79 79) 80)⟩,⟨Z1729,Z5745,Z1729,Z1729⟩,⟨Z2656,Z6698,Z2656,Z2656⟩,⟨Z4058,Z7601,Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4486 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R (R Z5354 u100 100) u107 107),Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z5958,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),Z6887,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4772 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R Z5479 u107 107),Z1328,Z1328⟩,⟨Z2250,(R Z6188 u85 85),Z2250,Z2250⟩,⟨Z3352,(R Z7097 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z583 80),Z4932,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1555,Z5645,Z1555,Z1555⟩,⟨(R u80 Z2490 80),(R Z6492 u85 85),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3651,(R Z7334 u85 85),Z3651,Z3651⟩⟩,⟨⟨(R Z885 u20 20),Z5219,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1767,(R (R Z5773 u63 63) u127 127),Z1767,Z1767⟩,⟨Z2719,Z6737,Z2719,Z2719⟩,⟨(R (R Z4118 u63 63) u127 127),(R Z7652 u85 85),(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4252 u63 63) u127 127),Z7727,(R u1 Z16 1)⟩,⟨(R Z940 u20 20),Z5271,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1876,(R Z5804 u107 107),Z1876,Z1876⟩,⟨(R u126 Z2812 126),Z6772,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4592 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5381 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),Z6004,(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨(R u57 Z3021 57),Z6918,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z476,(R (R Z4837 u63 63) u127 127),Z476,Z476⟩,⟨Z1379,(R Z5526 u100 100),Z1379,Z1379⟩,⟨(R (R Z2289 u100 100) u107 107),Z6264,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3422,Z7204,Z3422,Z3422⟩⟩,⟨⟨Z644,Z4989,Z644,Z644⟩,⟨Z1637,(R Z5691 u100 100),Z1637,Z1637⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6556 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3866,(R Z7512 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4308,(R Z7753 u28 28),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5292,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1914,(R (R Z5836 u63 63) u127 127),Z1914,Z1914⟩,⟨(R Z2873 u127 127),Z6831,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z297 u72 72),Z4634,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u84 Z1213 84),(R (R Z5407 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6060,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨(R u116 Z3117 116),(R Z6973 u85 85),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z497,Z4861,Z497,Z497⟩,⟨(R u84 Z1428 84),Z5575,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2339,Z6386,Z2339,Z2339⟩,⟨Z3501,Z7245,Z3501,Z3501⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5027 u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),(R (R Z5716 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2634 u52 52) u179 179),Z6632,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨Z4012,(R Z7567 u85 85),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4416,Z7799,(R u65 Z65 65)⟩,⟨Z1044,Z5317,Z1044,Z1044⟩,⟨Z1957,Z5860,Z1957,Z1957⟩,⟨(R u116 (R u104 Z2921 104) 116),Z6853,(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4716,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R Z5450 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2206,Z6126,Z2206,Z2206⟩,⟨(R Z3315 u127 127),Z7023,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z561,(R (R Z4888 u63 63) u127 127),Z561,Z561⟩,⟨Z1459,(R (R Z5616 u63 63) u127 127),Z1459,Z1459⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6448,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3610,Z7279,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5055 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R (R Z5752 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2665,Z6715,Z2665,Z2665⟩,⟨Z4068,Z7614,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4519 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1126 u85 85) u94 94),(R Z5359 u100 100),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5968,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2954 121),(R Z6891 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z436,Z4782,Z436,Z436⟩,⟨(R Z1339 u94 94),(R (R Z5487 u63 63) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2254,Z6200,Z2254,Z2254⟩,⟨Z3359,Z7119,Z3359,Z3359⟩⟩,⟨⟨Z588,Z4941,Z588,Z588⟩,⟨(R Z1577 u63 63),(R Z5661 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u104 (R u80 Z2500 80) 104),Z6502,(R u104 (R u80 Z2500 80) 104),(R u104 (R u80 Z2500 80) 104)⟩,⟨Z3666,(R Z7353 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u84 Z894 84),Z5231,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1773,Z5779,Z1773,Z1773⟩,⟨Z2738,Z6741,Z2738,Z2738⟩,⟨Z4196,(R Z7669 u85 85),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4271,(R Z7735 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z945 84),(R Z5277 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1893,(R Z5812 u107 107),Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z6799,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,(R Z4599 u107 107),Z267,Z267⟩,⟨(R Z1177 u85 85),(R Z5388 u107 107),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u57 Z2095 57),Z6016,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R Z6922 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z481,(R Z4841 u100 100),Z481,Z481⟩,⟨Z1388,Z5545,Z1388,Z1388⟩,⟨(R (R Z2293 u100 100) u107 107),Z6292,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3428,(R Z7217 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z650,Z5002,Z650,Z650⟩,⟨(R u80 Z1649 80),(R Z5695 u100 100),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2589 116),(R Z6568 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3975,(R Z7523 u28 28),Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4332,(R Z7765 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),Z5298,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1922,(R (R Z5842 u63 63) u127 127),Z1922,Z1922⟩,⟨(R Z2877 u127 127),Z6838,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4648 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1223,(R (R Z5416 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2166,Z6070,Z2166,Z2166⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6983,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z518,(R (R Z4867 u63 63) u127 127),Z518,Z518⟩,⟨Z1432,(R (R Z5583 u63 63) u127 127),Z1432,Z1432⟩,⟨(R Z2346 u110 110),Z6406,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3517,(R Z7251 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),Z5038,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R Z5731 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2644 116),Z6644,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z4022,(R Z7588 u28 28),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4430,Z7827,(R u65 Z69 65)⟩,⟨Z1077,(R (R Z5326 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u104 Z1966 104),(R (R Z5865 u63 63) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2939 57),Z6860,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4729 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5464 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6142,Z2242,Z2242⟩,⟨Z3320,(R Z7043 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z575,(R (R Z4897 u63 63) u127 127),Z575,Z575⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5631 u63 63) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z6460 u85 85),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3633,Z7309,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z845 65),Z5204,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R Z5757 u107 107),Z1757,Z1757⟩,⟨(R u116 Z2697 116),Z6723,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z4083,(R (R Z7633 u28 28) u85 85),Z4083,Z4083⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4551 u63 63) u127 127),Z163,Z163⟩,⟨(R u7 Z1132 7),(R Z5364 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5980,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),Z6895,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z450,(R Z4790 u107 107),Z450,Z450⟩,⟨Z1353,Z5495,Z1353,Z1353⟩,⟨Z2258,Z6208,Z2258,Z2258⟩,⟨Z3376,(R Z7130 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z596,Z4950,Z596,Z596⟩,⟨Z1584,(R Z5668 u100 100),Z1584,Z1584⟩,⟨(R u57 Z2515 57),Z6518,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3732,(R Z7359 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5246 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5785 u63 63) u127 127),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2746,Z6750,Z2746,Z2746⟩,⟨Z4216,(R Z7693 u28 28),Z4216,Z4216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4230,Z7701,(R u1 Z6 1)⟩,⟨Z907,(R Z5256 u100 100),Z907,Z907⟩,⟨Z1820,(R Z5793 u107 107),Z1820,Z1820⟩,⟨(R Z2770 u85 85),Z6757,(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z4559,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u7 Z1143 7),(R (R Z5372 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2059 104),(R Z5990 u28 28),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2963 121),Z6903,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z462,Z4811,Z462,Z462⟩,⟨Z1361,Z5504,Z1361,Z1361⟩,⟨Z2264,Z6232,Z2264,Z2264⟩,⟨Z3386,Z7154,Z3386,Z3386⟩⟩,⟨⟨Z620,Z4964,Z620,Z620⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5674 u100 100) u107 107),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2544 121),(R Z6536 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3818,(R Z7489 u85 85),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4284,(R Z7742 u28 28),(R u65 Z25 65)⟩,⟨Z969,(R Z5283 u107 107),Z969,Z969⟩,⟨Z1899,Z5824,Z1899,Z1899⟩,⟨Z2848,(R Z6808 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z290,(R (R (R Z4618 u63 63) u107 107) u127 127),Z290,Z290⟩,⟨Z1198,Z5397,Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z6030,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z6950,Z3071,Z3071⟩⟩,⟨⟨Z486,(R Z4846 u100 100),Z486,Z486⟩,⟨Z1393,(R Z5553 u107 107),Z1393,Z1393⟩,⟨Z2310,(R Z6364 u28 28),Z2310,Z2310⟩,⟨Z3446,(R (R Z7228 u28 28) u85 85),Z3446,Z3446⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5017,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),(R Z5703 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z6588,Z2611,Z2611⟩,⟨Z3988,Z7531,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4356,Z7778,(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),(R (R Z5306 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z5852 u63 63) u127 127),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2905 116),(R Z6844 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4686,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R (R Z5430 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2186,Z6086,Z2186,Z2186⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7000 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4874 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1437 84),(R Z5591 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2423,Z6418,Z2423,Z2423⟩,⟨Z3545,Z7261,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z800 80),Z5045,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨Z2651,Z6672,Z2651,Z2651⟩,⟨(R (R Z4048 u63 63) u127 127),(R Z7594 u28 28),(R (R Z4048 u63 63) u127 127),(R (R Z4048 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4470 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5350,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),(R (R Z5872 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6878,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4742 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5472 u63 63) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2247,Z6172,Z2247,Z2247⟩,⟨Z3325,(R Z7083 u85 85),Z3325,Z3325⟩⟩,⟨⟨Z580,Z4926,Z580,Z580⟩,⟨(R Z1499 u85 85),Z5641,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u80 Z2487 80),(R Z6478 u85 85),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3645,Z7328,Z3645,Z3645⟩⟩,⟨⟨Z873,Z5214,Z873,Z873⟩,⟨(R Z1762 u100 100),(R (R Z5767 u63 63) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6731,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z4100,(R (R Z7648 u28 28) u85 85),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4246,Z7714,(R u1 Z13 1)⟩,⟨Z915,(R (R Z5267 u63 63) u127 127),Z915,Z915⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),(R Z5800 u107 107),(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,⟨(R u126 Z2806 126),Z6766,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4588 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z5377,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),Z5998,(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6910,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z470,Z4824,Z470,Z470⟩,⟨Z1374,(R Z5509 u100 100),Z1374,Z1374⟩,⟨Z2281,Z6252,Z2281,Z2281⟩,⟨Z3413,Z7181,Z3413,Z3413⟩⟩,⟨⟨Z631,Z4980,Z631,Z631⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2551 121),(R Z6546 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3824,(R Z7503 u85 85),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4299,(R Z7748 u28 28),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5288,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1905,Z5832,Z1905,Z1905⟩,⟨Z2863,(R Z6822 u85 85),Z2863,Z2863⟩⟩,⟨⟨(R Z294 u72 72),Z4624,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1207 u20 20),Z5403,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2151,Z6052,Z2151,Z2151⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z6964,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z490,(R (R Z4858 u63 63) u127 127),Z490,Z490⟩,⟨Z1424,(R (R Z5565 u63 63) u127 127),Z1424,Z1424⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6374,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3491,(R Z7238 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u80 Z680 80),(R Z5023 u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1692 65),Z5713,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2630,Z6614,Z2630,Z2630⟩,⟨(R Z4002 u100 100),Z7548,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4392,Z7791,(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),(R (R Z5311 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1953 104),(R (R Z5856 u63 63) u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u104 Z2914 104),Z6849,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z329 71),Z4695,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1268 121),(R Z5446 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z6120,Z2196,Z2196⟩,⟨(R u126 Z3304 126),Z7016,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z548,Z4878,Z548,Z548⟩,⟨Z1443,(R (R Z5607 u63 63) u127 127),Z1443,Z1443⟩,⟨(R (R Z2449 u79 79) u107 107),Z6428,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3606,Z7272,Z3606,Z3606⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z5052,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨Z1734,(R (R Z5746 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2657,Z6708,Z2657,Z2657⟩,⟨Z4059,Z7605,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4498 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R Z5356 u100 100),Z1121,Z1121⟩,⟨(R u7 Z1997 7),Z5960,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6888,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4774,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u94 94),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2251,Z6192,Z2251,Z2251⟩,⟨Z3353,Z7099,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z584 80),Z4933,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1556,(R (R Z5646 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u104 Z2497 104),(R Z6494 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3661,Z7344,Z3661,Z3661⟩⟩,⟨⟨(R Z887 u20 20),Z5220,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1768,Z5776,Z1768,Z1768⟩,⟨Z2731,(R Z6738 u28 28),Z2731,Z2731⟩,⟨(R (R Z4119 u63 63) u127 127),(R Z7654 u85 85),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4256,Z7729,(R u1 Z17 1)⟩,⟨(R Z942 u20 20),Z5273,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1879,(R Z5805 u107 107),Z1879,Z1879⟩,⟨(R u126 Z2813 126),Z6775,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5384 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z6919,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z478,(R Z4838 u100 100),Z478,Z478⟩,⟨Z1384,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1384,Z1384⟩,⟨(R (R Z2290 u100 100) u107 107),Z6268,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3424,Z7208,Z3424,Z3424⟩⟩,⟨⟨(R Z646 u79 79),(R Z4999 u100 100),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u80 Z1638 80),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6558 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z3868,Z7513,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4310 u63 63) u127 127),(R Z7755 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),Z5294,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1919,(R (R Z5837 u63 63) u127 127),Z1919,Z1919⟩,⟨Z2874,Z6832,Z2874,Z2874⟩⟩,⟨⟨Z298,Z4636,Z298,Z298⟩,⟨(R u84 Z1215 84),(R (R Z5411 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6062 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3120,(R Z6976 u85 85),Z3120,Z3120⟩⟩,⟨⟨Z503,Z4863,Z503,Z503⟩,⟨(R u84 Z1429 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2342 u110 110),Z6392,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3503,(R Z7248 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5722 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2635 u52 52) u179 179),Z6638,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨(R Z4014 u107 107),(R (R Z7568 u28 28) u85 85),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4418 u63 63) u127 127),Z7800,(R u65 Z66 65)⟩,⟨Z1046,Z5320,Z1046,Z1046⟩,⟨Z1960,(R (R Z5861 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u116 Z2922 116),Z6855,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4719 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6128,Z2207,Z2207⟩,⟨Z3317,Z7031,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),Z4889,(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1461,(R Z5618 u107 107),Z1461,Z1461⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z6452 u85 85),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3611,Z7287,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5056 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R Z5753 u107 107),Z1746,Z1746⟩,⟨(R u116 Z2693 116),Z6717,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨(R Z4074 u100 100),Z7615,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨Z141,Z4528,Z141,Z141⟩,⟨(R (R Z1127 u85 85) u94 94),(R Z5361 u100 100),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5974,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2955 121),Z6892,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,(R (R Z4783 u63 63) u127 127),Z440,Z440⟩,⟨(R Z1340 u94 94),Z5492,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2255,Z6202,Z2255,Z2255⟩,⟨Z3372,Z7120,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z589 80),Z4944,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1578 u63 63),(R (R (R Z5662 u63 63) u100 100) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2507,Z6506,Z2507,Z2507⟩,⟨Z3670,(R Z7354 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z897,Z5233,Z897,Z897⟩,⟨Z1787,Z5781,Z1787,Z1787⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6744,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4197,(R Z7672 u85 85),Z4197,Z4197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4274,(R Z7737 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z947 84),(R Z5278 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1894,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1894,Z1894⟩,⟨Z2821,Z6800,Z2821,Z2821⟩⟩,⟨⟨Z268,(R Z4602 u107 107),Z268,Z268⟩,⟨Z1182,(R (R (R Z5389 u63 63) u107 107) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z6018,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z6923,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z482,(R Z4842 u100 100),Z482,Z482⟩,⟨Z1389,Z5547,Z1389,Z1389⟩,⟨(R Z2294 u100 100),Z6352,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3430,Z7220,Z3430,Z3430⟩⟩,⟨⟨(R Z651 u79 79),Z5008,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u80 Z1651 80),(R Z5696 u100 100),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2590 116),Z6572,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3976,(R Z7524 u28 28),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4336 u107 107),(R Z7767 u28 28),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5299,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1923,(R (R Z5846 u63 63) u127 127),Z1923,Z1923⟩,⟨Z2878,(R Z6839 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z306 7),Z4654,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1226 84),(R (R Z5417 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2171,Z6072,Z2171,Z2171⟩,⟨(R u126 Z3195 126),Z6985,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z519,(R Z4868 u107 107),Z519,Z519⟩,⟨Z1433,Z5584,Z1433,Z1433⟩,⟨Z2401,Z6408,Z2401,Z2401⟩,⟨Z3519,(R Z7253 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),Z5040,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,Z5734,Z1706,Z1706⟩,⟨(R u116 Z2645 116),Z6652,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z4024,(R Z7589 u28 28),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4434 u107 107),Z7837,(R u65 Z70 65)⟩,⟨Z1079,Z5330,Z1079,Z1079⟩,⟨Z1969,(R (R Z5868 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u57 Z2940 57),Z6863,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4731 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z5466,Z1288,Z1288⟩,⟨Z2243,Z6144,Z2243,Z2243⟩,⟨Z3321,Z7044,Z3321,Z3321⟩⟩,⟨⟨Z576,Z4899,Z576,Z576⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5634,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176),(R Z6462 u85 85),(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176),(R (R (R (R (R Z2478 u16 16) u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3639,Z7313,Z3639,Z3639⟩⟩,⟨⟨(R u65 Z847 65),Z5206,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R Z5758 u107 107),Z1758,Z1758⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6724,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z4084,(R Z7634 u85 85),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4552 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),Z5366,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),(R Z5982 u85 85),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2959 121),Z6897,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z452,Z4791,Z452,Z452⟩,⟨Z1355,Z5496,Z1355,Z1355⟩,⟨Z2259,Z6212,Z2259,Z2259⟩,⟨Z3378,(R Z7133 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z599,(R (R Z4951 u63 63) u127 127),Z599,Z599⟩,⟨Z1590,(R Z5669 u100 100),Z1590,Z1590⟩,⟨(R u57 Z2518 57),Z6520,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3752,Z7366,Z3752,Z3752⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5249 u100 100) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1814 u100 100),Z5786,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2748,Z6753,Z2748,Z2748⟩,⟨(R Z4218 u107 107),(R Z7694 u28 28),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4232,Z7702,(R u1 Z7 1)⟩,⟨Z908,(R (R (R Z5257 u63 63) u100 100) u127 127),Z908,Z908⟩,⟨Z1822,(R Z5794 u107 107),Z1822,Z1822⟩,⟨(R Z2771 u85 85),Z6758,(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨Z194,Z4564,Z194,Z194⟩,⟨(R u7 Z1145 7),(R Z5373 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2064 104),(R Z5992 u28 28),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u121 Z2964 121),(R Z6905 u85 85),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z464,(R (R Z4812 u63 63) u127 127),Z464,Z464⟩,⟨Z1368,(R (R Z5505 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2265,Z6240,Z2265,Z2265⟩,⟨Z3388,(R Z7176 u85 85),Z3388,Z3388⟩⟩,⟨⟨Z621,(R (R Z4965 u63 63) u127 127),Z621,Z621⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5676 u100 100) u107 107),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6538 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3820,(R Z7491 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4288,(R Z7744 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1900,(R (R Z5827 u63 63) u127 127),Z1900,Z1900⟩,⟨(R Z2850 u63 63),Z6812,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z291,(R (R (R Z4619 u63 63) u107 107) u127 127),Z291,Z291⟩,⟨Z1202,Z5399,Z1202,Z1202⟩,⟨(R Z2131 u107 107),Z6032,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z6955,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z487,(R Z4847 u100 100),Z487,Z487⟩,⟨Z1421,(R Z5557 u107 107),Z1421,Z1421⟩,⟨Z2313,Z6368,Z2313,Z2313⟩,⟨Z3447,(R Z7232 u85 85),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5019,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),(R (R (R Z5704 u63 63) u100 100) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6592,Z2613,Z2613⟩,⟨Z3992,Z7535,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4364,Z7779,(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5308,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5853,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2909 116),(R Z6845 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4688,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1245 57),(R Z5431 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2187 u110 110),Z6092,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3301 126),Z7001,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R (R (R Z4875 u63 63) u107 107) u127 127),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R u84 Z1438 84),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2425 u63 63),Z6420,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3546,Z7262,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z803 80),(R (R Z5046 u63 63) u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1724,(R (R Z5742 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2652,Z6690,Z2652,Z2652⟩,⟨Z4055,(R Z7596 u28 28),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4478 u100 100) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5351 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),Z5954,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6884,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z422 65),Z4749,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,(R Z5474 u107 107),Z1317,Z1317⟩,⟨Z2248,Z6180,Z2248,Z2248⟩,⟨Z3326,Z7084,Z3326,Z3326⟩⟩,⟨⟨Z581,Z4927,Z581,Z581⟩,⟨Z1553,(R (R Z5642 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u104 Z2488 104),(R Z6480 u85 85),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3647,(R Z7332 u85 85),Z3647,Z3647⟩⟩,⟨⟨Z882,Z5215,Z882,Z882⟩,⟨(R Z1764 u100 100),Z5770,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6734,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z4108,(R (R Z7649 u28 28) u85 85),Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4248,Z7715,(R u1 Z14 1)⟩,⟨Z917,(R Z5268 u107 107),Z917,Z917⟩,⟨Z1871,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1871,Z1871⟩,⟨(R u126 Z2807 126),Z6768,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4590 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z5378,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R Z2080 u72 72) 104),Z6000,(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6913,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z472,(R (R Z4825 u63 63) u127 127),Z472,Z472⟩,⟨Z1375,Z5517,Z1375,Z1375⟩,⟨Z2284,(R Z6256 u28 28),Z2284,Z2284⟩,⟨Z3415,Z7185,Z3415,Z3415⟩⟩,⟨⟨Z632,Z4984,Z632,Z632⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R Z5686 u63 63) u100 100) u127 127),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2556,(R Z6548 u28 28),Z2556,Z2556⟩,⟨Z3825,(R Z7505 u85 85),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4300,(R Z7750 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z1001 84),Z5290,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1909,Z5833,Z1909,Z1909⟩,⟨Z2864,(R Z6829 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R Z295 u72 72),Z4632,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u84 Z1209 84),Z5404,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6056 u85 85),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u116 Z3106 116),(R Z6971 u85 85),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z491,(R Z4859 u107 107),Z491,Z491⟩,⟨(R u84 Z1425 84),Z5570,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2332,Z6376,Z2332,Z2332⟩,⟨Z3498,Z7241,Z3498,Z3498⟩⟩,⟨⟨Z683,(R Z5024 u107 107),Z683,Z683⟩,⟨(R u65 Z1694 65),Z5714,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2631,Z6618,Z2631,Z2631⟩,⟨Z4010,Z7549,Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4396,Z7793,(R u65 Z63 65)⟩,⟨Z1030,(R (R Z5312 u63 63) u127 127),Z1030,Z1030⟩,⟨(R u104 Z1954 104),Z5858,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6850,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4707 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),(R Z5447 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,(R Z6122 u85 85),Z2198,Z2198⟩,⟨(R u126 Z3305 126),Z7018,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z550,(R (R Z4882 u63 63) u127 127),Z550,Z550⟩,⟨Z1447,Z5610,Z1447,Z1447⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6434,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3608,Z7274,Z3608,Z3608⟩⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),(R (R Z5053 u63 63) u127 127),(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨Z1737,Z5748,Z1737,Z1737⟩,⟨Z2658,Z6713,Z2658,Z2658⟩,⟨Z4060,Z7608,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5357 u100 100),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5962,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2952 121),(R Z6889 u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4775 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1337 u94 94),Z5484,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2252,(R Z6194 u28 28),Z2252,Z2252⟩,⟨Z3355,(R Z7107 u85 85),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z585 80),Z4935,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1559,(R (R Z5649 u63 63) u127 127),Z1559,Z1559⟩,⟨(R u104 (R u80 Z2498 80) 104),(R Z6496 u28 28),(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3663,Z7346,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5221 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1770,Z5777,Z1770,Z1770⟩,⟨Z2732,Z6739,Z2732,Z2732⟩,⟨(R (R Z4120 u63 63) u127 127),(R Z7656 u85 85),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4260,(R Z7733 u28 28),(R u1 Z18 1)⟩,⟨Z943,Z5275,Z943,Z943⟩,⟨Z1885,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1885,Z1885⟩,⟨(R u126 Z2815 126),(R Z6794 u85 85),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z247,(R Z4595 u107 107),Z247,Z247⟩,⟨(R u71 Z1174 71),(R Z5385 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6008,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z6920 u85 85),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z479,(R Z4839 u100 100),Z479,Z479⟩,⟨Z1385,Z5538,Z1385,Z1385⟩,⟨(R Z2291 u107 107),Z6272,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3425,Z7211,Z3425,Z3425⟩⟩,⟨⟨(R Z647 u79 79),(R Z5000 u100 100),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u80 Z1640 80),(R Z5693 u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6560 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z3939 u107 107),Z7515,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4316,(R Z7756 u28 28),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5296,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1920,Z5839,Z1920,Z1920⟩,⟨(R Z2875 u127 127),Z6833,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4644,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1219 84),Z5413,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6064 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6978 u85 85),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z514,Z4864,Z514,Z514⟩,⟨Z1430,Z5577,Z1430,Z1430⟩,⟨(R Z2344 u110 110),Z6400,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3505,(R Z7249 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5035 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2640 116),Z6640,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4019,(R Z7572 u85 85),Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4419 u63 63) u127 127),Z7812,(R u65 Z67 65)⟩,⟨Z1049,Z5321,Z1049,Z1049⟩,⟨(R u104 Z1962 104),(R (R Z5862 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z6856,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4720 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5455 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2210 u171 171),(R Z6132 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3318,Z7037,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z573 80),Z4891,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1464,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1464,Z1464⟩,⟨Z2454,(R (R Z6454 u28 28) u85 85),Z2454,Z2454⟩,⟨Z3613,Z7289,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),Z5197,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z5754 u107 107),Z1755,Z1755⟩,⟨(R u116 Z2694 116),(R Z6719 u85 85),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z4079,Z7619,Z4079,Z4079⟩⟩⟩,⟨⟨⟨Z156,Z4539,Z156,Z156⟩,⟨(R Z1128 u94 94),(R (R (R Z5362 u63 63) u100 100) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2016 71),Z5976,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z6893,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z443,Z4785,Z443,Z443⟩,⟨Z1341,(R (R Z5493 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2256,Z6204,Z2256,Z2256⟩,⟨Z3373,(R Z7128 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z590 80),Z4947,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R Z1579 u63 63),(R (R Z5663 u100 100) u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2509 57),Z6508,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3725,(R Z7355 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z899,(R (R Z5234 u63 63) u127 127),Z899,Z899⟩,⟨Z1788,(R (R Z5782 u63 63) u127 127),Z1788,Z1788⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6747,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4211,(R Z7689 u28 28),Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4275,(R Z7738 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z948 84),(R Z5279 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1895,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1895,Z1895⟩,⟨Z2825,Z6802,Z2825,Z2825⟩⟩,⟨⟨Z269,(R Z4610 u107 107),Z269,Z269⟩,⟨Z1191,Z5390,Z1191,Z1191⟩,⟨(R u121 Z2117 121),Z6020,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z6925,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z483,(R Z4843 u100 100),Z483,Z483⟩,⟨Z1390,Z5549,Z1390,Z1390⟩,⟨Z2295,(R Z6356 u85 85),Z2295,Z2295⟩,⟨Z3441,Z7223,Z3441,Z3441⟩⟩,⟨⟨Z652,Z5010,Z652,Z652⟩,⟨(R u80 Z1652 80),(R (R (R Z5697 u63 63) u100 100) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2598 116),Z6576,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3982,(R Z7527 u28 28),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4340,Z7769,(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z5301,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,Z5848,Z1924,Z1924⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z6840 u28 28),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z308 7),Z4660,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1232 u72 72),Z5423,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2177,Z6074,Z2177,Z2177⟩,⟨(R u126 Z3197 126),Z6988,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z522,(R Z4869 u107 107),Z522,Z522⟩,⟨(R u84 Z1434 84),(R (R Z5585 u63 63) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2402,(R Z6410 u28 28),Z2402,Z2402⟩,⟨Z3521,(R Z7254 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5041 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z5736,Z1712,Z1712⟩,⟨(R u116 Z2646 116),Z6658,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4038,(R Z7590 u28 28),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4446,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,Z5341,Z1082,Z1082⟩,⟨(R Z1975 u110 110),Z5869,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2941 57),Z6865,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4732 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5468,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2244,Z6148,Z2244,Z2244⟩,⟨Z3322,Z7045,Z3322,Z3322⟩⟩,⟨⟨(R u80 Z577 80),(R (R Z4900 u63 63) u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5636,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R (R (R (R Z2479 u16 16) u40 40) u64 64) u176 176),(R Z6464 u85 85),(R (R (R (R Z2479 u16 16) u40 40) u64 64) u176 176),(R (R (R (R Z2479 u16 16) u40 40) u64 64) u176 176)⟩,⟨Z3641,Z7316,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5207 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u100 100),(R Z5759 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6725,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨(R Z4086 u107 107),(R Z7636 u85 85),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4554 u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1137 7),Z5367,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R Z5984 u85 85),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2960 121),Z6898,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z453,Z4792,Z453,Z453⟩,⟨Z1358,Z5497,Z1358,Z1358⟩,⟨Z2260,Z6218,Z2260,Z2260⟩,⟨Z3382,(R Z7136 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z602,Z4956,Z602,Z602⟩,⟨(R Z1600 u79 79),(R Z5670 u100 100),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u121 Z2538 121),Z6524,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3754,Z7367,Z3754,Z3754⟩⟩,⟨⟨(R u84 Z904 84),(R Z5251 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5787 u63 63) u127 127),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2766,(R Z6754 u28 28),Z2766,Z2766⟩,⟨(R Z4220 u107 107),(R Z7696 u28 28),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32735 ok32735)
