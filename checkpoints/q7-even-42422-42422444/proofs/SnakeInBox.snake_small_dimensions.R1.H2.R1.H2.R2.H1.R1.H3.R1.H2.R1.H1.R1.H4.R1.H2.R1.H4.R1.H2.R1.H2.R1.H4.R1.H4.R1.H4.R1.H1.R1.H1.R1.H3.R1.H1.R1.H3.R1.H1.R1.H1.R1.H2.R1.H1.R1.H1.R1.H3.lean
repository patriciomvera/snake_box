import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s36555 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150359763266782461976) (lf 155653) (lf 155653)) (node (lf 7084274890716363292816) (lf 1080969471201902646) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 127007486173379) (lf 1130494776001740822) (lf 127007486173379) (lf 127007486173379)) (node (lf 1957999) (lf 8781623039076013375510) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 9150666008041444212760) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166211170440) (lf 918839884214009920) (lf 101166211170440) (lf 101166211170440)) (node (lf 1745107) (lf 138001058676774) (lf 1745107) (lf 1745107)) (node (lf 66528373178456) (lf 999903583229689918) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 117110136283269) (lf 1080949679992946716) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959873587) (lf 9150611997831264501844) (lf 3959873587) (lf 3959873587)) (node (lf 16711884953) (lf 1130525565549002822) (lf 16711884953) (lf 16711884953)) (lf 3211553)) (node (node (lf 120409073901723) (lf 1080962874132054068) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738289045536) (lf 1130493675550572552) (lf 35738289045536) (lf 35738289045536)) (node (lf 1153045214564909216) (lf 828747003226963980) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 774704906874748956))) (node (node (node (lf 873787397950718084) (lf 1008889885857595416) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 14227767350) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1130494776270176282) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129789796432) (lf 101165808025632) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 9731940489) (lf 8412526031313100505116) (lf 9731940489) (lf 9731940489)) (node (lf 24741897609229) (lf 1026926275271098432) (lf 24741897609229) (lf 24741897609229)) (node (lf 48384216432660) (lf 1130512369530224682) (lf 48384216432660) (lf 48384216432660)) (node (lf 2105589) (lf 8781532989073698357310) (lf 2105589) (lf 2105589))) (node (node (lf 1253401) (lf 981879282806997036) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319140) (lf 1026940568922259546) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510733439179) (lf 5534689829625983565832) (lf 121510733439179) (lf 121510733439179)) (lf 3162439)) (node (node (lf 88521223397525) (lf 8486421107193269551156) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 137997836746760) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 972854491232206860) (lf 57731139018789) (lf 57731139018789)) (lf 12080701492))) (node (node (node (lf 10000375941) (lf 8265060162915189489688) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499043) (lf 126450951569462) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388872717) (lf 1130500274231050272) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 8781505953182282924068) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 9150422815860589019164) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693907620) (lf 8855419052257054507084) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16577667223) (lf 138000521101360) (lf 16577667223) (lf 16577667223)) (node (lf 3195139) (lf 999917871512141912) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929289) (lf 112161729380396) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 1035951066711900256) (lf 16711622809) (lf 16711622809)) (node (lf 14832804045) (lf 7969714090555602108424) (lf 14832804045) (lf 14832804045)) (lf 3178841)) (node (node (lf 10671579287) (lf 119858847760436) (lf 10671579287) (lf 10671579287)) (node (lf 11953868503918561476612) (lf 1130496974353940492) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 65428391780423) (lf 828752501322055700) (lf 65428391780423) (lf 65428391780423)) (lf 119855827992666))) (node (node (node (lf 1122437) (lf 8412724187497681911832) (lf 1122437) (lf 1122437)) (node (lf 1324114369164140578) (lf 116560715481146) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 13893198023) (lf 1130500274499485732) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 855785095679164458) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840614172431630340) (lf 981870487788011548) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7583834161) (lf 1117004865827848268) (lf 7583834161) (lf 7583834161)) (node (lf 66526426865689) (lf 16443179112) (lf 66526426865689) (lf 66526426865689)) (lf 3326221)) (node (node (lf 7969822190145161576596) (lf 9150620983040286703660) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126002723126591642) (lf 15301689444) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690018385) (lf 5682263784414951669772) (lf 53332690018385) (lf 53332690018385)) (lf 3252619)) (node (node (lf 88521357631641) (lf 1116991671688314932) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377247941) (lf 1130496974890811412) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642341) (lf 6051252714582900473878) (lf 66528037642341) (lf 66528037642341)) (lf 7822122132363240767512)))) (node (node (node (node (lf 548899) (lf 8043591147639215128600) (lf 548899) (lf 548899)) (node (lf 8265006124671624741008) (lf 1035940071326974006) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13356277897) (lf 134702523662358) (lf 13356277897) (lf 13356277897)) (node (lf 7449960551) (lf 882806692369694746) (lf 7449960551) (lf 7449960551))) (node (node (lf 774704907479523460) (lf 774704901438930972) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3959791659) (lf 8486457142587358347328) (lf 3959791659) (lf 3959791659)) (node (lf 1794259) (lf 1130514568285077542) (lf 1794259) (lf 1794259)) (node (lf 141303956299961) (lf 107764488208452) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7822230218758660702340) (lf 131951865233436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 9150621005030519259220) (lf 12148170899) (lf 12148170899)) (node (lf 14564368537) (lf 1130534361910591562) (lf 14564368537) (lf 14564368537)) (lf 3178789)) (node (node (lf 981886983952629915) (lf 8412553066105004310580) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 141300197744825) (lf 1103478674856214536) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181475939) (lf 7010483400919983849484) (lf 7181475939) (lf 7181475939)) (lf 10470088732))) (node (node (node (lf 2483101701) (lf 1080947480969265176) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 14630469686) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 138001058578458) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192107185) (lf 855771897110446112) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456905) (lf 98966515908636) (lf 11879456905) (lf 11879456905)) (node (lf 24741830492172) (lf 1035933474525855808) (lf 24741830492172) (lf 24741830492172)) (node (lf 121510330671253) (lf 1130525563669954602) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007261) (lf 999903577189777470) (lf 2007261) (lf 2007261))) (node (node (lf 18143619768329) (lf 94565113970732) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098979476296204436) (lf 126458467762266) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 120410684874907) (lf 7969660047360073564168) (lf 120410684874907) (lf 120410684874907)) (lf 3293511)) (node (node (lf 88521223348365) (lf 8043735278220454035508) (lf 88521223348365) (lf 88521223348365)) (node (lf 5570617411) (lf 137997836943368) (lf 5570617411) (lf 5570617411)) (node (lf 57181383196708) (lf 7010438369321756573716) (lf 57181383196708) (lf 57181383196708)) (lf 126452897726518))) (node (node (node (lf 13221666949) (lf 8855355973274968883224) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 136347495776310) (lf 11611185285) (lf 11611185285)) (node (lf 43985633050636) (lf 1103489671583268896) (lf 43985633050636) (lf 43985633050636)) (node (lf 2056437) (lf 882806693175001126) (lf 2056437) (lf 2056437))) (node (node (lf 7748434236364146507923) (lf 105563585773596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 401451) (lf 1008918473831350348) (lf 401451) (lf 401451)) (node (lf 14966907031) (lf 1103512762401538096) (lf 14966907031) (lf 14966907031)) (lf 3318163)) (node (node (lf 88520954912905) (lf 8855392013067104190508) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576050203) (lf 1080987063388291168) (lf 34638576050203) (lf 34638576050203)) (node (lf 192420978090074) (lf 828753600028393480) (lf 192420978090074) (lf 192420978090074)) (lf 3162463)) (node (node (lf 14966579351) (lf 8855446060660679245876) (lf 14966579351) (lf 14966579351)) (node (lf 13758931139) (lf 138001058463756) (lf 13758931139) (lf 13758931139)) (node (lf 135805726941351) (lf 891813891221798932) (lf 135805726941351) (lf 135805726941351)) (lf 1080989263955099748))) (node (node (node (lf 1155085) (lf 9150593950447406153752) (lf 1155085) (lf 1155085)) (node (lf 12416508069) (lf 8486511182484352008250) (lf 12416508069) (lf 12416508069)) (node (lf 16040714439) (lf 1103490771363348516) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 7305766430581369323562) (lf 2007269) (lf 2007269))) (node (node (lf 99516339626131) (lf 8855446047466539712540) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686289) (lf 136353133035596) (lf 11879686289) (lf 11879686289)) (node (lf 1549304248486494232) (lf 1130514569895690302) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3326229)) (node (node (lf 1269787) (lf 11543593004) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 1080990361923174502) (lf 4362592311) (lf 4362592311)) (node (lf 53332622901328) (lf 6272559594774731063308) (lf 53332622901328) (lf 53332622901328)) (lf 774702707851493400)) (node (node (lf 123705863954585) (lf 136351522422836) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172895966150788) (lf 1103486372243030036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 7969714098252183502870) (lf 61030076604459) (lf 61030076604459)) (lf 702645111867277336)))) (node (node (node (node (lf 1335429) (lf 810731502924365848) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 13690830902) (lf 2885984291) (lf 2885984291)) (node (lf 118760544960648) (lf 1103489670912180246) (lf 118760544960648) (lf 118760544960648)) (node (lf 16108085454) (lf 828753601639006240) (lf 16108085454) (lf 16108085454))) (node (node (lf 918828892453707908) (lf 8412490002516081475612) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102266125508770) (lf 116561118134336) (lf 102266125508770) (lf 102266125508770)) (node (lf 14698569875) (lf 1130525563401519142) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812229816) (lf 111063023091786) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1252030384833749010) (lf 8043591158634331406380) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 29140480991253) (lf 14227947604) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711884953) (lf 16442523728) (lf 16711884953) (lf 16711884953)) (lf 3309863)) (node (node (lf 18143888236565) (lf 8043645206227906461748) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 1103486371437723656) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 7969759128750899150860) (lf 15504023779) (lf 15504023779)) (lf 1035922481355735084))) (node (node (node (lf 4630618117) (lf 9150422813661565763608) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338053) (lf 1080987063388209206) (lf 29140078338053) (lf 29140078338053)) (node (lf 113263389532354) (lf 1130514567479771162) (lf 113263389532354) (lf 113263389532354)) (node (lf 132507124990128) (lf 87967910199328) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1543675923) (lf 954848888547098652) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577771) (lf 1116998268758081600) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002017000365523092) (lf 138001058758704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018081) (lf 999906875724660804) (lf 17249018081) (lf 17249018081))) (node (node (lf 48930482233365) (lf 8043618180232095678508) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526453) (lf 9150666044325327929434) (lf 12953526453) (lf 12953526453)) (node (lf 9224362949183415074970) (lf 7010438362724686807048) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3342667)) (node (node (lf 990879889489084564) (lf 954862084163272756) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235326147) (lf 1130485979237498892) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260004) (lf 6125039689778361270292) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 12886007872))) (node (node (node (lf 1368199) (lf 8412670144302153367576) (lf 1368199) (lf 1368199)) (node (lf 15369281669) (lf 16643981366) (lf 15369281669) (lf 15369281669)) (node (lf 121509793800333) (lf 1130525562998865952) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056439) (lf 972878685722574886) (lf 2056439) (lf 2056439))) (node (node (lf 46732801122323) (lf 112160655638556) (lf 46732801122323) (lf 46732801122323)) (node (lf 352295) (lf 1026932872340865100) (lf 352295) (lf 352295)) (node (lf 999917878626533526) (lf 134703329247300) (lf 999917878626533526) (lf 999917878626533526)) (lf 3227913)) (node (node (lf 119307280490633) (lf 119858310889516) (lf 119307280490633) (lf 119307280490633)) (node (lf 32438948806682) (lf 131956428636256) (lf 32438948806682) (lf 32438948806682)) (node (lf 123710025195727) (lf 101164197412872) (lf 123710025195727) (lf 123710025195727)) (lf 3318163)) (node (node (lf 35736342732825) (lf 1026919678201331764) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311491) (lf 134699570495500) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846502) (lf 999900282278887444) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1117019160485757030))) (node (node (node (lf 1207006484530044932) (lf 9150611964845915668504) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12416508041) (lf 125356808634426) (lf 12416508041) (lf 12416508041)) (node (lf 184725470322764) (lf 134701181108260) (lf 184725470322764) (lf 184725470322764)) (node (lf 8121147495) (lf 972878686393663536) (lf 8121147495) (lf 8121147495))) (node (node (lf 99516339658901) (lf 1026906484061798428) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460881) (lf 8412724220483030745172) (lf 12953460881) (lf 12953460881)) (node (lf 1777877) (lf 138001460822078) (lf 1777877) (lf 1777877)) (lf 3293463)) (node (node (lf 1270064576834265106) (lf 864790088797044788) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12886466746) (lf 136354877866086) (lf 12886466746) (lf 12886466746)) (node (lf 123710025179297) (lf 7231790286609372577804) (lf 123710025179297) (lf 123710025179297)) (lf 954846692946640920)) (node (node (lf 123705863938201) (lf 1026922976333217846) (lf 123705863938201) (lf 123705863938201)) (node (lf 21878325319) (lf 134700107169812) (lf 21878325319) (lf 21878325319)) (node (lf 58830449360938) (lf 828753600967917590) (lf 58830449360938) (lf 58830449360938)) (lf 6641602569237720039448)))) (node (node (node (node (lf 1597575) (lf 864774695634255896) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 1035944469373550646) (lf 11208532131) (lf 11208532131)) (node (lf 14497120392) (lf 134700241584150) (lf 14497120392) (lf 14497120392)) (node (lf 62129856913489) (lf 855785095008075808) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302663) (lf 94568469331996) (lf 1302663) (lf 1302663)) (node (lf 12483649698) (lf 8412724209487914467392) (lf 12483649698) (lf 12483649698)) (node (lf 48933972254741) (lf 1103478677137915946) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 118759604682840) (lf 2056379) (lf 2056379))) (node (node (lf 10268893331) (lf 9150395803058917769260) (lf 10268893331) (lf 10268893331)) (node (lf 3557064724) (lf 8412724223781565628506) (lf 3557064724) (lf 3557064724)) (node (lf 51683154083914) (lf 134705073422430) (lf 51683154083914) (lf 51683154083914)) (lf 3195205)) (node (node (lf 17594132414484) (lf 9150449850652492824628) (lf 17594132414484) (lf 17594132414484)) (node (lf 1153027620231119024) (lf 1130512367248523272) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007331) (lf 101164465651724) (lf 15504007331) (lf 15504007331)) (lf 1008905281637974068))) (node (node (node (lf 9463472261) (lf 8855301930079440338968) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 125351439925302) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1679437) (lf 1103473178908606496) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 828753601907441700) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 85769020948508) (lf 10134659219) (lf 10134659219)) (node (lf 97318390243469) (lf 8486457149184428113996) (lf 97318390243469) (lf 97318390243469)) (node (lf 16577716441) (lf 1103490772168654896) (lf 16577716441) (lf 16577716441)) (node (lf 17248821441) (lf 1071967769371410506) (lf 17248821441) (lf 17248821441))) (node (node (lf 88520954929301) (lf 9150449846254446313516) (lf 88520954929301) (lf 88520954929301)) (node (lf 136901614280857) (lf 1026943867457142880) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832853149) (lf 6051252706886319079432) (lf 14832853149) (lf 14832853149)) (lf 3260753)) (node (node (lf 10805829787) (lf 8265123228703135580212) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 1103472078054785036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 720657309608706068) (lf 1892455) (lf 1892455)) (lf 1035944471588290644))) (node (node (node (lf 145137145552900) (lf 9150539907251877609496) (lf 145137145552900) (lf 145137145552900)) (node (lf 125906229436549) (lf 112162668904506) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062962225558880396) (lf 1130494776941264932) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056419) (lf 7231979452087373643814) (lf 2056419) (lf 2056419))) (node (node (lf 29139004465157) (lf 954848890023739420) (lf 29139004465157) (lf 29139004465157)) (node (lf 909351) (lf 8855473095452583051340) (lf 909351) (lf 909351)) (node (lf 1108007568218308758) (lf 16443179088) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3178765)) (node (node (lf 119309428072601) (lf 8486529189186280128556) (lf 119309428072601) (lf 119309428072601)) (node (lf 102816351084699) (lf 9150621013826612281444) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967070927) (lf 972852293282758664) (lf 14967070927) (lf 14967070927)) (lf 3228009)) (node (node (lf 1297071879269613592) (lf 1035926877456089140) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 13758931077) (lf 1103472078591655956) (lf 13758931077) (lf 13758931077)) (node (lf 9076870067985174806694) (lf 882786896194338836) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1117024658043895920))) (node (node (node (lf 112709673787525) (lf 126454038577176) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416589961) (lf 12483117114) (lf 12416589961) (lf 12416589961)) (node (lf 5704933443) (lf 1130496976098770982) (lf 5704933443) (lf 5704933443)) (node (lf 2040055) (lf 8781623053369664536624) (lf 2040055) (lf 2040055))) (node (node (lf 117110136316053) (lf 1035913683316555804) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080969475564863632) (lf 123159530176596) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711950553) (lf 134703328591940) (lf 16711950553) (lf 16711950553)) (lf 3244315)) (node (node (lf 120407060603027) (lf 1008905279020384308) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 136355548954736) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 7969660049559096819724) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 83571944275992)) (node (node (lf 106113677861009) (lf 954868679756480566) (lf 106113677861009) (lf 106113677861009)) (node (lf 15503777987) (lf 137998642249748) (lf 15503777987) (lf 15503777987)) (node (lf 15906676941) (lf 972878684648833046) (lf 15906676941) (lf 15906676941)) (lf 8043555118842196099096))))) (node (node (node (node (node (lf 286725) (lf 94568200896536) (lf 286725) (lf 286725)) (node (lf 8264866511433774596240) (lf 12885426230) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15503777987) (lf 1130496975025029142) (lf 15503777987) (lf 15503777987)) (node (lf 62129856929895) (lf 828750302701420570) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112710479093893) (lf 131951596797976) (lf 112710479093893) (lf 112710479093893)) (node (lf 101166882275464) (lf 9150503900445091135552) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698586323) (lf 1130507971215212582) (lf 14698586323) (lf 14698586323)) (node (lf 8121139304) (lf 104465953521726) (lf 8121139304) (lf 8121139304))) (node (node (lf 6641530511650192507012) (lf 1116978477548781596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959840803) (lf 125358553464916) (lf 3959840803) (lf 3959840803)) (node (lf 15101272277) (lf 134703462809670) (lf 15101272277) (lf 15101272277)) (lf 3244321)) (node (node (lf 120409073868947) (lf 1116991671687888948) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362469408) (lf 1103473177297993736) (lf 4362469408) (lf 4362469408)) (node (lf 1153045214430691488) (lf 7010456379322219577356) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 810733703893778460))) (node (node (node (lf 1089541) (lf 1026904284635512856) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 1035947767908483126) (lf 12013854883) (lf 12013854883)) (node (lf 1486237360156401730) (lf 1130496975293464602) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 62129789796400) (lf 855771895499833376) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 10805715085) (lf 810733701947621404) (lf 10805715085) (lf 10805715085)) (node (lf 26941055082509) (lf 8855464081656258527296) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 1130514568553513002) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105581) (lf 7453376422963449479230) (lf 2105581) (lf 2105581))) (node (node (lf 18143619768341) (lf 1008900880973873196) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296319124) (lf 8855464095949909688410) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733373595) (lf 5903624711100845686792) (lf 121510733373595) (lf 121510733373595)) (lf 3211591)) (node (node (lf 88521223397517) (lf 918833287144243252) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 1103500665089097736) (lf 4765294659) (lf 4765294659)) (node (lf 57181383442500) (lf 1071933684510949388) (lf 57181383442500) (lf 57181383442500)) (lf 112159246352438))) (node (node (node (lf 11074117765) (lf 8412634115505134338072) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 1080990361923141686) (lf 125905692565667) (lf 125905692565667)) (node (lf 43985633099844) (lf 138001058627616) (lf 43985633099844) (lf 43985633099844)) (node (lf 679987) (lf 828755801064947750) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 102265050841116) (lf 12013723795) (lf 12013723795)) (node (lf 1062946280693907596) (lf 9150566957436944203852) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14967005383) (lf 1103500667773452336) (lf 14967005383) (lf 14967005383)) (node (lf 3227907) (lf 1071975465952804952) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349911) (lf 8265096202707324796972) (lf 101715631349911) (lf 101715631349911)) (node (lf 1116998273120764056) (lf 8855473106447699329120) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 14832803997) (lf 720650714149552136) (lf 14832803997) (lf 14832803997)) (lf 3227993)) (node (node (lf 12819095707) (lf 8412724202890844700724) (lf 12819095707) (lf 12819095707)) (node (lf 11953940561512599404548) (lf 1103478675124649996) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808136231) (lf 828753600833699860) (lf 61029808136231) (lf 61029808136231)) (lf 14630838362))) (node (node (node (lf 10268844169) (lf 8486511163792654336024) (lf 10268844169) (lf 10268844169)) (node (lf 15503515811) (lf 981886980462428218) (lf 15503515811) (lf 15503515811)) (node (lf 14966972619) (lf 134702523777060) (lf 14966972619) (lf 14966972619)) (node (lf 1728691) (lf 972878685991010346) (lf 1728691) (lf 1728691))) (node (node (lf 86321931657363) (lf 8412724189696705167388) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446957) (lf 13691076684) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769369) (lf 134706147819630) (lf 66526963769369) (lf 66526963769369)) (lf 3178773)) (node (node (lf 7969822186296669536392) (lf 126455380754476) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 9150666049822886068324) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 5903624713299868942348) (lf 53332690018337) (lf 53332690018337)) (lf 3187075)) (node (node (lf 106113677910173) (lf 12080463924) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289221) (lf 1103478675661520916) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621357445551800420) (lf 6125039690877872898070) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 8264843990133075312664)))) (node (node (node (node (lf 1161964990027153412) (lf 8264952076524132401176) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 8265006124671490523280) (lf 112157300195382) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14564253833) (lf 138001058545686) (lf 14564253833) (lf 14564253833)) (node (lf 132507192058063) (lf 101165405372442) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 918820095555379332) (lf 7527046286976412385308) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7181017131) (lf 954868681233039424) (lf 7181017131) (lf 7181017131)) (node (lf 1728707) (lf 134701315129382) (lf 1728707) (lf 1728707)) (node (lf 141303956054201) (lf 999906881764573252) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7822230220957683957892) (lf 136349911810076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 126458065109076) (lf 12550824099) (lf 12550824099)) (node (lf 136903762026649) (lf 134704670638160) (lf 136903762026649) (lf 136903762026649)) (lf 3195173)) (node (node (lf 981886983818403986) (lf 837768493851426868) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115691323553) (lf 1130500272620437512) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806307) (lf 738667311682322444) (lf 6778806307) (lf 6778806307)) (lf 810742499986800684))) (node (node (node (lf 4630585349) (lf 1116976278525100056) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1026943867054456886) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 1103486372645683226) (lf 120410282221763) (lf 120410282221763)) (node (lf 141303419363505) (lf 882793493264105504) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879587985) (lf 837755296490635292) (lf 11879587985) (lf 11879587985)) (node (lf 26391299260428) (lf 8855473088855513284672) (lf 26391299260428) (lf 26391299260428)) (node (lf 9003002018649834406084) (lf 134701583761450) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1941725) (lf 8191327250706466537534) (lf 1941725) (lf 1941725))) (node (node (lf 48930482233367) (lf 1080958476085542956) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307581975) (lf 1080983764853407834) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 5903633718300100444168) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3342663)) (node (node (lf 121506840682645) (lf 8265096207105371308084) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277955) (lf 1130534357481406472) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 7969669061156398088212) (lf 125909316706469) (lf 125909316706469)) (lf 131950455947318))) (node (node (node (lf 13221798021) (lf 9150503878454858579992) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 868406) (lf 15369347237) (lf 15369347237)) (node (lf 112713566560397) (lf 134700912476192) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 891813892429758502) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 8412634117704157593628) (lf 1220629) (lf 1220629)) (node (lf 401447) (lf 9150593979034708475980) (lf 401447) (lf 401447)) (node (lf 16577716375) (lf 1130534360165761072) (lf 16577716375) (lf 16577716375)) (lf 3326211)) (node (node (lf 101715631349909) (lf 9150539918246993887276) (lf 101715631349909) (lf 101715631349909)) (node (lf 34088820293674) (lf 1117015860944126048) (lf 34088820293674) (lf 34088820293674)) (node (lf 192420978090074) (lf 855785093397463048) (lf 192420978090074) (lf 192420978090074)) (lf 3211615)) (node (node (lf 14966841503) (lf 9150593965840568942644) (lf 14966841503) (lf 14966841503)) (node (lf 14295802051) (lf 1130507969470382092) (lf 14295802051) (lf 14295802051)) (node (lf 131407143297191) (lf 909828289731313684) (lf 131407143297191) (lf 131407143297191)) (lf 1117018060974129252))) (node (node (node (lf 42334217805837) (lf 123155503644696) (lf 42334217805837) (lf 42334217805837)) (node (lf 11208532105) (lf 8855446063959214129210) (lf 11208532105) (lf 11208532105)) (node (lf 16040845519) (lf 134701180911652) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 7969849217236121141290) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670547) (lf 9150593952646429409308) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686381) (lf 8486484175180238897236) (lf 16174686381) (lf 16174686381)) (node (lf 1549304248956297240) (lf 138001460625470) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3162391)) (node (node (lf 50031738724379) (lf 9150666019036560490540) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 1117019159479009382) (lf 4228341815) (lf 4228341815)) (node (lf 53332622901280) (lf 6493920523659648335884) (lf 53332622901280) (lf 53332622901280)) (lf 810731504870522904)) (node (node (lf 123708011454623) (lf 864793387331960886) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 1130507970007253012) (lf 1630279) (lf 1630279)) (node (lf 60480320979018) (lf 720658410730946582) (lf 60480320979018) (lf 60480320979018)) (lf 8855139800492854706200)))) (node (node (node (node (lf 1597573) (lf 8855247886883911794712) (lf 1597573) (lf 1597573)) (node (lf 3422871587) (lf 981901273039798326) (lf 3422871587) (lf 3422871587)) (node (lf 13289160840) (lf 1130514567211335702) (lf 13289160840) (lf 13289160840)) (node (lf 131957436235982) (lf 7969741125347505913888) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187975) (lf 774704904928591900) (lf 1187975) (lf 1187975)) (node (lf 11544125602) (lf 981890278997311552) (lf 11544125602) (lf 11544125602)) (node (lf 1744981) (lf 134701315325990) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 111063023288394) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 152833727062034) (lf 8264952087519248678956) (lf 152833727062034) (lf 152833727062034)) (node (lf 3557179428) (lf 9150666041026793046100) (lf 3557179428) (lf 3557179428)) (node (lf 1794139) (lf 134706147213392) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 18143888236557) (lf 8412580087702768582708) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695665) (lf 1130507969201946632) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 855785093665898508) (lf 15369789635) (lf 15369789635)) (lf 1116987274648551468))) (node (node (node (lf 2483200005) (lf 102264782405656) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 1117015860944044086) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860593524939) (lf 134700510019610) (lf 119860593524939) (lf 119860593524939)) (node (lf 1153054011731837104) (lf 972865487422292000) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1812111379) (lf 1008892084880850972) (lf 1812111379) (lf 1812111379)) (node (lf 95119232770189) (lf 12885770304) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 1103486374122078256) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249018049) (lf 8191327254005001420868) (lf 17249018049) (lf 17249018049))) (node (node (lf 48929945329673) (lf 9150422824656682041388) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288703129) (lf 131956025983066) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305051) (lf 7969669054559328321544) (lf 15101305051) (lf 15101305051)) (lf 3178833)) (node (node (lf 990879889489084556) (lf 8855392017465150701620) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624729795) (lf 1103466580496564236) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 6493974571253223391252) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1117004866834595916))) (node (node (node (lf 1630343) (lf 8486457120597125791768) (lf 1630343) (lf 1630343)) (node (lf 99517413499013) (lf 864793390150582330) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886822541) (lf 134700912672800) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 999900283486847014) (lf 2023651) (lf 2023651))) (node (node (lf 29139004497941) (lf 8265096193911231774748) (lf 29139004497941) (lf 29139004497941)) (node (lf 516139) (lf 8855464088253328293964) (lf 516139) (lf 516139)) (node (lf 1108007568621060246) (lf 134703463465030) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3260681)) (node (node (lf 119309428007061) (lf 1008900881645305900) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015911276715) (lf 136354475212896) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195679) (lf 1071957875511640072) (lf 123710025195679) (lf 123710025195679)) (lf 3342687)) (node (node (lf 53328528777241) (lf 8855464075059188760628) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182403) (lf 1130534357749841932) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071983720075411622) (lf 101165002719252) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 15436144742))) (node (node (node (lf 1207006484530167821) (lf 125354526933016) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416589989) (lf 126456320278586) (lf 12416589989) (lf 12416589989)) (node (lf 184725470445649) (lf 137999715991588) (lf 184725470445649) (lf 184725470445649)) (node (lf 8121147447) (lf 7969849220534656024624) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525703317) (lf 8855464061865049227292) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174817457) (lf 8486511196778003169364) (lf 16174817457) (lf 16174817457)) (node (lf 16711885013) (lf 1130534361105285182) (lf 16711885013) (lf 16711885013)) (lf 3326231)) (node (node (lf 102815008792731) (lf 918833285130797108) (lf 102815008792731) (lf 102815008792731)) (node (lf 105565935583390) (lf 1117024657037197418) (lf 105565935583390) (lf 105565935583390)) (node (lf 141302345490593) (lf 7305577262904345001996) (lf 141302345490593) (lf 141302345490593)) (lf 1008889888475185176)) (node (node (lf 106113677893777) (lf 1080966172666970166) (lf 106113677893777) (lf 106113677893777)) (node (lf 179227241013314) (lf 1103500665894404116) (lf 179227241013314) (lf 179227241013314)) (node (lf 16175177957) (lf 828759098526138390) (lf 16175177957) (lf 16175177957)) (lf 774702702415675416)))) (node (node (node (node (lf 1335443) (lf 918817891968008216) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 116555346772022) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1130534358420930582) (lf 1663051) (lf 1663051)) (node (lf 62129856913457) (lf 882806692772347936) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695879) (lf 810733698457960476) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 8486511185782886891584) (lf 1417261) (lf 1417261)) (node (lf 48384216547396) (lf 1130500274902138922) (lf 48384216547396) (lf 48384216547396)) (node (lf 2105595) (lf 1071975470918910040) (lf 2105595) (lf 2105595))) (node (node (lf 10671562903) (lf 98967589650476) (lf 10671562903) (lf 10671562903)) (node (lf 101716973740197) (lf 1008926170412744794) (lf 101716973740197) (lf 101716973740197)) (node (lf 51683154083866) (lf 1130534363252768862) (lf 51683154083866) (lf 51683154083866)) (lf 3227973)) (node (node (lf 17594132414476) (lf 105565196386356) (lf 17594132414476) (lf 17594132414476)) (node (lf 1153027620231119008) (lf 1103492968507588616) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1035953273856082082) (lf 101164465848332) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1026919680147488820))) (node (node (node (lf 10000343173) (lf 9150449835259330035736) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 1080989262411497526) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 1130494776672829472) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 7010510435711887654948) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 1080949679992520732) (lf 10403094675) (lf 10403094675)) (node (lf 130304007577741) (lf 954875278302806092) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967054487) (lf 1130512369932877872) (lf 14967054487) (lf 14967054487)) (node (lf 1157561459784024256) (lf 118754235842640) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 84122774184073) (lf 105564659515436) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 8855464099248444571744) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 6125039683181291503624) (lf 15101305045) (lf 15101305045)) (lf 3293521)) (node (node (lf 10805829783) (lf 8412697181293080428596) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 1130493675819008012) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 7969714097152671875092) (lf 61029942616135) (lf 61029942616135)) (lf 116557293109332))) (node (node (node (lf 17716813828) (lf 116558433779736) (lf 17716813828) (lf 17716813828)) (node (lf 8412526040113556504708) (lf 8486457139288823463994) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062970472097464460) (lf 1103475378200330276) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056403) (lf 7969849215037097885734) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 8855392004271011168284) (lf 46732801187861) (lf 46732801187861)) (node (lf 909375) (lf 9150621000632472748108) (lf 909375) (lf 909375)) (node (lf 1777753) (lf 16845832272) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 119309428007049) (lf 1026915280154820652) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004372998078634) (lf 126459138850916) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14967070879) (lf 8781623031379431981064) (lf 14967070879) (lf 14967070879)) (lf 3309929)) (node (node (lf 1297089471455658008) (lf 8855473082258443518004) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 15369674949) (lf 1130493676355878932) (lf 15369674949) (lf 15369674949)) (node (lf 62129454243941) (lf 909808493958610964) (lf 62129454243941) (lf 62129454243941)) (lf 16644104312))) (node (node (node (lf 95118293082253) (lf 1080947480969691160) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099600830600) (lf 9150666026733141884986) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6107586627) (lf 1103478676869480486) (lf 6107586627) (lf 6107586627)) (node (lf 2023655) (lf 909831590682116158) (lf 2023655) (lf 2023655))) (node (node (lf 99516339626117) (lf 8855473069064303984668) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 8486529211176512684116) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 1130514570432561222) (lf 15101272217) (lf 15101272217)) (lf 3277083)) (node (node (lf 120409073885339) (lf 1026919677798301748) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356162593) (lf 1103463281693196296) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714764448) (lf 8191020978444014092300) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1080947482513244184)) (node (node (lf 123705863905425) (lf 1008911876090232886) (lf 123705863905425) (lf 123705863905425)) (node (lf 1695943) (lf 1130488178931875862) (lf 1695943) (lf 1695943)) (node (lf 15906676909) (lf 101165136936982) (lf 15906676909) (lf 15906676909)) (lf 8264916047727113371672))))) (node (node (node (node (node (lf 548869) (lf 810731499434704920) (lf 548869) (lf 548869)) (node (lf 8265006124671624773784) (lf 954875276826345526) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15503843527) (lf 1103478675795738646) (lf 15503843527) (lf 15503843527)) (node (lf 7584211051) (lf 7010483408616565243930) (lf 7584211051) (lf 7584211051))) (node (node (lf 112711552835717) (lf 136349643374616) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166882259080) (lf 112163071557696) (lf 101166882259080) (lf 101166882259080)) (node (lf 14295916739) (lf 1130511269750145062) (lf 14295916739) (lf 14295916739)) (node (lf 8121139288) (lf 1071961177267748926) (lf 8121139288) (lf 8121139288))) (node (node (lf 7822122132367603810436) (lf 10469851164) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550840499) (lf 1035944469642133588) (lf 12550840499) (lf 12550840499)) (node (lf 123709622493337) (lf 134703731048522) (lf 123709622493337) (lf 123709622493337)) (lf 3277089)) (node (node (lf 837756402579759250) (lf 12080037940) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115691389105) (lf 1130494775062216712) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 693631313797922828) (lf 1859683) (lf 1859683)) (lf 954848891969896476))) (node (node (node (lf 872488965) (lf 1035911484024471576) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 119853881704502) (lf 15235080355) (lf 15235080355)) (node (lf 1486246156249423938) (lf 1103478676064174106) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 62129789599792) (lf 7969849211738563002400) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 11879456909) (lf 8855247889082935050268) (lf 11879456909) (lf 11879456909)) (node (lf 26391299309604) (lf 9150611986836148224064) (lf 26391299309604) (lf 26391299309604)) (node (lf 121510599237781) (lf 134701583564842) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105565) (lf 7969903271426765963326) (lf 2105565) (lf 2105565))) (node (node (lf 13745439023113) (lf 1026915279751790636) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002839869819446395028) (lf 125358956118106) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066907) (lf 828743704423596040) (lf 122610245066907) (lf 122610245066907)) (lf 3227975)) (node (node (lf 86322065875085) (lf 9150503893848021368884) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1130525561388253192) (lf 5033730115) (lf 5033730115)) (node (lf 57181383442468) (lf 5903633724897170210836) (lf 57181383442468) (lf 57181383442468)) (lf 116557292929078))) (node (node (node (lf 13221601413) (lf 8486421091800106762264) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 15435874358) (lf 125906229436579) (lf 125906229436579)) (node (lf 43985633099788) (lf 1103486373048336416) (lf 43985633099788) (lf 43985633099788)) (node (lf 64877763379250) (lf 828759099599880230) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 12013756563) (lf 8412580074508629049372) (lf 12013756563) (lf 12013756563)) (node (lf 1062944631225090188) (lf 119860458373196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14967005335) (lf 1130525564072607792) (lf 14967005335) (lf 14967005335)) (lf 3252619)) (node (node (lf 119307280507017) (lf 8486457131592242069548) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 9150621011627589025888) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 8781370829800298774536) (lf 14832738461) (lf 14832738461)) (lf 3277145)) (node (node (lf 14966579355) (lf 8486511179185817124916) (lf 14966579355) (lf 14966579355)) (node (lf 11953940565910645915652) (lf 1130500272888872972) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526567) (lf 828759098391920660) (lf 131407143526567) (lf 131407143526567)) (lf 15033491552))) (node (node (node (lf 1187977) (lf 1008889886529028120) (lf 1187977) (lf 1187977)) (node (lf 126455045701766) (lf 9150566947541339553850) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040714443) (lf 138001058660388) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056518695862450) (lf 101166479114282) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516071190675) (lf 8486511165991677591580) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369155863667154988) (lf 9150666036628746534988) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1549304248956297300) (lf 138004682702958) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3195157)) (node (node (lf 7969822190145161576584) (lf 1080958476085968940) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356244535) (lf 131956697071716) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 6051198665889813790732) (lf 53332689952801) (lf 53332689952801)) (lf 3219847)) (node (node (lf 123705863954589) (lf 9150666023434607001652) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311429) (lf 134702523645972) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621361844068098150) (lf 828750302432985110) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 8412417942723020161048)))) (node (node (node (node (lf 1106053) (lf 8412526029114077249560) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 1080976068271767606) (lf 1335331) (lf 1335331)) (node (lf 14564237449) (lf 1103486372377247766) (lf 14564237449) (lf 14564237449)) (node (lf 16108085478) (lf 828752502127362080) (lf 16108085478) (lf 16108085478))) (node (node (lf 918828891648401540) (lf 7822194192156302082076) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 58827831877675) (lf 8855392024062220468288) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728659) (lf 137999850012710) (lf 1728659) (lf 1728659)) (node (lf 1153058410315284696) (lf 107764488405060) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7822230220957885309060) (lf 810742494550982700) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824083) (lf 1080980466318524500) (lf 12550824083) (lf 12550824083)) (node (lf 16711950553) (lf 134705073340496) (lf 16711950553) (lf 16711950553)) (lf 3227941)) (node (node (lf 981886983952621714) (lf 9150422829054728552500) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 141300197744817) (lf 134702523547656) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181492323) (lf 828753600296828940) (lf 7181492323) (lf 7181492323)) (lf 954857688062918700))) (node (node (node (lf 1409392645) (lf 10200989720) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 1035951066443415606) (lf 1351717) (lf 1351717)) (node (lf 120410416439491) (lf 1130507970409906202) (lf 120410416439491) (lf 120410416439491)) (node (lf 140753663541484) (lf 7969876233336327274528) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 792721505079361672) (lf 864776894657511452) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 97318390292645) (lf 126456722931776) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 1130534359763107882) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153058959936815324) (lf 8781623061066245931070) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 48929945346057) (lf 1116987273641377836) (lf 48929945346057) (lf 48929945346057)) (node (lf 531458844581576742) (lf 1117012562409242714) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 9224371956933029675162) (lf 6051207670890045292552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162443)) (node (node (lf 121506840682637) (lf 8412670159695316156468) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 1103463281961631756) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 828747003763834900) (lf 130307497435301) (lf 130307497435301)) (lf 136348502523958))) (node (node (node (lf 1122439) (lf 112160387203096) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 1117024657037197366) (lf 12148056197) (lf 12148056197)) (node (lf 121509793849485) (lf 1103500666699710496) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 909828290939273254) (lf 2007251) (lf 2007251))) (node (node (lf 29138736029715) (lf 918820093004709916) (lf 29138736029715) (lf 29138736029715)) (node (lf 516145) (lf 123158993305676) (lf 516145) (lf 516145)) (node (lf 16577519767) (lf 134702926594110) (lf 16577519767) (lf 16577519767)) (lf 3178761)) (node (node (lf 119307817394325) (lf 116559775957036) (lf 119307817394325) (lf 119307817394325)) (node (lf 34088820293658) (lf 15033253984) (lf 34088820293658) (lf 34088820293658)) (node (lf 23488888927) (lf 101164197216264) (lf 23488888927) (lf 23488888927)) (lf 3244383)) (node (node (lf 8191210140627843104918) (lf 123157382692916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369543875) (lf 134699570298892) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 101165002522644) (lf 135805189808295) (lf 135805189808295)) (lf 15301927012))) (node (node (node (lf 1206988891270258692) (lf 8486529178191163850776) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12416589991) (lf 123157785346106) (lf 12416589991) (lf 12416589991)) (node (lf 62128917192781) (lf 1103500666968145956) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007221) (lf 8781505956480817807402) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283283) (lf 123155772080156) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 981901274113589332) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691900407449987481624) (lf 1103500668712976446) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3227927)) (node (node (lf 1270046982634954770) (lf 131952938975276) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 106115691405471) (lf 15435907174) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332622835744) (lf 828743704692031500) (lf 53332622835744) (lf 53332622835744)) (lf 83571943850008)) (node (node (lf 88521223381137) (lf 954865381221548086) (lf 88521223381137) (lf 88521223381137)) (node (lf 21878071362) (lf 1103489670777962516) (lf 21878071362) (lf 21878071362)) (node (lf 60480320978986) (lf 8781370837496880168982) (lf 60480320978986) (lf 60480320978986)) (lf 9150287705672744402968)))) (node (node (node (node (lf 1204359) (lf 9150395792063801491480) (lf 1204359) (lf 1204359)) (node (lf 6644097059) (lf 1008922871206674486) (lf 6644097059) (lf 6644097059)) (node (lf 118760544960648) (lf 137998776270870) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040902862) (lf 7010555469509138186272) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302673) (lf 8855211860285916020764) (lf 1302673) (lf 1302673)) (node (lf 12483657899) (lf 9150566950839874437184) (lf 12483657899) (lf 12483657899)) (node (lf 48933972369429) (lf 1103512761730449446) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410180837560) (lf 12348883024) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 152835740336151) (lf 8412526040109193527340) (lf 152835740336151) (lf 152835740336151)) (node (lf 3557179412) (lf 131955623329876) (lf 3557179412) (lf 3557179412)) (node (lf 52232909840411) (lf 1103503968992739416) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 15944730714125) (lf 8486367063997741006900) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197630113) (lf 1103489669972656136) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789603) (lf 882806691430170636) (lf 15369789603) (lf 15369789603)) (lf 98965106638900))) (node (node (node (lf 4630683653) (lf 8412580072309605793816) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 15033172022) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119860459299010) (lf 1130534358689366042) (lf 119860459299010) (lf 119860459299010)) (node (lf 140753663541424) (lf 8781623044573571514400) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 5570207763) (lf 1026906483658768412) (lf 5570207763) (lf 5570207763)) (node (lf 130303739125925) (lf 136352327729216) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564352199) (lf 1130507971886301232) (lf 14564352199) (lf 14564352199)) (node (lf 17248952545) (lf 1071964470836527172) (lf 17248952545) (lf 17248952545))) (node (node (lf 48930482233353) (lf 102266124582956) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416622745) (lf 136354072559706) (lf 12416622745) (lf 12416622745)) (node (lf 14832853205) (lf 675614717875765256) (lf 14832853205) (lf 14832853205)) (lf 3211601)) (node (node (lf 990878240020267148) (lf 9150539922645040398388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 1130488178260787212) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 828750302298767380) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 13691314252))) (node (node (node (lf 1122313) (lf 954846691000483864) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 105565599039546) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062970472097464516) (lf 1130534359092019232) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023635) (lf 101166210678822) (lf 2023635) (lf 2023635))) (node (node (lf 46731190542357) (lf 8412670146501176623132) (lf 46731190542357) (lf 46731190542357)) (node (lf 909355) (lf 9150611993433217990732) (lf 909355) (lf 909355)) (node (lf 1108004269683425430) (lf 138001998348358) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3293449)) (node (node (lf 101715631349897) (lf 9150593961442522431532) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911276699) (lf 1035953265735155812) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321423) (lf 7969849198544423469064) (lf 15101321423) (lf 15101321423)) (lf 3178857)) (node (node (lf 53330676293661) (lf 9150611980239078457396) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295867589) (lf 1130488178797658132) (lf 14295867589) (lf 14295867589)) (node (lf 1108012517094375590) (lf 7969849205141493235732) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 136348502524010))) (node (node (node (lf 86321394720901) (lf 8855473066865280729112) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879620745) (lf 1080966172667363386) (lf 11879620745) (lf 11879620745)) (node (lf 1728595) (lf 1103512761596231716) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 972874282441506864) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516071190661) (lf 9150611967044938924060) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686353) (lf 1008922871877861460) (lf 16174686353) (lf 16174686353)) (node (lf 14564368537) (lf 134703328395332) (lf 14564368537) (lf 14564368537)) (lf 3162395)) (node (node (lf 120407194837147) (lf 954862082686631988) (lf 120407194837147) (lf 120407194837147)) (node (lf 12886466718) (lf 16107044970) (lf 12886466718) (lf 12886466718)) (node (lf 123709890961569) (lf 7453151215494289850380) (lf 123709890961569) (lf 123709890961569)) (lf 1026904286984699928)) (node (node (lf 123705863938193) (lf 1116994970222805046) (lf 123705863938193) (lf 123705863938193)) (node (lf 13893165251) (lf 1103503964429336596) (lf 13893165251) (lf 13893165251)) (node (lf 16175177933) (lf 855785094336987158) (lf 16175177933) (lf 16175177933)) (lf 7084324427007554584600)))) (node (node (node (node (lf 1597587) (lf 954846689523843096) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 1080980466318344246) (lf 12013838499) (lf 12013838499)) (node (lf 58829040083011) (lf 1103469879971020826) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856716849) (lf 909828290536620064) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695903) (lf 7084360458003596869660) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 9150593972437638709312) (lf 26941055131685) (lf 26941055131685)) (node (lf 48384216547348) (lf 138001058709546) (lf 48384216547348) (lf 48384216547348)) (node (lf 2056429) (lf 130854232637544) (lf 2056429) (lf 2056429))) (node (node (lf 10671546515) (lf 918828887084285996) (lf 10671546515) (lf 10671546515)) (node (lf 99517816152213) (lf 123159932829786) (lf 99517816152213) (lf 99517816152213)) (node (lf 50033282596890) (lf 134706147213416) (lf 50033282596890) (lf 50033282596890)) (lf 3260741)) (node (node (lf 15944663597068) (lf 8265060178308352278580) (lf 15944663597068) (lf 15944663597068)) (node (lf 1153027620231053472) (lf 1130514566271811592) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1876069) (lf 7305766414088694906892) (lf 1876069) (lf 1876069)) (lf 1035926879402246196))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 1117018059967332406) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 1130496975696117792) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 855785095276511268) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 1116978477548355612) (lf 12013707411) (lf 12013707411)) (node (lf 130303739076749) (lf 8855392030659290234956) (lf 130303739076749) (lf 130303739076749)) (node (lf 16577667271) (lf 1103492971191943216) (lf 16577667271) (lf 16577667271)) (node (lf 3162371) (lf 1071975465952673872) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 918828889097732140) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711688377) (lf 9150612004428334268512) (lf 16711688377) (lf 16711688377)) (node (lf 15101305037) (lf 828750301493461000) (lf 15101305037) (lf 15101305037)) (lf 3342673)) (node (node (lf 12819112095) (lf 981883681927544884) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 1130494775330652172) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 8191075026037589147668) (lf 61029942616103) (lf 61029942616103)) (lf 1117009264881107028))) (node (node (node (lf 145137145552900) (lf 981868288764755992) (lf 145137145552900) (lf 145137145552900)) (node (lf 1368103) (lf 8855392020763685584954) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 1130496975964553252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 855775195645329446) (lf 2056371) (lf 2056371))) (node (node (lf 46732801122309) (lf 9150539909450900865052) (lf 46732801122309) (lf 46732801122309)) (node (lf 1450033) (lf 126457528238156) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 134704671424600) (lf 66526963769429) (lf 66526963769429)) (lf 3244301)) (node (node (lf 6789122479188201341064) (lf 9150611975841031946284) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126004372998078618) (lf 1080989262411546724) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008928926708908190) (lf 1071931485487693832) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342697)) (node (node (lf 1297089473536073756) (lf 9150620987438333214772) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 14295801989) (lf 1103473178103300116) (lf 14295801989) (lf 14295801989)) (node (lf 66527500755045) (lf 999880487445594132) (lf 66527500755045) (lf 66527500755045)) (lf 6346382606463792283672))) (node (node (node (lf 112710479126669) (lf 1116976278525526040) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882275492) (lf 131953878499386) (lf 101166882275492) (lf 101166882275492)) (node (lf 6107586579) (lf 1130500274633703462) (lf 6107586579) (lf 6107586579)) (node (lf 2039929) (lf 104465953325118) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 9150620974244193681436) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 1026937270387376212) (lf 3691421747) (lf 3691421747)) (node (lf 2040025) (lf 134703462613062) (lf 2040025) (lf 2040025)) (lf 3326235)) (node (node (lf 102815008776339) (lf 1035926877187260468) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362584112) (lf 1130488177992351752) (lf 4362584112) (lf 4362584112)) (node (lf 9445746397716005191840) (lf 666609717644263436) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1116976279532273688)) (node (node (lf 123708011454617) (lf 1026926274868150326) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503843527) (lf 1130493676490096662) (lf 15503843527) (lf 15503843527)) (node (lf 15906480301) (lf 7969849206241004863510) (lf 15906480301) (lf 15906480301)) (lf 774702705905336344))))) (node (node (node (node (node (lf 548883) (lf 7527082313574408159256) (lf 548883) (lf 548883)) (node (lf 8265006124671624773776) (lf 1026932871938015286) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14564253893) (lf 1130500273559961622) (lf 14564253893) (lf 14564253893)) (node (lf 7584211047) (lf 828753601236353050) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552966797) (lf 6641602571436743295004) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 8412670166292385923136) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1130512369261789222) (lf 14295916691) (lf 14295916691)) (node (lf 8121024600) (lf 909834889216999492) (lf 8121024600) (lf 8121024600))) (node (node (lf 7822230220957885309074) (lf 9150666010240467468316) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170915) (lf 8855473099850629562452) (lf 12148170915) (lf 12148170915)) (node (lf 16711885013) (lf 134703731245130) (lf 16711885013) (lf 16711885013)) (lf 3326241)) (node (node (lf 981871590655615122) (lf 7084387492795500675124) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115691389089) (lf 1130496974085505032) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 828750301761896460) (lf 6913040483) (lf 6913040483)) (lf 1116978478555529244))) (node (node (node (lf 1409359877) (lf 83569997692952) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 1117012562409111606) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 1130500273828397082) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129386946608) (lf 8191210140623480274976) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 10805715081) (lf 9150395794262824747036) (lf 10805715081) (lf 10805715081)) (node (lf 26391299309580) (lf 125357211287616) (lf 26391299309580) (lf 26391299309580)) (node (lf 119311307415701) (lf 138000118448170) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007277) (lf 972881979022901310) (lf 2007277) (lf 2007277))) (node (node (lf 48929945346069) (lf 1035922479140749356) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098977826827436180) (lf 8855473103149164445786) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245001371) (lf 7010429355525432049672) (lf 122610245001371) (lf 122610245001371)) (lf 3260743)) (node (node (lf 121506572230805) (lf 112162266251316) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 134699302060040) (lf 5033746499) (lf 5033746499)) (node (lf 55531914428452) (lf 828744804740546580) (lf 55531914428452) (lf 55531914428452)) (lf 125353386082358))) (node (node (node (lf 11074183301) (lf 918817893981454360) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 131948912394294) (lf 12148121765) (lf 12148121765)) (node (lf 42336164282380) (lf 1130507970812559392) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023669) (lf 855785095410728998) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 9150449837458353291292) (lf 14161240211) (lf 14161240211)) (node (lf 1062946280693858444) (lf 8412724216084984234060) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16577716423) (lf 134701986414640) (lf 16577716423) (lf 16577716423)) (lf 3260675)) (node (node (lf 119309428007063) (lf 954857686116761644) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638576115755) (lf 126458870415456) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826911) (lf 7969732104954111623176) (lf 1826911) (lf 1826911)) (lf 3342681)) (node (node (lf 12819095703) (lf 1008905279691817012) (lf 12819095703) (lf 12819095703)) (node (lf 11953940565911115702276) (lf 134702523580428) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 127008828350631) (lf 855785094202769428) (lf 127008828350631) (lf 127008828350631)) (lf 1035953267681312868))) (node (node (node (lf 1253513) (lf 8855446045267516456984) (lf 1253513) (lf 1253513)) (node (lf 11879637157) (lf 119859250413626) (lf 11879637157) (lf 11879637157)) (node (lf 14966972615) (lf 1130507971080994852) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 7231979454286396899370) (lf 2040053) (lf 2040053))) (node (node (lf 117108257235091) (lf 1008892085552283676) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460909) (lf 131955086458956) (lf 12953460909) (lf 12953460909)) (node (lf 1549291054346960920) (lf 1130512370872401982) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3227925)) (node (node (lf 7969822190145161560200) (lf 1116987273641803820) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362592315) (lf 136354743648356) (lf 4362592315) (lf 4362592315)) (node (lf 53332287299617) (lf 6124985642184786214924) (lf 53332287299617) (lf 53332287299617)) (lf 702645113813434392)) (node (node (lf 106113677910169) (lf 131953475846196) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377182341) (lf 138001058529300) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621361844068098148) (lf 7010483406417541988374) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 8486204919017992585240)))) (node (node (node (node (lf 1204357) (lf 8486313005409049673752) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 1117004865827602486) (lf 2617548835) (lf 2617548835)) (node (lf 14497136836) (lf 1130507970141470742) (lf 14497136836) (lf 14497136836)) (node (lf 131957436235982) (lf 7969732118148251156512) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 918828892453732493) (lf 8264916049926136627228) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102815948431523) (lf 9150539929242110165056) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569923) (lf 1103500667102363686) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284664) (lf 1071965575314260038) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 7822230229749414133804) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1117009263874359380) (lf 1482805) (lf 1482805)) (node (lf 15101272217) (lf 138003608223824) (lf 15101272217) (lf 15101272217)) (lf 3260711)) (node (node (lf 1286173) (lf 102266661453876) (lf 1286173) (lf 1286173)) (node (lf 141300197744801) (lf 138001058430984) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181459523) (lf 7453250294686092181516) (lf 7181459523) (lf 7181459523)) (lf 1008900883591462956))) (node (node (node (lf 2483134469) (lf 8855274908481676066840) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338083) (lf 123152416636982) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982156300482) (lf 1130512368456482842) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1153054011731837104) (lf 8191237162221244547104) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1204243) (lf 918820090991263772) (lf 1204243) (lf 1204243)) (node (lf 97318390292621) (lf 1080969471202246720) (lf 97318390292621) (lf 97318390292621)) (node (lf 9002984002601856041108) (lf 134702523875376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249018097) (lf 1071961172301643838) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143619751945) (lf 11543167020) (lf 18143619751945) (lf 18143619751945)) (node (lf 531454995955236886) (lf 14630600794) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 9224371956933029609626) (lf 828744803935240200) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195211)) (node (node (lf 720662262378037388) (lf 8486457135990288580660) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 1130484879725854732) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260036) (lf 7010456383720266088468) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1116994971229945914))) (node (node (node (lf 1237127) (lf 8265096191712208519192) (lf 1237127) (lf 1237127)) (node (lf 15369412773) (lf 16107044918) (lf 15369412773) (lf 15369412773)) (node (lf 130305886871693) (lf 1103503965234642976) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 101166210482214) (lf 2007219) (lf 2007219))) (node (node (lf 29139004465171) (lf 9150503880653881835548) (lf 29139004465171) (lf 29139004465171)) (node (lf 909361) (lf 8486529206778466173004) (lf 909361) (lf 909361)) (node (lf 1108007568621060294) (lf 138001461477438) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3211529)) (node (node (lf 101715094446217) (lf 9150566939844758159404) (lf 101715094446217) (lf 101715094446217)) (node (lf 34088820228122) (lf 9150666047623862812768) (lf 34088820228122) (lf 34088820228122)) (node (lf 15101321435) (lf 972878683709308936) (lf 15101321435) (lf 15101321435)) (lf 3277151)) (node (node (lf 1318945) (lf 8486529193584326639668) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 1130525561656688652) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846534) (lf 972878684514615316) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1080990363466727526))) (node (node (node (lf 1207006483456303108) (lf 8855464059666025971736) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 11879637129) (lf 9150611983537613340730) (lf 11879637129) (lf 11879637129)) (node (lf 184724396580940) (lf 1130525563267301412) (lf 184724396580940) (lf 184724396580940)) (node (lf 2023543) (lf 1071950177185366058) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657349) (lf 8486529180390187106332) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030833297) (lf 119860995244116) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272277) (lf 1130525565012131902) (lf 15101272277) (lf 15101272277)) (lf 3277079)) (node (node (lf 1270064574820999186) (lf 136350985551916) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 105565935583390) (lf 131956831289446) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332220182560) (lf 7010429357724455305228) (lf 53332220182560) (lf 53332220182560)) (lf 918817895927611416)) (node (node (lf 106113677893785) (lf 1008908577555300406) (lf 106113677893785) (lf 106113677893785)) (node (lf 179227241013314) (lf 1103490770289606676) (lf 179227241013314) (lf 179227241013314)) (node (lf 60480320782378) (lf 7969732112650693017622) (lf 60480320782378) (lf 60480320782378)) (lf 85772107743256)))) (node (node (node (node (lf 1335431) (lf 98966247473176) (lf 1335431) (lf 1335431)) (node (lf 3615787041520735256611) (lf 1026937269984591926) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 14497136776) (lf 1130525562327777302) (lf 14497136776) (lf 14497136776)) (node (lf 1974385) (lf 7969786161343779700768) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 9150359765465805717532) (lf 1695889) (lf 1695889)) (node (lf 102266125508770) (lf 119859653066816) (lf 102266125508770) (lf 102266125508770)) (node (lf 46734814781461) (lf 1130534359494672422) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056411) (lf 130854232637520) (lf 2056411) (lf 2056411))) (node (node (lf 152835740327954) (lf 810742498040643628) (lf 152835740327954) (lf 152835740327954)) (node (lf 29140413874196) (lf 136353669906516) (lf 29140413874196) (lf 29140413874196)) (node (lf 50033349713947) (lf 134704670769240) (lf 50033349713947) (lf 50033349713947)) (lf 3178821)) (node (node (lf 18143888187405) (lf 8855301945472603127860) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194036617376) (lf 1103490769484300296) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007363) (lf 909828289194442764) (lf 15504007363) (lf 15504007363)) (lf 954862086109429812))) (node (node (node (lf 4630814725) (lf 864774698452910104) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 1035953265466703926) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860593516738) (lf 1130493677161185312) (lf 119860593516738) (lf 119860593516738)) (node (lf 140753663525040) (lf 999887085186564128) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1812127763) (lf 1035913683047727132) (lf 1812127763) (lf 1812127763)) (node (lf 130303739125901) (lf 8265096220299510841420) (lf 130303739125901) (lf 130303739125901)) (node (lf 14967054535) (lf 1103489672657010736) (lf 14967054535) (lf 14967054535)) (node (lf 17248952513) (lf 1071965570348154950) (lf 17248952513) (lf 17248952513))) (node (node (lf 396334361072533512) (lf 864785693569187884) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 16711622837) (lf 8486529217773582450784) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 8781325793804024987656) (lf 14832853197) (lf 14832853197)) (lf 3244369)) (node (node (lf 990879889489035404) (lf 116560312827956) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235375299) (lf 1103469879031496716) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 7010483405318030360596) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1008922873824018516))) (node (node (node (lf 145137145552900) (lf 8855392002071987912728) (lf 145137145552900) (lf 145137145552900)) (node (lf 125905692565637) (lf 9150503897146556252218) (lf 125905692565637) (lf 125905692565637)) (node (lf 990904631520952460) (lf 1103473179177041956) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 1071957877524906022) (lf 2023603) (lf 2023603))) (node (node (lf 46732801155093) (lf 8486457122796149047324) (lf 46732801155093) (lf 46732801155093)) (node (lf 516135) (lf 125358016593996) (lf 516135) (lf 516135)) (node (lf 1108007568620961942) (lf 138002266783818) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3326217)) (node (node (lf 119307817394313) (lf 123156845821996) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911211163) (lf 8855473108646722584676) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321375) (lf 8781505937789120135176) (lf 15101321375) (lf 15101321375)) (lf 3211625)) (node (node (lf 53330676293657) (lf 125356405981236) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369609413) (lf 1103469879568367636) (lf 15369609413) (lf 15369609413)) (node (lf 1108016365720617126) (lf 7453367392674450538516) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1106026))) (node (node (node (lf 95117487743109) (lf 9150620972045170425880) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416491657) (lf 1116994970223198266) (lf 12416491657) (lf 12416491657)) (node (lf 6107603027) (lf 1130534359360454692) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 972874283515314224) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235077) (lf 125354795368476) (lf 117108257235077) (lf 117108257235077)) (node (lf 132504104607889) (lf 8855446078252865290324) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843417) (lf 1103500669115629636) (lf 1843417) (lf 1843417)) (lf 3195163)) (node (node (lf 102814874558611) (lf 981883680853508148) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819316894) (lf 16643981418) (lf 12819316894) (lf 12819316894)) (node (lf 141302345441441) (lf 666609716033650700) (lf 141302345441441) (lf 141302345441441)) (lf 1035911486239457304)) (node (node (lf 123708011454621) (lf 12482723894) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630403) (lf 134700107366420) (lf 1630403) (lf 1630403)) (node (lf 16175177901) (lf 101165136740374) (lf 16175177901) (lf 16175177901)) (lf 7822194189957278826520)))) (node (node (node (node (lf 1597603) (lf 981868287690719256) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 1117009263874179126) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 1130493676758532122) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454063665) (lf 972878685319921696) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113260302041222) (lf 8264952078723155656732) (lf 113260302041222) (lf 113260302041222)) (node (lf 26941055131661) (lf 123158187999296) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734747664404) (lf 1130507971483648042) (lf 46734747664404) (lf 46734747664404)) (node (lf 2056413) (lf 7305793463174249873470) (lf 2056413) (lf 2056413))) (node (node (lf 711652314142883974) (lf 954857684640120876) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973625493) (lf 8486529214475047567450) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350171) (lf 5460866824533992112136) (lf 122610379350171) (lf 122610379350171)) (lf 3342661)) (node (node (lf 17594132365324) (lf 8412634130898297126964) (lf 17594132365324) (lf 17594132365324)) (node (lf 1153027619828400288) (lf 134699301863432) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 57731139264549) (lf 7969849200743446724620) (lf 57731139264549) (lf 57731139264549)) (lf 1116991672695062580))) (node (node (node (lf 13221568645) (lf 7822338305145354944536) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 15301640246) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 1103478676466827296) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 7305766427282834440228) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 10469425180) (lf 14161191059) (lf 14161191059)) (node (lf 792728653582860428) (lf 116561923440716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564253847) (lf 134701986218032) (lf 14564253847) (lf 14564253847)) (node (lf 3187075) (lf 122052770775120) (lf 3187075) (lf 3187075))) (node (node (lf 119307280507029) (lf 9150503889449974857772) (lf 119307280507029) (lf 119307280507029)) (node (lf 136902151184537) (lf 125359358771296) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101304989) (lf 7010483398720960593928) (lf 15101304989) (lf 15101304989)) (lf 3342675)) (node (node (lf 14966595743) (lf 9150566944242804670516) (lf 14966595743) (lf 14966595743)) (node (lf 46734412128261) (lf 1103475376589717516) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731273252903) (lf 720657311219318804) (lf 57731273252903) (lf 57731273252903)) (lf 14228185172))) (node (node (node (lf 17716936713) (lf 119856968712216) (lf 17716936713) (lf 17716936713)) (node (lf 6912663591) (lf 9150539925943575281722) (lf 6912663591) (lf 6912663591)) (node (lf 1062970472097415308) (lf 1103478676735262756) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1859795) (lf 8781505954281794551846) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 116558702215196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477613) (lf 1080976068272013388) (lf 4362477613) (lf 4362477613)) (node (lf 53332287332377) (lf 138003608961118) (lf 53332287332377) (lf 53332287332377)) (lf 3260685)) (node (node (lf 7969714099905612644488) (lf 125355869110316) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004372998013082) (lf 1117018059967381604) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 5534689831825006821388) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 1297089473536073752) (lf 126455917625396) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 15369543813) (lf 1130494775867523092) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642343) (lf 972858890352525332) (lf 66528037642343) (lf 66528037642343)) (lf 702645108377616408))) (node (node (node (lf 112711552868493) (lf 10201415704) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768164659336) (lf 136351925076026) (lf 96768164659336) (lf 96768164659336)) (node (lf 12470404363979179180050) (lf 134702523793446) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 66528440295513) (lf 972881985465417790) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117110136348821) (lf 126454307012636) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 8855464092651374805076) (lf 3959857203) (lf 3959857203)) (node (lf 1777817) (lf 1103500669249847366) (lf 1777817) (lf 1777817)) (lf 3178785)) (node (node (lf 120407194820755) (lf 98963160481844) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362584096) (lf 1103472077786349576) (lf 4362584096) (lf 4362584096)) (node (lf 1153045214564941984) (lf 8781316788803793485836) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 10201653272)) (node (node (lf 123708011454609) (lf 1035933474257109046) (lf 123708011454609) (lf 123708011454609)) (node (lf 1892551) (lf 1103473178237517846) (lf 1892551) (lf 1892551)) (node (lf 1080994217999302828) (lf 972859989864153110) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 8855211858086892765208))))))
set_option maxRecDepth 524288 in
private def p36555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1c77689e305fe3eea557c379155e3bb27e3cbfb185a2aa4639c2cd184d30de17f835094a71a645294a758c3a29d2529caaf14a52fee5548fd51f8e309a554c28915523f541448aa917b71a641b8838518512aa67768aa917f62abe525836515652aa65ed82dd19e20df432c864904e61a742d88c3704da194449b8aa105d62abc2ed8bd5155130de173833d05e625944ad85e112cd2f6e5ed8bfb85ce25a25edcab31dda333c1b28a4a97ab17442ea84690c210a261448eec9777086c14b434783860dda144c289068e0d441808a4a868f0d1c5254bb58056016a1a3c34706c60a6c32486590d361a741b287d715662eec614826904e60cc419d8c21184e0e744f1887f06560a7c5fd8bb50376047c05180431f2a006c0468bd504b6035c2d783e116212eee324865d0cb21a7460f8ae513c608cc2d88b60868f0d1c1b186490cba196434d869d14960d945598fdb15ca278c7ee833d16ee2eec0dc839d05e62dd42d88b61046617846394bbb867621fc32e8ae513c63dac32486970cb21a7434c818d01762eec2d88b6104662f6c61b4bbb850e0e446848bbb178a0a846304fdd8d360e6c0dc8d0917920a846324fdb8d2e192432e86510d361a641168fbb073606e4347818d03122ddc05d81ef03ee0c8c43f8b4d1fb6278a7ddc22d1f753f6e2718ecc869f1774341428985120d3a7b5c1c11ed53f5e34b86991fad3f6634b8699004a009c5e58beb1faf02ec0d2818a9fab070c7b94f9581463e52372c6e50eca1b3a1a6c2ff06992e965d28b7c9fa7196432885d50c293f4616482cb18f13f3e235855c9f9b3e641cf4fc785ba1a6c34e8f9f1ee602747d6c6370c212ff60508fac97b72f6c0918bfc9783013c0e3811e97773f1c5dd8bc09f9704a402b4fc98d2e328c78e8ca09f8f0a8c14f8c5c9f8b1c0c7e1c7610da12e6634b8b9d1e3a2e627acc0af016e3d627e0c2ff06253d667ac8c209f7f02741bb4fbd86ee072c26c4fbb86620c4c4f14fb9831e05ba5ddc29d17753ede013805699f71a647cc45c39912170c67d4fb58eca1b6a7d9c04301113e7e35f82cf1f3d3ec60fb839e9f5f01140464fad807202227d5c69914e53ea601c803b03693e9e3b087249f4b071c7b94fa38e221d443944fa1874e0fca7cfc6bf1eea3e7616c8c7c9f37006c14c4f99837a0dda7cbc05700020442389c7610dd91b2636487129f2b06a47b24f818ec61baa7bacccb0d7e0b541678c9a8df71d7c37d4ccb8d323e0a35fc69d0d323e0435f8ccb1eea3e261608f8384420a627bfc5b907e5346e34c8f829997346c6658f758d323dd41b84d1b8596325a35fc6bf1f020ae466582b31efd34260d18f848d7f3e047c9869d0d7e32b416282d104ce325a5e9c7650ded1afe5e98f811f263e2462a829b0d321a5c156829918ee006c00f802f1eb230d40c9806d0db21afc37a8f9506e602740e581c7086e346c60d8d09016e14540b74f959f023dd47c9c69d0d323e461618f8f858e3e3610d82989f171d8c3904f89837a1a641c583729f033e046724f878dfe076a7c2c6990d2e06227c0c6991f02332c7c1c38506e13e067b48f7f859232b2362c6c50dda044a7acc1c31eb13df605c811e9ef71bac3b186cc9ef31c047bbc7650dc93dd61c28ce49ee71a641bb4f718b1217aa7b7cf1d09b13db634c83709ed71a6434b8f669ed31a6414a4f67818206327b2c04101113d8e34c809906ed3d8634c8f5f812a0dda7aec69f0cb619241ed84aa9eb7093c5724f598d321a5c0c64f578cd60f542a084aa844b088c11286649e5f1514797468d8cce141c3464f5583f23d4e178839e9ea301f422f4f4f82d606627a6c6670d5e1a3a7a5c6670d5e1a327a4c21f00413d0e333848109e63d0a7a3c4770a350ce607883389e8b075c1bf4f4381fe12b219cc667060a0ce41914f418cd6120427a854301e612b279fc1d506fd3cf603384169e77199c3464f3983ee160a79bc69906ba0d7c185829285ef0bdc04f4f35803600742cd4f338a8a01f40fa81b29e6308a41494f2f83e601f40d94f2d8782002c38b87630d793cae33485af0d5612aa794c21d04360d82793c3611e4b086c1494f218d4a14ec7904f238d4a14f4790c205040606f41cc4f1f863a02f40814efb8c3e3bea26bc3b309ad3c7623083b3086d2b96336833106412b6e09c8ad98172040a569cad315b2176c2f08ada95b32b942ee8ad895a72b5456985df159d0d8634c83609e37025404b855c9e33025c04e82029e2f001400083ed1e2b044c789c7271e231d7c3774f0f860a0c82786c1bf0ab93c2e04d8020843f087410f86649e13118c21b4f078cf21a32782c0a7037605041004f038c5a3c06235809e9dff14f422d4efd8ca6197c2694efb800a0fb477384708d2b1acc34a4ef9814e06ec0a082028e931d8c3a44ef782723bd605c81049de714f422f420b812602641034205841602541024ef18a1a1a52777c6670d293bb634c8a789dd702ac17c4ee988de3b9e39087630e65135e230842e89a3135c32a84d0974b2e7428a8ba49dcb19b412785b6848b096412280209dc719cc770c4e30d093b7e2a286ac9dbb107c28c4edb8cb619342fe8ed98a7a1ab276bc41f0a393b562e58ec49da7031c0c34ed18ce61a12767c485090e0082766c6851d9718f41894ec98a12204a763c30106ca0d2a762c22104c9) (ReplayFast.packedGroup 6 0x71c7ba8c41180e185462e8129016e16e465d8c8582263c4c1f84c678bd229e262cc023199630041698c9a9803008c665809d183618447ba8c0098ab33bc0e48c0e98371a6c34e86369803404c362c2cd193d008e04e86c50c22008c0e3869918020b5c16582d1193e1bb465a4c01813a1b143088023038e1a6464182d3059a31e463e86ed85d60a52362c023038e076636282d903b11b1664b82d719e5008e0118c010d8a0b6460d46c58046027434c86c51806300414a861105960bac60346c580460b4460040238d8a0b5c01186ed0d89008e01186c5013a33ec7b682cb05a20b646208c3d18aa3da41768610987706fc0e58c468ddb027434c82cb05a20b6465a8c9f19e60a5417586108d8b008c08786db0d2e194432d8c21187633ec0df8c8319221b143768bc58d2e1a647ff836514cd1b160118c3b037e324467d8c830db6308404e86970d321b1464b8611178a31e414c8295003e10dc644851517be0bb48054bdf8d2e2a5a5e2c023187633ec80246ed8a2a3dbc64446c5804630ec67d81d985b6320a011c1d900461b147ac8bc48da3316402f46c582521b1438187610da21bb402b81290002044a362c6c5039604a40ef82cb198a15946604711816e044a362c1290db6346c61480b70d8a319462c870e8d8b3fa41688c9c83b3008c09486db0d8a07641658711185a32d405b81111fc21bac0c781930ec62f2c366805910aa00a4633471185ae0762362c0230d8a076664181d9177a40341698c7883b31b6c610802302521a640c981d90de21c141a4875f18f21b7c14a829b004a01b2378c0b70e211b1636d8129065630b405b86f1031e1b140ec46f18656043c630802500522f2c633885505963fda011c37900462f7c3784c618db630b405b812900b231663668c1f8ec61bac08946c58d8a1c0a5efc6db0d320dc41958c2d016e2f1609481130dd61d8c366812900bd1bc61bc869900460dc409486db1842320c05b8365190220cc378818f0e2305b436286f88de31b6c61081cf0d3e1a6c34c88c3032207545ef8a6d02a6160a011c1290db632143788c2102221bac3b186cd00463164387c02900ad008e04a8057004600945de8855011231f41598fd08de31b6c165870f184e1bc460f8fe905a2308a378c1290db6027410786f105b21d4461a87111f2d1c3e1658c610252044437587630d9a1c3c5e28c77804a015a387c12902221bbc3af870f0dd61d8c366809d05a2015c16c8003005231dc7cbc2610b72185263bccad1fd231da642cc850d3e073c36d81b318c304a47cb81110dd61d8c36686ef0ebe1c3c094809d00ae0b2c16882d9000600a463082611fde16e430a8cac9f2f1b6c16582d1184e3fbc6114c858d3e073c36d81b3031e04a404e8697184202dc08886eb0dda1d8c3b086cd0df205b40b78f97191210cc2258f7f19093e5e28a8c9103960d9c64146db8d2e1a640e181b91f2e3fec36d900f190630ec7e5900718f23da414c829b0036062c0c78fd706f631f47fe8fef0ebe2ef436f806c9faf04a47e581d91fc21c147f6875f17be1b7c7eb806d1779403e66581c503863dac8088c9f19960274328865b05b6403c656501385a60b2465a5011838a070c7b5809d0ca2196c16982d519e6403e30a85cb09b140261698ca898bb172c30a46db9ff63e5c0dc81c30d2e1a6462e8c83187604a47e5900718f23da414c829b0036062c0c790090eca1b6c0368bbd201b3fbc805c2cd18f94026380836903b1401e7cb81c3200b0b4c6414fcb804a009c5de8fd717bd3dfe015805898bb3fec0dc81c31efe1c843b186cd18ba00a48028fcb188d401662e80291efe1c843b186cd19963fec0dc82d31f9630f2801c2db195931760e1900304d2401462e50039996070c64e9003200b0b4c6335003999632740b48289013a1a6c34e82672006335c2f48fad2009400e0e28f6b0d2e194432d8f6e98bb332c64e826918b93dfe0e190031efe332c04e869705a6328c7e49007086d3dfe04e80990d2e33a478e84371efe339a803c3a107d9400e66581690512070c80185e905b6327a802cc7704d23392801cccb038602748018615199616e47d085cb19ce0b4c650500399e60b4c6564ffb9f2e070c7b58c01181e332c1698c029eff007c1d08f7f04c93fe62b284729f2f070c7b58ffb05ae3fe2378c6d50de23e5a800c3ff0ba93fe67fc81c303723f64623812900ae1b343b186eb02293ffe34b8a289ffb1bbc09481149ff33fe40e18f6b1ff70b5c6074ff98372070c34b869906563f64623812900ae1b3c3b286db05960b4465a8c9f1ed23fbc14c829b1796006c036818f03153fde65a832b180d318634c8c611f1a326a7f4c21b1fd11c6e3b0871a9feb086c1614ff381722f027f8c7150e553fbe34c82af05293fb605980b118423dac6004feb879a09127f4c699055a0a5a7f3cfc503b13f9603680591fc73f0c36e4111816e0442567cb1f083e2b3a7f0c1d902221c4c3814fdf89b615f27eec73d1f671c543704855814a0ae47d947e98fd2034c06b88d88fd3215406d87e89fb718042ec4fc787fe13625fdc47709c21272554cc2d1ed6303a529c2ff06290a261448aa917f63f1c5298cb50592327c66582cb19053eee21b8ce89ddb11a426c4d098d361a747d64aaf8d320a62529c69b0d3a2abc4b48a5307320e7419881b91a12)) (q (ReplayFast.packedGroup 6 0x3e140c680bb182e32b4643c0a5015606da60bc36b18463dac60186970d32008c0c680bb17c20494013828908ca11a460b8c2f0843108463ccc5100b131867c586cc97bf0dac01186970d3230b45ef8c9e98ab0b5c63c4c1b85ae306a617c36b00461a5c34c8c2f17be328260dc36b00461a5c34c8c2117be31e260bc36b00461a5c34c8c3119462f7e7cd818c978b2f145ef436b80461a641bb836b2026306c6658c16987b1a5c5994c1b983630f2628c6cd0e431d8c39083ec987b0dac61e8c4399060b2c65a4c3d86d631f260bc36b0d8b1b1464d436b80461a641bb8c1706d60b4c667436b86d6332c64e8c1784da0dae011869906ee0dac675836b05ae3232600c7230e5f1d94397436b86d607647e983ff0c292f2e34c8295177b0bbc04f45c38156080a1b5c36b0b86339c23481d88b870dac2e181d88e57063c36dc0450115170e23482d7190d0dae1f5836b1fa607621b5c5c3190607641b5846519d20e9c36d8fa10b7e33c236dc7230eca1cbc211843d05a22f2c7f78c9e8b870764232869905a60b5c36d8c79074e3fbc14a83ed177a0a6c395843d1f66311a1b5c0230d320ddc2e1836b187a008c6008f7303b130062e18c010d361a747d6802318aa3f4a1b5c5c318a2310c1b58c171a123dd46754c1786d6310c6288c171f3e33aa60bc3eb0b863f4a1b5cc430d2e300401185c30aba157c6288c171996318462c8f7506d5305e62186971802008c2e1855d0abe31446308c169887170c600869700461574621869f0d3632b427b8c5c98c3184430a86170b723182644c697086d31861f88ee708e5310e62883eb0b863f4c62c82d918c1170e6288c0108ce11ac2e18ce71f3e008c34c8c511802119c64485c398a2300423585c319d63e7c011869918a2170c6758373070a336a2e1cc51180211ac62c82d5180211ac62885c31886332c7ba8c9e9887300423585c318a2305e62c82cf1f39170e62885c31996310c64f45c398a230042358c5908c6119c32c86510bb2305c2e18cc1198a3fbc16c8c7899831a7c34e8069087a116c66045c38b863eaa660c69914b1305e62880230d3205ac60b8cc1198a3fbc64f8373070a3272662cc51180211ac62c82d91779305e6288c0108d631642318c169983009465dc3a7087a01bc36e87258ec21c941f64cad80a2027a628c2d318a132a602f8ca79f8a077a62ac05318a93246021809098a33004628869708c610dc00f869905321a5c01184630aba157c21b83a1086610e420d8fc907da1c843b1873308de329a628c2db18a1315634f86970d36119c62a855c98bb02ac2c14c51980231746568ccb18a13176011869708d615742af8c91199631743088ca10c2e32a439087630e6611cc6534c918046324463ec2cd05ae31f2654c6db192f0e9c1f64c918d2e11ac2ae869f0cb2194434d86150baa014c62ac4b70b0602ac04f4c0198aa300416982d518b132266738373070a3352630c0230d32320c630837298ab008c34c8c551912332c1bb8c9e9913300462a8c5900461a640ec82cf05b20dcc63e8c61870a320262cc6bf19e531566008c3b180231461b181d8988f00940384c1785b23222600cc01182e33bc60dc0231ee5305e6008c4720113006011869f0d2e1a7460b8c51182e1844600851500461a64674837318363d8c17b4c1798021454328865b08d2119460b84d898a310cc21b801918a1300616985150d2e1b6c6008465003210da628c09f075a117c0528d08988f332c16b8c909883029431b4c179f4a33a2600c51500461a7c34b869d0db611942198437003e0eb422f8699059a027c14c80a519351b6e6518ccb022f0b5c6444023822e008c04e8c17022e008c04e8c410046332c36d809d022e30f435f82d51802310e68d8c9c8db7008c08b809d0db6071c61e4c17837a30f2609cc170a2a304a620c1cb187b30f416982d519ce31746794c3d9996327c6508c5d0ded1b0e3b086c28db7300401186db039a346c08b809d18ba33521b5c2d5193d045e08b81cb022e071c1b54117987a045c0118ccb193e0b546794c3d8046045c61dcccb0ded303e0228088980f04940894bdb8252044a533c3ad086d1bde169900286d70fac328865b09b1045e37b809d0c22185c30a85b90db6008c6658bdb180e303c1f8809d0d2e1a64393875f0dde0b4c61e8c23194e06ec2388c03087202dc219811719460dac28a8a66981f008c66586f7181e06fc8044c0f980e008c66586f705a630f2603c09d0046332c36d86150b721bdc60383f10e4e1d7c37782d3184632a40e48c0302521c42603c09d0046332c30a85b90dee2f6c30886171ff20b4c6534bdb8d2e1cdc3b0872507de0e841d382d3086e328a37bcc010db61bdc5ed8c2c8def300404e86110c2e18542dc8697180e30ec6208c4719d606ec60780b707e21c8439187270ec61d943af87330dee1bbc2388473022610e42af81210866333c67483910a2a3ee41024c419802346c0de8c42987730ec67781bd18a1301e04e86150b72301c2a381cb18aa04a405b8c411e2a0fba620c00518c1301e6008c0719de346c66f4c07813a184430b86150b7231640e38c41016e301a62cc09d0d2e33ac2b284730e6e1d8439283ef07420e9c7dd4c41839e300436d81cd1a36302a613cfc30e6d301e0948c849803008c36d809d1802309c62c8cb5037a) (q (ReplayFast.packedGroup 6 0x33a623b85189937071c1ba426199360982673c04f038e027a672c0250882337e02c8fe300dd336e36b873d08e5335e09e810299ab072408f4ccf9f023e1a665c139040133161738bfc980f013c6034cc18b0e169a65ac34902d932c61b6809e9953072c7804ca3820a043405e8320994313c42408f56993f159c2374c9d87460fb264dcfa307e1323602f8c87984e11ba641c56718fb017c639cfc503b531be220806e98cf0164632c6cd1f021c4262ac56703b5310e78886c6857b0af43564c3d800a0fb261dc01b04b530d6074823d004130c624c80de985f072c1ba4c2d8d9a017a614c34506ed308e1a2816c9843087c12d4c1b8052016a60bc66d0cce0d0a60ac3a307e5304e05c811e9817006c061832304b5300e1b1837e97c33f0c02f4bcb831e2ff25e2cfc300b52ec61d883af0cc9044602c8f7b02212eae3578eee97530f5c22a476584b61d8e2c980208ec3199c783475f8a8a3c8a3aec5431e411d6e3338ef08eb311b422146f58cce1bd23a9c14317551d0e3b087588e5b1d843a1470d8ec21c32373c7610dcd1af63b186bc8e2b1d8c396447f8e2a11fa3a8c7150eb91d3e38a87528e8f1c543a3473d8e2a1cf238fc7150e3d1d163a8875a8e7f1d7c3a747198ebe1d12382c75f0e091b063b286c08e171d9438c46cb8eca1c2a23fc73f08fd002e365800a8d8f1b1c00546c18d82002a35ec6bd00152e962a18f42973b011c78f46958cce1a522d8c6690b610c963368324864f19b41934b9980a23b52132c05104c90d7634c835c895b19ac256452d8d2e14b2297c6970a5d14c634b85308a571a5c295411f809e047a2d7c6690b5d16de33485b68b6719a42d945b58cd216d2259c66b096512be33584ae895719ac25544b18cd612c2191c66d06450ca63368328864319b4190468f8cce1a3a349c6670d251a46333869086bf1a641af435b8d320d6a144c41b0511008e0118b98972719dc7a54b8f8cda3c3a5c5c0511d892e1e0118b9c970b008c5d44b81826a076a5bec04f0376050c08f40579fce015a557c1bb009e04e47be4931816606440b647318ace32a237bc5fd05811bd627e8f068ddb17f422a46eb837e15c410146c58aba122429846bf8d4a0e62144c1171faa1a5c35f8b2f0d7e1b1414446bf822e346c61481170d320ddc04e83710d2e196432886c505e6184435f46c5822e1a641bb81cb1a361baa361c7150e611afe2e886bf0d8630f2210c7630de9045e2108ccf022e1b1408b8c7c8843045c210827118fa310a210c02317260b345c541178046045c136826f171d0dae00e83e8822f045c34b869906d606e40c6801b155e1bda1b5c0231806045c0b48f6b05121a6c5c2827907361bdc7f7869f0d3a116c5e28cd7083e302c508832b1901045e011811706d62df41388c2886d7045c0118bb1022e332c34e8bcb170e0dac138826b0582335c376842117c11bb61a486970d3232c466f851512620a74632436b970e0d245e581171996008c3768ba506d609a45c7436b80462e2c34b869d0d322e04160836a975701440dd811e974b008c2108ba48ddb008c5c58b9d0d361a745d586330dd92e1e08b8ccb00462e1c1388c9c9797045c1378bca980f06ec04f4bcf803e0fa25e5c02304da2e3a5d8cb9304e2333a5d0c3ff09a9045e5d0811718852e8608b8c7c94eb187c23945178a2e1912376c0230d322e1c5d083490bd229d2361c60316510dae14e8930841b1ccc23741d989ee160a0a2c409099d045e0ec8117013a184434c86ed0ded045e0ec86990dee0a6401186510cb608342358469022e05145be41178dee0834234846b0d320a6401186510cb6045c5c98145828a1362106c6990532005c5e58610822f1bdc34c829906d62e140a2811706d63fbc34c8299041a0a5414d8fe9176202dc361851505ce2f12361cd0f1a0231bc5e783a7005e10f4038800b0d861b725d8c69d0d3e116c34b8c13182a2ec421e8ac4828b006c00b86510cb6047c0a284ce970b008c16b8b8498072e4c13c8cce97d711a404f4be18d320d246338ce4955302a404f46f78dee0b4c1688c828def315464f46eb8a2a337a1b5c46b1fa5008e34c802306ee0daa210c46b1a110dae210836b155230b434b86990046063405d8beb024a3edc36687630dd602bc08946c599961b12210c42118762f82210c6f7084234225f0c42118f92f7e2b884d48d8b404c36246f7884211ac37b8f6b0ca2196c77646f786d631ca210c4210dee316416a8bdf0def10845f086990d2e008c0c6801b05321bda5f0c36b05b630d2210c36b00461a7c34b8699084230b47c2818d002a02ec60d836b155230b434b86990046063405d8beb024a3f64232846919d2339c377c3a718f11086377842117c21842210c6ef0c2210840118fd300a60bdc5e24be180460bd465646ef8dde11a41698c2e8ddf0dac235846908ca194432d86ef18623dac26c46ef982e332c04d80230d2e1a646108f6b031a006c05780bb04ca16e47d0872705a61d7c6018be10dde301a610cc1719960dac1698c22982f008c34b8699182e063400d829905a6315260bc36b05ae3082210c36b00461a7c34b8699182e30b47c2818d002a02ec60d836b155230b434b86990046063405d8beb024a3f64144846508d233a42108ce69837321c04f4c1785a60dac011869f0d2e1a6460d8ccb1846) (ReplayFast.packedGroup 6 0x1bcc3a7854ca2c7195c26c516184660c628afc5f70d592e1e1448b86842b18f418a4213842a084c322515d8b2216c28adc65f0ca613528acc66d1dbd455e33d91448baf1adc88c45d38bae194c2e951558a82401a8a9c5fd204145461d38422a29f11dc24d4f598f261e7c11987ca800700240018f58a29b17cc2d7514b805601641e191498e161b3a8a3c537217144f6027804d2279441e33c9106a287014c0268416a0ff41fc33c84fd01360264029804f228615728a2c053009e120426a507f809e13f483f5143891213528a0cd4f025634ba89ec785227a3494027804d227f048c697513d809e1e140268d3c8f0b1e14094812f1b4d1e166da81251bc91e0e3c18784a277014c02885910ba944e6369872707da001402c51378cbe198c11551358a7206da899c1090206150c2554bc588de2f1439b5131812e1852897c44b225b0eb421745258a4a06320b8c51502e144ae24583b70cc944a629384d68c6b01241f484a7082d18c631886a30c69449e0e7837ea24b07441bf512388ca0edc21851219f4a442a88fd11f22421f9406b88d4a243034c06d8850a23f203445080d513591e163b3877101b61daa3c1d11f0f06035c3c2511f81aa034c3cb47f38fe601ac3ef511d904a1774411511b80d6067a88cc6990d59445e3388680a22b1ae435651138a0e3d5a888c641062d443e2c485a2a21b18ec24e510b8a7e15fa884c5a50c721a0a24bc63f092e169a883c33d21d144163559103836606c4020808ca20316442d750ff8b0e168a87ec30901da0c9a87dc6030b1a17aa87cc5fd010e0b0a87bc3cd07be00821b5c00f06d543d60228090a1e711d432250f181960c5a877c067050943b633a858d0c8943ae065849c9ddf1acc27e8eee8ad311b42b450e98d661a3a873c2dd055543960fe839ea1c7019c0b250e1877a126a86fc54508b543761798636a1b7019c27f83ff0829436627f84d2a1af035c18a50d581b60c52869c0cb217d434628184aaa19f19cc34150cd85fa432e0698314a1930bf418a50c78d560b0a862c67b1741430e29d84ef200d43062c485a4a17f13747ec50bd89be421285dc41f0be142c623b84df01ae1272702c33f1ddd3626180834a9b07360c8588db7032a36226c1cd831c0942e633686aca16f122429850b5804a01647f18c46a16713747684d85832e06446c24daf88da01ac6cc46918cf2140435986909b0736bc0cb8d82a16306440c98d6e86970a341a550af8d421a6c856c22704521992855c66504520d82854c20f0d79429e2188437214b14dc7dc50a3841e08d2850c333213f03d41944eb38082427208ac12d022938be2b0854c9c5b38b42b085671c5d38b675985651c59427605282af0119426e0559060a13302ac84bc1bf013d42563388682a12717842d450918bbe1a0a847c1bd06e94236027907ea11714fc2778f6f89023dba844c5890b4d421e32f85d4a10b11dc24e4d71887a10ec6b8508385c60df282ec67920b9420627587470dad41fe02984d0a0fb3d0c1f8507b804a10f40375079808e042283bc5cb04c941d637d86df00dd41ce05b816ca0bb13e482e5071984e11c2837c4771db941b62af846e98cf00946334c31806a30c2835c49909cd1b9624c86e500b141a61aa8370a0cf02c405b8d608dcb1b9406f506599b60162831c6c10d9d41860de809ea0bf012c010505d8d623cea82dc5bb07e541660e1835706e5415e1ab8290889301ac22450558bda0d8c143835aa0a70aec828c0a50119413e1cd81ab0d5941362a28087036d412e0fe853b0b0541262c385a4a08f0b9c1cf5045866e0c8a821c33d0d2941060788322a07f091c190503d81f20ccc191503b8d661ab281cc53b0d5940de29d84aa821b02ec0c24107821a003c083503587ae16ba819c4ab0cbe16ba818c4831ead40be24184aaa05b13cc811502b8d5e1ab2814c6410b4d409e2f98636a04b0bf418950238a6a120c256425584aa0c9a810c08708bd407e35b82f30c5d40761ed901b890212ba80cc4dd0d09405e1ed84b2a02b093c194501389c21a12808c6b90af1403e0558579037e3c0a806c6b50d59402e0338166a0131ad42c15007890212b277ec1191df9401626d8578a0071ae40fb839a9fff14e47fd4ffd877612aa7fdc17b0a593cae1ed8f2a9fef0bec18a4fef8b2a00827f6c4ff1fd3019c20c4fe78d6e3f86179839e9fbf1adc3564fd9893a3f5e31d86849fab075c2b74fd18c72168a7e5c0fd09611d8e2ca87629f93120c2954fbb82f63ee6244852c9f67191c3564fad839e3f7a7d5c4ef0af13e960fa81e5013d3e8e26d86849f3b03fc1934f9785c60a9a7c3c0db03393e1612783209efb0cec1cf4f4b8a0e3d2a7bdc2e707313dd60ea819a9ee716242f84f6f81fe12b27b6c4770a390d1e1ab83469ed7028c04f4f69886610dc1d68ef29ec70e9c7acc3f31e87318402d46d99f021b62791c53f036d3c8601c808a9e3f1564244852a9e2b070406081849e1f149476945818a1e15ee2c086a50af53c1e062830503091d96332821f0ec93bc624485330a9e14aa776c11f0976059a76ac0bb037206840c24ec5806211040384d1b89ee15e2687c1bd041134062cd866499f70e440558f950352010415d82b90116328c2a0866b19e133ce2a186ac99e30e543564cef890212aa665c1a9199533ae05c813b023d)))) (q (q (ReplayFast.packedGroup 6 0x17c447a8639203149ee2f086830ce6286a93cc2150d0549de8648a48a4eb05a49065269a166226a932c35124ca026c21386f524d249ce1eb921ca4e3164492e52698d4a0a3c78e828724d2117c0428021091a498a937c1d5033d49a620d83bb24de492490d8f7311ee49a4592526f93c62c441dd926aa4db161c2ed85a2a4d72cbc482926981b611dc24f521585ce4852933c477231949961a88437076a3c74931c67909fa133a92fc283055a0a0292ec6770b9d36ce6d9850124a9496e48080db1619495e06d80d70fdd49561da801d0cf2482608f84d8839b339c0e6520785d618ca8d1c021061a36f624686649b6719e426786631da62c62673c46505d618c258cc37506b907361758351086e0eb41db85af06a20734159925a839b0d4421b9257076a006478e82c700fe027c0e690610376458c1ae41cd88360d4478e9251086e00641da83ad003a004c085925724ba0b1c226807f013e468c14381cd06c6339c92a8b1924be3dcc6d98af111c649045154db3960613646d98b8b0b9218c258ccab3163236e657a88e71b6349045174b1996323cfc46c4b1989b236c44818b19117136c66d8867b17152c666dc8ed0839b0a1c0e692531b7a497c7b9920715e22c644718b3d01b62fec08d8860a40f2c0c6dc92090686051c90388f6a4bf48a492f8db91ee627f47688aa49b7b36f4588526189b6133a8d1c6990d6a49643569061234536ce6dc8db1248623d26d8c0db03aa36cc1658db0a413482447b525785d6495a92fca8b1ee62a1a92ec6af0c6d496e21b83ad24b540ae333902aa4b7117c3528636a4af0d4421b8359076e0ed434c9256a4b31ad42bf52578c6e1a8433286310cf6185292ac28724a749244f152518d6e493e1768636a347193c1ae4f8d88ca468a1a8cf8d06a13e3e26e84a09f1b10a429b80871f763e340da81b30a5a12447c7924f01560a6404f801103c204227c6cfbb085205d40438f8d058e493c174809ea49f005c14c503b8cce40ea1a8c53706a23ee2926c5ef2497180c58552499ee6275a923c2e7058d49167b98b66a4873b4445a524181b6432291fc0db093948de5b39233967e48068598a3e9b7b2ddc68acb4d0f1342cc5254351850e106c0b4878906a2480468a923b1b794806143923286a3106c143835113c51e2691b828f030610a429b842b083648041438788a47b0f5c20947d789ee10423c4c7d70f121efc91dc0db247317c43208314a46f0a3c0c18537085210ac3d09201a402008403f923587b2117a919cc3714f10d462f8864106a2263a918c1b9013d48be17691a2a45b0f9422f522b9ee62cfa914cf730be22bc4471864121a9489e06d8318a44b43ec4ef522389ba488690b849ca43f19c4342521d849616da90dcf731605486612585b0a42f18fc2f8521584960b1a909c1d3106948461ff85d2a41f036c250520d83aa0662905c06702bd482606d81d51b69481e06d81d51b75481605d810aa4070bac31b52018302027a68acc3714c1313e68a85610ace313a758c9ad1ee626c2716c49d1c57190c18a4dbd986e230a6dcc4db1b7215842b38e2d093236f26dccdb91d62158c71551ff8be219042c48351131147f633989849bbb3b444c24d15989a159468a4db9893237742b18db8a3f7137426f8814a3f307542b74eed83923bb261ac24d1869302e05c8c0a81c300d407050a788ca429a8fbc5dd2129470e05591c2a2df00bc8b750a38052428a8fac6b50c6d47ce2fa8636a3e314ec86851dd8a7247728e5c535239546660e29198a3df07148c1517fa18645fa8bbc02d22ed454e2a29152a3db071c1bb51eb8bb641227ddc5391f7538162808e04a02b0cc480a51e98d32026400c8697013610dc1bb81168eb70c141ad4525838a1492348c6b10eb50cfe19f86909e1f071478751db8bee17d48f391e9012e023c04691db002610d28f4c5f70bea479c219843123b6004c04851e7a3a6478404651e5875a12c27fdc4330862007c1da8ffb052d478e13c8630a3c3004414951df8c7e14728eec17b0a5d476e35591d982f6475e29691d58cc60d82677c4f119dd474e04b91d18526007c21851cf8b1a17c28e6c0cb0631472e0bd91aca393178434351c789e212aa8e2c4ff09a1038624c80e0a3870e4410351c18cc217528dfc30506b946f6232860ea37711ac0e5855ca37317842ef8b54a36f0ef484451b58a7612b2424c86f10920ef442b51b3815615ea7f2c0251fc914960638524a36301340508f009e43028479051af807602e409d8104a35b120c29651ab838a04328d4c6651762469e2cc8020a34b137434051a38d6e18ca8d0c3a50876108a8cfc36106ed46761108292999706ec0518ccaa33700dc2d083c2a333118c293855ca32f03045e0515f8a7e1ad48af51958cf6173a8c9c21904c937166e28d2504ea37028c8c44100620e8c64e87231f4e1c2c39b83c109be11ba8c7c203222a08028c6c2fd0c891dce3b984dd20fe1df28c5c545036d46262a084b0a30f068c04551858196430a8c1c527030d4606326864709b145fe027805309a2026c04c90230ab9421e84384d4a2fb02c4089517b85c60e0a8bcc53708b545de0cb806ea2eb150c803517380a6014433d85d4a2e319ec26c516f854601c2847c387211d45b62f99100a2d70e4c3565169851a3b1a8b3c053009e197c32984d8a2cb) (q (ReplayFast.packedGroup 6 0x326c1ae852322321ad49608b5f09ba2ce2960d2af239e036c5ac90bf166d4afe93192bda57a2d7c95d88f0a57b17c431f849b093a0eec06d911f255e13ec20752bb81b63f62957d27d11c54ab691592a90d324ab4815852124c54ab695686b50a66346a956c41b24560a1c9528eb125524aac929d253138d4aae2f785f11ee618042c2858d232a273a954c3b308c210c2952c9d51ee6278294dc40f007e105a077c6990a7205ec29691d70c9a12441da828f1fbe446421886b5012e02747858081036a06cc0778208a507119430a516384960b027c6d22b1f1a027421b83b5039a3c7494181c3038e458c1b05283813a10dc1da8f1d06b60d7c32b81c109b13e360e6922b1f1a4a0c94cc37506bd4a0e0e6922b1f1a061c186927a9f1b1a6435b82ed05820b0c7c6844d057a10dc327801d06c248e61ad81c3030d48ae0e6853723ae0604928922b247249ee1ba835aa49b0bac16152398a6e475c029804f0a52458a915c1cd085214dc8eb8181030610ac5de82c10586021411d8020a4471194903521b955e13424f8ca53062a0bf44f8521383aa074443052019d9e12ac25683ad01d600828f2c8171dc62612848c021020647927e5d2131189345604e837497f73b445154b218a820f8c7e54b1b895612c42858aed8176040a24bc54107aa125c05d84b0892f15041ea8f57096214240814351813a047a0e6c3511e3a07342a28087092e2bb47cd818d036a06cc58d8139029a134258dc10900220a62576c09d2121298e0e183729313032c52948e1803a004c0844497839a0d44143841b1a2a125c470921b249a2c52470cb2114c6125c470828f13760a1c20d898915da2c6c900922321f62fec9498878a4472fec44152018be2217c31c90129313106c4c48f730be218e45fd92010d0a21cc91584db242b07c42bd4b2194c6125c4708087050e106c5909215050e486a590d2a11642106c4c48f73167e13745fd927b03de21ca531c497050e106c91192392436298c58b52398d32151481d8b16a447125c470828f13760a1c20d922325062bb45318b1b110a035c91c5283892e23840438545050e106c4c485f10c82477c0b492a4a447125c0438287242a488a93dc47721d64132911c6990a8a40ec9554a9385fa0c5a24bc4971526488c94c8afca44749ec5864a93a5322a4a810cbfb10fd2a4e4708497051e021c4dd8f1d08362cbc5498b4d20422d842f0868709b613842bd81f110fd40865fd8b1b10f52c860439214892f4a6424b4b1b83e2413407780e325360082576c28f010e4a0a531c5450d320a3c04389bb15da298a4ddc0192445125e1478699092e26ec5884aed8cce1ac435649bb88ee021c2a2841b13752a4e2a284771eda05a40da81b3019642f424e887f09b604e426847c18916008224bc54515da2c84596866720761ab454986b116361f042a284970776408224bc0870942126c0658497209a08b40e782c705ba0e0a3e0c7c11e3a137c42e91c524c60464245802107b2454a68ac351039a23841478287252e345495492af25594ae60b481cf03654ade1438f72a56b1ad42bc52b3966e136c33d92b1899e197c8ca52af8836486c20d85451ee6480459f925903e221cc5fdc0d717f54ab62a2869920564aae20d9244a5530a3c94b82870836262268ac351039a345458852a5836a4a7606583149a2b4a744de8d1525494a9e7688a4aa54b151434c902b16ed4a8e17582c694c7298c8a952a183ee1ae4885529f8bc2433a0f0c1e1013d4a76232843725370eb48a948e191c24a661eb9152a52f151434c86690d5a021c7ef86b52507454c1e88a632447026c21b4a638a8a0f441f284370042025c04e8177036a06cc071820891c30a1c20d88e11d6126f635a862c91c3106c14388e108ee021c2a289bb9eda05a40da80cb093e0eec8a948e1937a3dcc4dd41cd86a20734143841b11c2298c9119282a52b19ec26752878cf61762941cf732502477c0b58a7094c70a1c20d922313133dcc59248e1839a26244708905050e298a27cc4f914f319e42674a6394c629e2470c351039a23844c44a6382d630da470ca6311c22bb493bc0db14a5477e8ef85f093130d440e689892447262c14c51ff876e4a0a4c5c229043616c24c4c28708363ac44c58f7323fe26244dd816b1141262e4c589bd114605ac7b650918532007c21b41cd839a488c143841b21222c54588924da5264932932c48d0041489627d84cea12348940e6835124ca488c9428287083649dc94390910bde17c430186412526435447f50919e3a424494a8b6ca12319c484852879212036c8648a4ea4ef0a1c20d92770be2242c2c2863f0c82036c9435277a4ee240a94ac5912329489620d81cd2446278c4f3922525270f5c880529183824a3e0608186a51b23a426e928b9da222ea944c0db0be2161431f8641250f0c5c24f822d077616d293bc0db24ed4a0e1d685aea4d726c4929c4dd24933b444bf5223a4ca0d4478e82870836488c92986b924d6492490d923b250149ae91189e3162249ac1dd84f70af6104478284d0a4a70a1c911853d0d323b6c356864724a64a0c90d86472502036c9309220a50b119430852839622241476d80db165e11dc93fd2610939488e929927f243648ac91192819ee623da911c0db2446491293fcb11169a241406d8b7709ba4214597527d9ee6) (ReplayFast.packedGroup 6 0x2a964ce84dd15273b444b94a878cd21a6435686b512261374768890c8bb3106c2ec86a513ae267e7b886010c5917662ec80ef0d32106c4cf8f710c02269c1de844700d62464505c6af0c59267e81589d48c5f18bc7b945d9a55203bc20d85d913ae18be16a8f708bdf05a47ba45d9a4563dcc2f7899f122a270c300806b0d6a18bc15345298a5a1934356452181de4aac92685210a5217647dd88d88bb30a1c20d85d90d6e282c7b988d48bb30a1c20d8f7323ce2354543853902f606cc0e7837f06c63cda294c52101de4aac9268287152617648ce82872552106c2944a93883603bc14392ab249a148475845d9928e2aec9758afc8a533dcc8e785ef15f618042e945218a521adc505852101de4aac926919d050e4aa42ec88a3112623c411982a505ba18da505c53912b305ec88c864d0a591766143841b0bb214e494045d9a2321934323864b0a5a05ec7b991cf0bde3f6c47745218a5203bc955924d23c2479c143818f021617644ac8b3901b61adc954869908363eb4552903b0a42282c1de92cf0941282e49e8a0b04662a4a59cc287083648ea4acc41b13464aa420d85ef0be23dcc3008585257e49744ea45d98d6e467414392a9083617644ac80db23ce467420d8aa5167214cc5f483bd21923e3c5174be98cfa4b1c7ec4b39a23219345ee852d06ae0b5c5f44aa592b62b440358d7b175a44640cf84450a66159459c495981b60a1c35b8f730be217bc31f858d0c02127426d84dd256614cc2bc45d9934617bc2f88f730c02161494392be8a5303bc955924d23ce467414392a9083647444ac85290bb2240c5708b5f0a7205ec0da83bd0a5a032c23a849e8bb33dcc2f885ef11ea16142c686010a7205ec2ec8b588a53256407791d1255649348ce82872552106c5528fbb0a5223c496091f7259a23e2294c41b050e3dcc8e892af24fa4b642998528954b4aa420d8aa51f673eec4514aa58bde17c47b986010b0a228495f853902f617662ec86550a59256607791d125564934143841b1f6625645588f73154925660778fb323a24aac92682872552106c95289591f59474656a91d09f5b259c57092eb16bd2b5635787ba92b3063c143841b12b22b54299922895ab036c1438699083640ac7b98b3d15aa1ad47d6922092b3106c1438f7301b6075456a92f5239e488426d8b93033e01ac4ac52f59ee643245034ad592ba446c56a52a5a54a268c7b985ef0be24afc300858524b94bae11992ad80d60aa27d9c41b01de4aa414392ab249a48ac33e91e1031e042c8f38fb301b63f6426d85290a661484291922912a64b1c2678b39046601ac32b8f271ac914a626d828725521a6420d8fb90a524ab426786470cf61ab435a8b3923ee2d02956d2290d6a1ab432384ce9f67106c95482872456467434c89a31ee6270c2998f730bde17c44e192bf0c02161435a8fb30bb14aae00d8292a4574b8c91589a3922e27444d183bd24a301ac223524da3c247fc218898b1e1548ae97192aa8f73010c04540ef8d3248ac07787b9255a40ac291835f249a49441ba524d812a027421880130116493296bc2fd25c94ab691580ef255a237c95687b924a226dc54892eb0d6a14cc96b864f06b60d8c1bf81cf0afd18be16e862ea5d74bac17d8313045a0b0416e838303aa2be2975d2eb15f14bce17582c0a5e3494c4f052ef89ba487a519d0c91465445e2ee9116a55b1ee492892ad0a664b5c8eb864f030249ea956c7b924a2458c95652ed845a16da8b1c2eb22c54bae0ea836106b605a41b18f75070201a416e82c2a55b1ee491592a901de106c97592ad1672239c56489c7258b0ef496452ada58a2cf49568acaa58b4bb4471889f25b2136c8fb92c511c94bb697680db06320c5411682fb058a0d8403481691f0d4bb64e192ad13394bae91580ef25d62ddc26e92ed25b2228a976c4dd25c64922975c7b9245603bc20d92eb25da23d495688cea5db4bb455292ad15054bb60ea92ef01b648340cf816900d20d7c161836325d94bbe4ea89a5255b0ef422392ad21114bb616e8380a5d7137491580ef24324b8c96cc6850c761a1c766849b0b4223da956c22d00d20b1290cc4dd1bb9480e00e92e68f731ee490147bb88ca18b23dcd22b051e4ab490c82870d4a4b4c96c87b90f764b9a3dcc41b239e1ee49735219a432480a974c36306f94b8e06d90bea43348ac956921913c603bc9718904a5cf43dc2d785b7076e095c01052e5845a0c4a971c6a50d6e19a496b8fb902d22acc06d920d16992a0606d8a8115924b8696d920ca5bf0a1496ecf21058d4b6e0b48fb8a5b316442d885af04ae0eb47858430a5af1ad42999118a433486495652d588ca18ca90cc287083617c42c29218a5a712440c1852ca5a3106c7b952ada4a24ab2967c67924c14b3626d92c589124a524ecd1f713b14afe4e891cf139d4ab6143922b2552106c24492ad257e3dcc58852bf95fa473c57d85f10bde19ec2c286390c02133c92e84db0d0a2c02956c489255a0a1c91592a901de106c95f8f73258a136c26784d10cae191c33c8c9b06ba148c88c86b5258e0ef496489032597137447352c981b638ae715849ea58f2b8426e8ac8a58b498c96052c3877a1282960cf7325820ef425080db12094b0657092bb11994afe24492ad050e48ac95480ef08364afc26d84cf09a2195c32386790cf6))) (q (ReplayFast.packedGroup 6 0x2aec46c894700d62bf411982a905560a1c16e91d702d2066c0ce81cf0fd2496457a8f751efa2a2a0cfc5d901de3eec290888b0be623542fb888d0466067a449c6010c61222e2ec852101de17d42f9841b1606222c1198abf00d64762445c5f7129917664db852181de17d495485f30bee106c7dd85210bb223c44518893150223322ecc5f50be617dc355888b1346036c8b085d891172b444e8922112b5148620d85211116245c07785f31f7623dc44589150a4203bc2fb8fbb23b61aac03580db25a63e1c0b491d7050e46748f082a7021622461658d66911703bc7dd888b0bea2342445c9150a4203bc2fa85f31115190e32183169117036c7ed452181de17dc7dd88990a42222c9628914911703bc2fb85f51f76245444580db21922472290c0ef0bee3eec48a85f31122036c290491581de106c4918914a00b0bcc3184923a00a245c49150058bea269a491c5f313ad245607785f7083617cc31789148ecb0bd431b452989ba2712077c52901de3eec46f419fa04a22c2077c19f0a6e248c07787649fdf3b4450d4fb38b6e16c41f28fee924714a449186b508362c444cf8b029247106c29489229d6308cc8128a1a9b630bcc1cc497f8d6e25fa5c9c3bb1fd1248e5888b0315f23dc4300901f0c622a4416e88bd83aa0e0a294c52901de067c29b8765a5a614dc34c83d70eca16bc2db817b1167198479348a189b61d8244fc49d0942190c1dd92ed062d1d961eb845f0b5e2ff4330923d00a61d92447c3d708be2ff420c47658cd20f5c22f85af0b6e197c32980430ec914a62948923033e14dc077888f1b623eec4518893120608cc3578b93077647cc22f82dd112f01a4155488f8a52248c077841b113e228420d88a9112e08cc4cf86af204a22f2294c923033e14dc294888f11661ad42bc895909b64b624bfc2f323e522ce7dd88e709ba4b62447c5291246067c29b80ef0836223c35a857909b625644cf9242911f106c44f888f11434adc291488fa5b21374447922b1165227e7dd88f68a53248c7d98923033e14dc34c841b1142227c35a857909b624e40bd852892733b4444d489f8b1217c4143852324d2227a450cfbb1141248e0cf80ef12fe248c49c80db0a6e36c48b086992056259a6d8c69920562d7a49cc53701b63f6426d92b525c636c2491c0ef033e25fc20d8923200a3dcc7b882870c0218b406d85371d6224e40b482331f0e422403492a58776117a802c0db219228fa491c0ef033e25fc20d8923133e14dc06d900521cd49f618c83150c8618f424f85a10d0540168028fd89247036c35a90e7219245849718922a4a74324515497f8a6e49f44bf89e10cce1abc88c497f8a6e19f4952897f1da2401492952a58d6a4bc2943c1cf070549f693e89d72503106c4cf527d8d6a1abc92e527585ea027a92ec9e9249b48644e64a1f8cf60ffc2674675943e48ac4a5434f8cea0d3a2f7c495062914868648924833f1484291819f11be067c588819f0a4203bc92691ff08622afc4a6806b08ca407c3dd8a910d6a3ac42f78af8a49b067c077841b136e2afc4a68b03247701ac11991d99ee20aac30082dd0c61232e1378412833f148429192a901de067c45488cb119a224c54088f123fe10c42328be9141623e4481867108ca282c48187bb0d6a4b2c3424a8184660ef454089031727169c31f8587093623e426d8b92950316a42ee85a711f218fc966849a91971484291819f2552232c8ff843108ca2fa4505890b0f761ad447f92ef11d9232e07785210a46067c454841b11962a0420d91d911a12a0620d8891112f225c357899e9197148c4658a80a45708cc81248cb9196476648b88f69197232c119916125b23fde24c90889503148c44892d909ba267c35a888e922f0ef47b98447054246da291c53923b1067e29080ef033e148c48b91ff086211945058a8115c2259c0358f8702d23ac43164a8188ca407c7fb87bb0d4a1ad47588a8102d201ac7c351d18f764b8c35a8b4c9fef1eec97186b512a5245e077819f0a46106c48b4fad8d5e1bd248bc0db0bb2245c03590c9088e0ef451c4aa581b645845b04917a2c22b422ecc0db219224a2291c41b122e268c8ff843108ca282c55289e0833f148407785d9033e47fc21884651416148c5748fad12dd2a1e17992d48a47148c5438fad80d63e1c0b487bb1d631a948eb4be9a2ba174c1338630950f1eec35a8eb08a471eec35a92e312ad067e2ec852101de036c543819f0a463fdc1b0419f97d2036c20d8fad1fb601ac4cf8f87088a067c0b481cf0a5a15fc23a83b5093a10c42b38ad516793eb606d86b50d6e1abc8eb81691f0e01ac541920d15952fa606d8be90d4a24e25f4c41b133e257a49cc6b50d6e1abc8eb895524ea24e2543c0db0836432454386a517d2458451f4a8788362a1c20d8fad23a1488603592db1f0d474606d8fdb00d6111c0cf83bd039e15fc873d2e3167d3f6e8b08ad69f5b1ad48eb81691f0e01ac06d92e3063208cc5634eb1a5c62b32543c0db150d2fa64cf8924950f257c4a083bd133e1ad47c789568bb3148407785d923fe10c45438465167219a42eb87bb15aa1ad44d289191332475c4e5806b0bdd2a1e8ff843108ca2a1c552cb3915492a1e8ff843108ca2a1c59cc6a50c592a96334869908361ab435a8aa500d6111c1dd85af0b6e448c11690e70c61) (q (ReplayFast.packedGroup 6 0x3e342a184b1244218cc14391951ee617c42c68b588c6717dc175809d06ea0b0c0d2835e8a43125c7a8843308ca48ec7c68435003a0274900841b0a420a1c92284971ea210cc232923b1f1a027421a801d0a4217dc1d683b7076a03bc20d85b5045a0ab431986a50962032c888922ea477125c7a8920101de48ec21a83b50a86067c92e8b66a4d309bc2e9525d8b1249544b790058466401291dc4971ea2480421a819f08362d9c574896f2476242a92ac2fd14a1289e513922b129d49360eb856aa44317dc2d75201950e125c7a884351e3a106c0cf920113ad3f862a08fe0a4032614339834f1ee2277c3008a0a9fc3020c1f1845e964315045908021075a117c0d284b096730a4c1b04a87892e03bc59c923d086a007c1d683b5002626ec543854324424802543d23d086610d400f83ad076a004c00e89bb0d6e3f843558a869fc31adc84884b10956054c0a68fe0a47b19ac2fa85410bad2ce624b8f5101de2ce491bc435075a0ed42a19222967310d41d683b50866119407789a30bee2ce49115229a4520d7a919c5410902488a917c52124530a1c2f852238956488625884db240f032c10a5005862e40142d35203819643228ffc59523c308fc2d84215842a1a12542ca8500d624ea8edc6711f4547663388adca3af165412185b0a05312c41dd90889eeb01ac7ba501f8cf6199224bd01f01de120c29a91cb092e14b280fc0ef090614d48e592d3255213c480f50218cde1a1280fc4ab2046012479e8102892f17d41ea84970962010422f419d80d6111c0ce90058776032c2584f51994203ba758c4650c612aee8648ed10196136c25649d98a6a120c0258947808e12c20e6ceb1128d067e2f991fe81df067c58880ef1ea207342fa8abb13b10736077900501de10cc7a8809d086a0dd478e801f039a0a4c1ad865711e1073635781cca00b10cc23290049f1b17dc9174f5181de067c4ec8f51162e17cc0cf80ef1e3a47fc21b846517d22c2c33890289ea317cc8ff843493b3276420d862e954b18c42e9826f082d282e33d868509b64ac24ecc19f1605274616e9286933f27444ec89e091e30ed480f45118a8a3d4227cd0b312f507362fb9222833f03bc78e819f0bea10d41da851109f2067c35180ef0a2217dc2f981cd13c625a45528f8c839b03bc0cf86a30d5617dc8ed85f30bea14442bc84db083623c42bc84db133e073423b902104663b345055021a1c225024cfcb2508ee12747b680cb01b605a40da88f691e3269c4eb89c10f770ef48a7451181de067c2fa84350866119478e87bb0bee007c1498013075a007404e809723b61aac8028521081e14441048109036d1eee077819f0bea17cc4cf819f0be6106c3179236839b254448b8ac4833f03bc0e688f1033e1abc33389051b661eea80fd2550a02133a478c0ef033e073447886b51f1b2cbc4f18b77120a442c0f8902091e3073407788f11e3a3e348ff843708ca2fa480f5029a3ae1a1280fcb77169a4bbc5b64f8d99ce2d8276fd0290625339e4f1896916ee339c5a6499f96c22cbc5bb8b4d15c611dc26e90e0839b07340cf80ef133e2aee8ff8ad5086d267e357866708362aec6d9899f11ed36ce34c8ede95771abc3dd41cd9576073435a80ef1b6614f492c8f8d08ca26f27c6c9bb086e3da400980a3224202226d9c1cd0d6a03bc3dd4abb839a1ad40778abb240e11947b480871f192aee35a9223086507360778db3039a47fc21b8465203e47fc21b8f1d08ca10d45f4809d0836476455d8b34a3b33c748e891d789b60f5c20751d18d0a3f6e3388673148907366d980ef1376073421a801f240507367c680ef252e0734043824305891eee3dd84329b6723c46d94f87846640945134db3883649746d98b6712de3df6119902514a136ce317923299cf137457ec2331d992aee7b68a8b82d22a061ba8f3694172d9c4b7891715d123c607788f119ce10ca478cf8d039a23c24adc0d71fb123c617590f8833f03bc0cf88f123fe10dc2328a0b13c647445bb48f1833e23c44f180db12b5268e2198435013a007c00e82930a41256e5b0916112d123c60c780ef13763e3421a801f003a4b9c077818f1f1a067c4784923832a111a478cb2f16c2278c571847701b60ef424f48d189ba28aa447c29306b5067e0cf80ef111e23448ff843715aa228e06d88a291a3223c0cf80db01de234494088f0922b08cc86048f19e3a2d9c5928ad508ee10dc1da867924fd234606d86af11474324528488f831e228c7c6819f01b603bc93e888f08ca10dc00991ff21ce14f47b49259113f028c044488f81de067c06d88a3031e3e3493e88d123fe10dc3dd86a5113e136c44748d989b6105a468c62d0d6a439a451c0ef086610d4232801f003a228c149901f013a063c29048a381de10d41d683b7003a10cc232809d033e063c78e841b245e148414388a311a24b5415685b51b664912468c41b0d5e4a2492248a3831e10cc232922f086a007404e85211e3a26f4143841b251219f41438f73031e4af426e92289117035440b419f81de067c20d888b13ae3dc4300862d0d5e27a2445d1ff086e2b544f447e98a7a15e2154c2fb06c1067e20d82a91ee218040cf45d98cae19842e7419f833e18b2290c18725310aa607789d723fe10dc3dd819f8d6a4932077c52101de17d42f985f70d561a8c7dd85d9033e) (ReplayFast.packedGroup 6 0x2b8c27086f1146a0bf4339832f06260c54109803302d94b062f9915ca57b2ce4008831501964af49554b938be616da31fc591200108c631f823124422c444a68a2105fa3b4426d84e310b60c4c5c98442a42f0cec0b3463fa4422afa23ec2632351111e0eb8382846348840c7859d068a250c57a8ab7083e285417e8673062a0c4c118822f02da18fc23d847d0be21af41508717078a111a0b6c6451dae163c059816c8887107c22184470ac20a8490b851882db05b4363c6fb0d8d4afe93f8f27167216d400892bd8d564ad295bcf6d134e107c4f152b5836206d4051808ca5673db4574841f16ed4ac623b8ed6a3bf107c8ef52af8d0a18ec24d52aba4fe3c9c2d8529984a216da94bc5950b2646a291dd23b24fd44ee1e8913aa3c349fc2fc85af0b620f4479491a8a27744ec8f091a8a52711dc87652878ce619c450c50358bf24a1c93f9034a5133c7426752878bf248b491d9034a45b15142fc8083245906768cc819ca47705dc0b9817b0b2a164c785923b235149fe3308595167149f602680510505262e4c582929d833aec71985651d8149c68b8835aa4df005c04f4fb3847e3eca077c0ef08a91e663cc91a8a4c33b444bb525d8b1a180c2f6525b8ce61a02922c6110b9d48ee2ae9166a46f01340298412a4670e6c139839ca45f26e44ce8ed7138d488e0de81b0a4430f6c6dc51c7a2e20d728d4d17100423aa60bb8b389c4f46a475485671c4d46a62b185611c453aae7128ea70aca3aaa8b8c30b061a00821a8cf1d08660d4426c5113836206d4051820896e72dcc1718966a2230d6c7988664a0770eb42184ffd8cd21a6418585950cc936e62408543238d326e2a180f30a1212ca58dc4db09652b8e7688a3495a34b942d948b38b5e22cc2db4a0b8a86120491046218bbe1882319c1cb1e6d06767dd819d0c66067c20d8f1d14162c5487d8ad11615282e0cf819d0c663c7420d8b15162e43ec5858a210ce64a145054ad58bf24a4a543c6690bf236ca319d1cb1e3a18cc0ce8ad523963c742a1819f08362b8c87d8a87086610d404e801d076a0eb425880cb01e6047c864917114892b8e5278b791dc63d044414ad5a3963c74319854316a628d433982fd0d0a0c5426d80cb202d2b46942927095930d8c0e7838093b30bf418a83830196073c0d8495396c20ef4571419d833a25a48168b6091cf326c1ae48379ffa254a0cecad1106e0eec0ce819f08362b54473923313b1239e4a988e724a22b2256ac3d7106d2b4641b83ad07ae3eec21a493780d649ba423c22d0b6520de41b819d033e106c49b884713b225a4482893d15c5276692d90c9148d24f6236806b0889211e42385370bf224dc41b819d0d3224f45888b772076241406d853725c22aca4b2c2e30c4924f658884dd2576241249bc837033a36e2423c837033a36e478e8789108d240e3388673148123c611688cd8b2216ca41bcfbb033e20dc4668433086a027478e8b770cf223c2423c84716ed233633486990bf2151435688cd0d662dda466cf1d0d76211e27e840e906f06745a687898f122c42285d20303610f8634c8021061646a20cecad5239614d4241852d02d219ac0cf841b127a06741f0850b07760f542ff884712ca1d6441b8ae0908f23343ac8900906f20dc35991188a172b5429a8483095612c4065819d127a13cc4b3916116bd0f8649e8ad5239614d4241852d02d2106c5a59113222106761ed8ad5239614d4241852d127a0f840b4841b096212ac0658ca1120606640e9850b033a24dc4b3450b95c2142c423490389e6240a1f0c1690a6a120c20d8b4b222217e41f089d9163524f60cf8ad5239614d4241852d02d2106c9178b4d24460eec1ea89650eb22b444d1893c92cb2b7c4b2819d120148be1ed922ea4671d64571522f95aa14d4241922295ab2b5478e8481245d3d461d684348c6712043194ad595aa3c749198433086a027400f801d076a0a4c9118543030e0d8432b8b2124c21a12590c67314952b561d683d508692a1e2fc83e1090216bc2a083e1096217e44dd86610b2a0edc59c84370176027459081869493136c10a49a38466424a4cfc5f90b5d125e11682aa833f14844d184971ea210d41d68f1d01de067c4f08507081d067e4d18521092e3d4421a819f08660edc2328f1d0cfa46544cf49a3892e3d4421a83b51e3a148407789a3150e18cc21985f7086a0eb41da8a4905fa0c5406584b105d61a9496a49a3892e3d4429080ef13462b52917c63316ed2b562198435076a0eb45bb8ad50d56488628384aa93473d4424b8435003e10cc1d683b5003a119404e8f1d01de268c35b9237030e2ce432b9261042a032c25886ab0c59268e7a8849701de48dc4d1520d92d240b6119902514953ff61199025145d2a862fa902a926f142c3fe4837a05a14d42418aa1106e24dc1198ffc906f032c06990230a1620da7fec199062e074c32088370b4e142c7fe502da41a032c81652018bee4462888cac911ce06744a949d993b216da848c67b23513e369158a488a433e340778521212210d41da8f1d0c6542464dd86af0cd617d42a08db315aa10dc00f801d00260ed41d690910a1612aa7c6c0ef090614847c692a90c653e3607785210906444a53cc233211118ce2798a788a4348044f4849724023d4421a83ad076e0ed421984651e3a03bc20d923b0a42))))) (q (q (q (ReplayFast.packedGroup 6 0x3fae2ad8a809eb71a648558b3897d716242f64b1d8022006c0844a8780a62faa4ddc49d1353032c822486587f6183a408c23306251f0e7a088108f6b035c8644789846646da362c3bd221d142e1828f27066e2e3a23ec4d309aa119c2ae43d183620e1e0d9833f808204220b6c699222104f60b6817b070e26a4432838702da26a40bd853924423eec319833f1632198c32b830d0a624aa4231843100264ad4084850109aa04f4349433fa4423eec4d4817b24fe14e433486990cf20cfc24485590cca14c4186850a870f0f440b6830502f63c9c8df8361171e19a41c38fbb0c660dd21e8c16d02f60c1459c801707a10e26793847c870f14e40bd869906da0e241c39119220a025c8e986c523b9125e771885688fb434c193419d85c6111a0b6c19d0cfa05b423e854507ae17e44dd878908fb11f40ce867d02da125c3e28fea892f488423e819d0cfa05b41828af916a2125c7ad8a9e892f255c5a682e3092e05a497491be88fb067433e816d08fa15141eb85f9137611f43c4ca87033a19f40b683051eb61aea23ec19d24421e24910819d0cfa05b4182847d0be63fac95581690f861ed495887be88fb48840ce847d15de1374481447da442067433e816d060a22cc23e8abf0f7e2c5420f929723521d6223ec3051eb613741828b1d08fa40067688a1088fb107c236921908fa0c147c2c335208111f626e90fb08fa3e147ea88029f0b25947ea86010de221e223ec305116619a434c87b1155a19ec1ff86650baa122c23e4b1d88ee2b9c8a783bb25622c7424e419da0022cd40ce8f8513814006800903502da0c147ad522f8666410281ad107200340d480049bb88aa26ec7f55001a44240040b68ab50fb625bc58b92b302d246fc92a836321062de2800c19d244240047c289b6a00306747c287a1256e1bd40b486a32001486618288b324753e161828f849fd70c1445992970be649548a68feb0b61475623184329f0b0cdc7c24feb82ee3faa8d4c3bb2057093c2d943d1860a17e4955817711664a5c2d785b107a20912702c41b07761152594cf770e452c760658169257d2b160b48f4693170a4c1ba875a916703ec12c83268a1710c4009810925690676187850b220e06723dbd2b50d1f01140da419d833a0f960bd91d51f7506760ce89a924424b1c45983e50b2219dc3db898b14522bbc17e9025062a08b406b85b110be1a8c1a0868e931716444c58ac5083e1d641dd8b1d22012b165089025045a2c742d8498b962a46a40b48b1d1c090f9645992c7033a48841f2922f131611dc5628b6f15ba258c5568a4525620b8c0b4927f20552b1659482fd15892ca68768ac5949e4864508498b958a2ccc5948951152e11b4301896487cb17e41f2817307ae16bc4c5866124f54b1e4d48fad156625a45ba8a4b05c64b161b4837c8f6f26a433b85910bf248b43db522f957e2bbc5858b152433107c87d51e1963202540de9104a3532b9c9588b32a2770b8c3114fb387be16ca0cec9a9220e067493f8a9f12ae3ecc5a882e3146a40ae17e902507060c5411681cf019616c435581b09f6749fc2f98e05a55616c417d92e491673eb44d443e587ca02645404865a0fe0f962fc88b307ca47820cec9a9244205ec0ce86b3150e219457c8169092d21963598af5145e0bf470290d710c906760bd8169244206745a6849715f12c7635186f4892f2b349588b1c833b26a434c85f90a8a40ac0ce8b5102f648b42a28169153e1f144ab849716391ede89d9100892f11dc94b82e30a3a106c2fc845b0b6201a424b419d833a48843db922d0a8a17e40bb845507a23ecc8d449a98a1627a44d4922102da05ec28585391f76151c4db9219245d4af6351839ea45f26dc26e856aa3ab18cc54049a9939a142e81a816d13523eec2a3850b16a605ec29c8b7915d211b42b681cf03661224034853108361112285c16d1f76151c81a89a923aa05ec29c92210a1613742b59219839e434c0d8450b957e2c54236856d1442073c28551d582da05ec81a927f146a1f1417e92bd06260c2c186822d21ee16ca4d4c17b0a7226a24dcc463086126a693f85f3229a4aac1ef83cd0cc60c2c1868f0b086214c2109c2870bd905b60b68213137e26e491089a909ba4982109c16d042627a24ceced113010aa62c886f0842740d40b69221042648644db4213a44226ac23b89c7133a107c76e8547245e05a493f91d512f20aa476889c509b6084a92ac5f320034aac459830b061a43da40fc67b200105b681a816d103e2cd22f7c5ef21d92b461ff841691e3098c2ea481f903e2b445bb84db08ee4acc0b48ae91dba49542a388f114a12b4640f8477093a035c065914f07762ddc9598169257e0bec5748edd0a8e294444284ff11e343b41098b70903f488458b416d82da2c7447884dd1fae3b4424d849d0776035c40f86850cde19c4511859109fe0ffc2d985d504d61052481ced1145123c69108aee846313844ad416da06a08c40b684dd08ee3b448a783bb093a032c06880dd258a23c40b4927f257e0bec56848f189ba11dc76b86851d9a23c448152c5877613742ce891d258a05a493f88471d994b1626e8f6d074a0f0c38b86bd045e3b328eac6390ce619c42f58a2d0c021bc61ff9194855316348e78645050e0aa2109d27f07fe19ec2ea84cf233a47520b6cb4d159a11dc76b818f068a) (ReplayFast.packedGroup 6 0x40160f792d49e5f3b443ca492192420e041c482fb0cc606744b789298a8624a25a5c4030b9d24a62c4900492430e24182819d13d1240e278929d200d23c633d86651013165c8d344438bea0f5422a438988860e24404485d84664952404c957245628d2403c59911e11ff60bd835c88871ff41c48443139a150c26d8f6e88871ff4221838915f227342708f8510d51ff6221838915c51f0e07f92ca88870e240ce89cb071206741c08b4b01fe0c9c116854320510e2640392eb0f86138c22183890ffa48ac7a08826900f4bac3e184e308860e242a188071e82200a403c4db04660c6484480cb25cd1ff67a087fc8ff33b4449447c38712150c22192eb240e48ba221d2eb25b6202427184dd0ff2110c3e1926a8ff3243c7a087f088871624975880909c6136c3fc92db0712150c7a08481095632841dd88070886169a404d2eb25b637723fcd2eb12423cbc1c485431e821204404890309b6138c25587f910ba0eec53c490392423cbc48192ea90134b6c4908f2f07123d0440492eb1dc625da6d8c6b71b61472e0bd92e51f752486975838925da3d048e592ef12423b8c3fc52ef8902150c82252ed87124bac96d8f4125da472e8e5817b25c94bb6488880909c63e32822c23320894bae1c08543033a4b6c4f48481208a4ba6119896ea08b0c6418980cb0c82411425852e7877612ca972c55b16314b6e96d8388931708f44c552db81fe496e2a1922ea0531204814522f89e2401a869c23d049a0082673c59707f217524eccf2703420c8a1c4c3810712339c91790d313b2137496c92db122a496c4c252dba5b2178496d8233245646dc5148a11149e11dc8a7854525c30eec07752db9382279c3dd86b705e647cc4d352d99da224ba917cce707120e0486984dd245e11dc19890eb064548be917885f1dc628a2869cf2f0711339e1c48381129a434c917885b1442138c3398ce70d014a5e1168ae499cf178458a8ae506623c9c19181a11fcd0e261c0819d252e4b6426e838919ce4b6c23b8f97229e1eec1dd89a70a8a03bc28cd1c913cd03be2fa80ef08aa151c20d8518a5b7254495c89c09c0b377476892b9125d0e2696c84dd254e13741c481690d0e17845058ed114522844527914f1eda15142fa8e04a5b325348698a211dc63e1442d4381833a04f41c08b669e5f05ec59c817b003e0d741b685391f7612242ac853124de3cbc21852d586763f9a1c0c19d12de06741c08f7d9efa27a2966c3ff081d3fae0bd86631fd63ffa1c0c19d07022d4a963c5f508bd4a5e0bd8b190c663eea1c0d2c707024a5c0ce8b35060a4b34965c33106454a5e18292ca870306744b7819d258e29445bb929725aa1d6c1438ab506d20e02966c0cb01e242f4442438197d61804966822d054a0b741c052d5860a0d8c9668f27259f05cc1ba4381956a2cd448b8ae9070218c45bc52cd860a0c9c07888851e8a2ad294bc30502f614e48df836116320d8c14386330a5e106c7b99296a59705ec7938ae4a58f067458b52bf8cea26d295cc2331fef45847fb8ecca4c33f742374f9789ba3b348a785a10d0d225e768892087030b8c44b83809f1b2bf493048978a8a0b8c23b81cf112d2b16033841492cb3e344f0489792ca127444b80cb0c4e06c42b28ac492cb073c23b85630ace3d1c28c896502d217a47cb81b2912f127424d80cb0b42225c8c552b78d0a18e42d24a0b877a282a959d0c10c460a745f552ab84d2174a94bcab106fe075c7c2887ca5034a0422a527f9da225e292ad08909320c6291dc2f50c61486613b8326a41b2cb48db8ac2a20b17d46d94fd588da3f520ced105033a04f459f5105833a255c882819d241a28d481289cc9d53006c754520d846627325d2d22b14290676883819c954305a40d8450b89e6401a222c30d16710f960238c3a86731514550419d827a0f942858339154e2c9456b8b61033a3eb45b2419d883e257c33c846d033a0b8c22285011e8201a45818f3b07064ac435292b893b348344f1433993b20f947d683388d1b19e43464917883e245a505c4a1236e032c116832693b3142c88289d9174a25044b4841f0eb20eec1de8a0b12992e965d2902da05a278a5d2cba50466409484483bb142246dc50590d2974b269c20f8759122e0eec50589b693b30f94882895113532704119902514511816236856e8a1704f434c85451542142c5b2850b027a15141f2910513522a9c5928f4116c2257c4eb8b0305c618147a3816913b228fa302c60505c625942b283829353142c09e8aa7033b257c0ce88728a171a642a28aa107ca142c19ccb3312da0ce44f38233204a293a19cc30506722e9444189a91629474e26f80d71c5946a627e8692a223035c18c51058cf213f419b86928a1719e4855850a8683140433c8340a1f7106c17182ab00d242241dd8456a1a726dc54bc233204a2882285ca9707ca434c28590fb1006246c65090b1129943ee2858a97033a205c4ddc233204a20b2285c3e50a8a2a5c8698305174a26ec2858803174a253426f81d709fa0cdc19181a11c3d26ee182917b039e075c42d847713763d1c0b4836103660a1c7cbc0691f2d26ee2b189baa1a725440ce885e952f19e454b90ab8a020d061a08692952f0f9454b883d2156266c65090b1152142ae41e8305174a2a444d4c9a9217941161dd85a6a06b06c488981bd1e6d)) (q (ReplayFast.packedGroup 6 0x146409e853f0cc624a425692070f76146407789291222225a4edc4d519aa133a488c13d0a7e198c25584ad01fa0f2c79791708a3324a4077813d0a3214fc48890c28a33225c07789290a3204f429f9207200d26863398a4e92db17742f089da92cb14fc1ea8f57096612144b286a308be11540d4896c8a33225c3dd851892db3c242bd49658a7e160c2bc81a91e12115a4acc17b0a6124464a99008912f1eec44b892901de04f429f848109560eec48889e925d242224a9c1e503422c6244bc929027a1ac444b86571e75225e09e853f0d6224a40778897218606842c1492981de13bc09e491d812a0dd2488c96512cd225e09e8b190c66079488547f983e2160a3ddc0ef0f33422c09e451b83ee0b8a24dcfdb0d010b8e1988fe681df1e6417180ef060a126c17d87f92491126e24d80ef060a193c171813d0a361ad48828feb0f763b341198897229e3b441de891c8f772a4c1de87bb229e24423ddc9171f19146e077830505c6146457e8ed1239224aa24dc0ef060a0b8c56f851a81df126c17180ef1fde256409e86b50a7e1a6433686ad220a25b45978953229d03be24d82e3158224a407788970f76250409e8a0b1252225c29f847725c2453a077c2e309362b04505813d15ce11dc3dd914f07764ae488b80ef15c62682077c13d0a7e03ba573c2e309362b044948f8d141704f435a866d220a282c80047d787fe1f5a560cac105c52b7e57e89b6925305ec28e836112522c62560ced1144125b60bd91e106b9126e171849b158225b457e89e695834724171495993c62bf44b4449b85c6143424d895923922b0456f87bb16552b0656087bb15cd2b065058ac08937126c4ac47d5a1a60c8224dd1c9027a2ccc8a78685077619bc3ea84f70935289e245912b077125668e48b148a373b4448f450d929e04f2171c2e30a1a146c51389589593143c8044a27827a07dc29f89b092b304f432786b5220a0c147f589588a370b8c28683050c9e04f429f86990a3617fc3568ac912b32c5c5968959144d2cb64d289e11232245c4df4ac9827a1ae43318ac88a3704f44a783050a7e4afc5968a2708ee453c1dd849d0196035c5b981b102d2146c7b685470836442c5d2c6a308a92dce0f88884965b3df448c4ac982f63ffc2a98a808a1b04f435886570a1929e648a89b6936313dc80442e385c629e4564813d129e26c2564ca79162d253e2a78fba85c729e43cc82e28f8725ac11989e48f3304f4290c6b903ee14fc0ec42e3827a14fc8e58b1705c62ac45968477229e0eec24e80cb09ee126c7938799064e03bc5b9449b88ee14fc0b4851b1eda151c20d857b0346115a171d1cb162e0b8c09e85f50d6a441434c91590a42126c29f84770f85126e4a789bf046604f429f84f7201231b40d18f2685c725bc8e58b1709362b2423b82e295c713dc9664ac9a3963e1c4df4a9787fe0eec207449b827a14fc59a847709360eec24e80cb064e3c9c0b48f6d0836115422b86a30346076253cd05d0279271e09e83370d2126c659a89598f762ba2494c13d0a7e02742a98ffb23b924860b986329207019c28784188f8717d424d83bb250114762fa813d0d6a05ec28e8017167114862fa8eff0a42118c7b4451d8a7e05ec4ac8f330aa2154c04f42e392de2ad409e853f16f20b8c3e18b35093a032c3cc81690a3a43ec1168233064e27a23e1c13d02f60d8414387c30aa64b448ee48378e5e1cd2286c50d1e751f0e09e817b16723ccc00b809f085215448ee479986ba2b240d843818a8612b20cec481157504f61c0813d167e067432b86630f32150c3e184db200e12ac8a280fd079645c23c7c58d0bd906763c7813d0f32150c0ce838109023d043e184e310462aec40647c3827a0e041c4819c8f1f1e3c3e187988fab19b47938f5b064e11d4875478f833a0e0409e87d50cc60c143c785431e8220da3eac19d070204f43cc854309023d043ea883793ae0e2455d881189c6208a3eac79901fe0c9c2a18f41206a05cc4c54799833a0e0409e878f87121374581477989c621421c4ced1147d067609e8381033a2d9a1c0c77907120c141c08837138d0e063bc8389061a0c2c33183810a861f5426d84ad095603f41dd879914f21e3c814479987020e2433185430faa136c25680fd09561de4182830b07961e623eac7d50702150c1c482fb12051f561c483050ef249fc49043818faa0e043bc88110ef2255a408c85d17491f563bc8389060a27321c0c38115c61de61c4830d0616198c0ce88111252150c4d884db095a12ac07980fd0faa138c1e5877922e11f563ea902893630e2440889b1152e0bec3fcc31304661fe254bc9b1102206744b389290a860e243319044936320441c48305033a49244f0492990220e241828381125213740e6c1cd136124a640892a7070120461c482fb0cc624846ee881112523e5a408cddd1242204426e8a97129920466ee892107120bec40892d89bbb0e24186830b0cae198c70291a71bba24841c4830523aa07bc96a8518a3ab24841c4830523c90d468ea83509f2f3d0492a4ddd92420e243318f970a863d046ee904524ab4b6427188029bbb0c14186830b0cae198c6ee91a78a86136c8a284ad095603f4814c3cb00413e5e1c48feb1242381481489511f2e2532814ce0507120bec4084e0587120c144908e0509ba26da702ce05136d) (q (ReplayFast.packedGroup 6 0x4bee0eb81d50fdd4be61d689b8a5ef0cec173839925eb1a8c1604c4398864b82978c0f906514bbe0258bcf04b54bb626d8ed0a5d7027c0328416a5d3012c12d51a98cf246a2973cac1004203941914fab8a761ad47d551e180ce478295bc5e1256d4b9607c8509095d4b86089832e885f118c21752d98cc6195c26947fba5b21fec26e87f6a5b7252c4aa84df10014b6627184e112851d2e2a4816f17a61d2a96ac0a700ce080a965cecf09554afe24684d4a573143c90a52a78d6e0e728a3c697228d4a267849288a53f012c69945d78bee175a94ec35d0c9e36cc2fe8f36a123009c059819102de424402c51ad8876466a846c563170141fe06091ee8dcb009c3725021871e1ab27d1c3a31bdf12641e04dcf8a6a46b23fec1291bdd1f4e728832b1cfd0d9e1b3837c8f7f014c02885d28f3708b4140420b8cf21e6c3df820b0f8a1ff43ed84e309ba136c04d8099002a003433d908d0aba1f4c081917f0ee11f4e027804d002a00340af810b205e1f4c1ed91f70f991efe3e287fd0fb6138c3df8f410efd1ff6810907f0fb51ebe116827e8f5747dc3ba47a38f5611b43d147a78fb211b43d9479d87b645323cdc6790f5e1e6c3cf86790f5a0bf4278929d22fd1e6e3d7867b0caa026c04c879b0f3a1ea4278908d0aba14d455d479d8f5e19ec3cd809b013213c4846855d205e0f6c3ce85350caa2aea3ced1f70f4d1e6e3e2809b01321e743fe84f5211a157481783db23ee1e6a3fec7951dc61daa3d7c6790cde1f143d7879f20321e5a3d7cfa30f8a1ebc3fe866f009e01349538dcf02ca4a7a953c66f009e013400a800d253e07bc0858dcf02c54a7e80c87709b9f19bc80c833b0ee11ff63e287af0cde3b823d7c09b01323e8c846855d0cf2195c3e28093009e01343de929f254e1df406b84df1a521ebc6e7908f0ffa080a953c6790f5a0bf4027804d02be07bc86a8786a53f013c0268015001a042c08481ef25030cec0b24fa38cf23e8c3cf87ad0f7a13fc3da877c8f5f294c3d74fa38cde3e8a93fc4f1228949ae29a852aa0c7418c02d526785fa0cba92ac08b058d49262f9920787b644028f2c12322f9256629c89588887150422151d78bf648728d8c1cb23613eee2998fba82f314e40bc504b8bf6475a817c535205d116635c904a88af1164355845698f304a489c8f1117b6001c0008c789f1b3e3409e51e187fe13fc20b51dd85d6091c14251d5849645728e5c5af23fe43da8e4c3090645469e28291b4a33311dc24ec0d50939453e30a862c9a9f373c6a781251bf144fe04e8610a22f14548a85115880a182c8ca510b8caa195c06450fba2e200840718177091a3faa875c0a101190f4e2c983d30b5d437e0fb8fe6912f14e444b509197a61b3a81ac5c90cc940b60fb8f22941717cc33485b10cb2282a44bc8970a623c7c0e2809ea053046c0b2500d83720632800c04902113bfe77f8ab49ff700840bb91c69fdf122c1dc4feb82320322597c2990589096612c8b2e9f77153c7dc47858f0a34f489f8d249f2f12048484f8d8d32282a7c3c29d06f936f633d8dbc965706f459582089efb17cc2d84f6da26218c27b4c55d23323d1e0e5835c9e7305dc07481b48f330d944c2417982f21e62785cd93054638f2637c03118dd37a618283229b570704060811e9a830a3461b4d33875a0082694cd331b7634a40948daa9a673504699812f1bd1350609181251a8127864f089189913322408b4afd95fa25ba77fca7f06ca2942754c42b08a9381629c849102f23814738c9b90a61381629c88970a5a10c40bc8f0a9bbb05d42964b73805241f24a9c9531ba92cbe1228ac101d20c8a596c3ab15810576776815c965702541b949e1931a0a344f04afd96ee0a3453f4ae78b6219842c98595064e2b7e074802095830c1c1848020922b24548894a93826a320a545ce7d0ace3862540d0fd064e0c1c01047bf8f7e1f6c26e87c494f3150c767802101d612b2505c53f201927be5308fc1136d276604390de938f03c4194495392a637f24c5ce7f1ce20dec70f496986ca20ca4b2cd4b1b8e04bc70c4953824a35524a7c0bd017e1992494c097013a08220f0c1ed03c105360da814d20f124560df81b0829b06cc0a681b491431a940d848978a7214aa42ec2ff05fa27ba3ddc0c309a91e66248852c8c6714fc88a458193b20c820e6c13d0a7e03bc26d87bb0399147619e86908a1b119c20b4427884e3bfa0e6c0ef09b604f429f81cd0d6a17d488285830af2193c0f2851d1632068c22d84279ed2109c78441cd81de136c09e89110f32225c0e6850d12d216244a6891b125e25443399266839b225c3cc80ef205a04f40e681f109b616042a389210c6624545458f471382228459941cd90ba24a40e6485d922a138442e8816922b288448a922b136524562f08a78912f04f40778799060a3aa426d88970af624842aa8f85023e2452494c4e110fd245626d891509c220b494f8882922b288433986830bba178458383ff0cf6456c92248a18bc224523ccc79911423df44b7463382f62a0409e863303ca15ea488d03112c9228609e86b1114203ba2e8c67b0ba11e663cc830501de136c09e8897138e15ec58b854712422c640b4894f1e8e2cd244bc13d060a07944a9898b064d14661fb841681df04f4077851909de04f429f87bb8d723ce228cc0ef112e) (ReplayFast.packedGroup 6 0x2b22320c6410196169c1dd901aa6e315140d9536f86ca0d2a9b6c1d103314dae12792c0a6d3140c804510187b644043558ceea6cf034c10a50178a76140c80b53658a0646d29b1c3db19dd4d862fa862ca6bf38640948df4a6bb04946e3535b84e217528e0c65723814d6624084ef09a94d5e0c981daa6ab19e43495353848e271a9a8c0e7023213d40b1534fa69a0a3c938534d8042060c8e3534b858a02940455349848e0b02805c4ff20154d0e35086a70c6d4bae2ee8874990725b44e785df13a530ce335866d0f4a1db406b879482870eac1f44075990601d40a184991866035c9a184db0cd221cc97591f710f14d0e33384db0cd221c497590ff10ed30ce26d86690cce19b461989d525d643fc4ee4c338cda136c33484e118662032947c2eb23e5320e26d80750cce19ac9758b0b212a2c5a57dcafb267607d4641447f88fe002a641c6a90d424d0c04f4c338cda199c40a92eb23ee203a5d9c07519c1050e0a18c331765312e26d8c4f1906312a686cee9192d320e2b185671a1930ce03380cb09b6057c03a86a90cd219ac3268c531906063c0c88c3303824a3c20b84c907ee14ac20c80451a33112c1f44c83824201d40338ba7004e0174369870509b6032c0af8d190992105a5d9c0670286048403a8ba7004e01745d986cf1f6a314c5e88d0722ee10f46884bb380ce032c26d814302be048403a802700ba1b4c38293491766314c6418d10a693032c35481b720fe314c5e881971a3334648468c528287136c0338143082d4cfe132827a8287050c033812100ea13245d3802700ba1b347c0917d1831050e26d80750c8e1934269814319c1403e7ed8682939710f45e2407580ea136c99f92eb0ef2403c4e584db0eca4cd404e92eb0d421a9c8a7533b8c8e19340df81bb09a54cd699f9335013d403e26d933f0d521a84807933b15f63e949a1c5551a352bee35486a10b051de626d86690ef2138457d900f268621b49a2c5df10dd2bee27084dd23f61774430477989b619a43358afb201e214c2ee877915e1214e57984e310a54cce093832ea3f713742708862939719a4333866b268a199c336933323f6272a99dc6690cce19ac336911f26864cec3f6934791ba035c453534395f617842ee934290cf13742708866a68b2c045898b098bb62c22999c6690cce4ccc06b88810bb621c29a1c4e110e94bae99f864b0c8e19341ff85cf09aa133c0e4846b25d54cf60f79216a66319a43338b66a65f08b47e0407589b6019c03e80cb00ea33d41ff84db00ce4cf403e933f0cd2027c997876515f613749a18b3b0bba4cc29a1c6690cce19ac2ef85e116b12bee334866b2686177c2f08afaa68719a4335934195fe1774583533d8c8e193408d84d3037e057a3b2c6a10d4e1d92998c3ff00ce01f499f86a90c8e1a84353864d2662134c08d809f1a361d945a1533187fe01f499f86a10d4e13240af81bf2132027c31b932f168533d626d8f3c968b23a426e88da80fb0fec20b407580ce136c99f80cb0d5219a4333866b0cda2d1458089d501b623d40f081b702be046c998809f07ee01f403a83e908312d1603384db267e032c323864d19ea3cf45a283ff09a6057c0df8667013e078491d933c968b136c79e83fb07ee0ffc99f811b09922d1404f923b267533d626d933f23c233d299fc6470c9a013c02984d499eb136c32386a10d4e193479e846907ee4cfc269811b168a4cec93a8636968b191c26d864d09a6046c0658b450bb6019c20c86a10cce1a9c04f8cf5268207840558637120d4d063548667036e02b417a890699eb19a435086670cd61a9c02280a507d218dc03e8906968b191c26d864d09a6046c06586a90cd21a84333866b161223f424c809f1a3607840db807500fa2d1462783e919e94cfe79e846900ce032c35086670d4e13240af909903c218dc99ed3392677199c335866d2676176c58980db13c94cee333866b0cda2c2406d89dca67323f42ed8906a663078435481b72662027a807c6a90d421a9c8075337a63218b2807d1f5201e402299ac6470d421a9c326809707f63c0c26753338cce19b443b80d713b94cc60508416a65f1aa435081fb0b053e8e01a8fa2a65b39546fd832b1d054cae1988db082db0d64787816ca31b16248c64cf38cd633ca994c94f00414c9e8d5852aa64b08cc8845323851e0d82990c04101214c7e125931d8bf616c298dc0a704054c662359098a62f17cc316531584fa09fc03383429e8f07147a341dd8aca0772989c01f002e004493853118bc223ba987c5330a7e061a965c543259543ae01c90eaa61b32241d6811699af120480384ab0092335a985d0c30a7613bc8eac049095545062fd91d49c0711ac3084d81a282380c6c053098bf216da983c0bb017e14b2982c54309614c0e35481b0a283065c6c04c1d8cf6201c6738020976f15042594bb3976e30740cb8bb2976f06540c88bb69b03361c0c88d809c0706547014d47863e0e7a696d141026a04a46fc47fd9a5a04d43fe4d2d9a8e04ac69653018036040a97fc94f02053a7e05b816e9cb3118c293912c99af02e466b4e3f8e3e1b8271dce3b0b7e38fc2d08e9e9c7738ec2d08e589d57029c0dd82089c4f389c7555113a22606ec0d84ad980762b6297ec03b02112d6659b8afb09ba2d6297dd2fb153e20f40e988c8a5f74bec47681d110d5)))) (q (q (ReplayFast.packedGroup 6 0x35ae2fa86b51db135a635a90389a5f03ec6974d678bee09249514d65a39647fc3b190f72531358e35b85f7249d358656083269abf16cc330832687c70f8c8c44d4f8b223eca6a6c67314512d2e2cb8b4a86933a0c73283491c1534f62fe82c69a5f094c3a94d2d89ee1342692c01d0026040a452cd2501aa035c4524d2591b6034c4d9495592d62554236893e90a747ec4294d1f88c6425a66dcdf71b9a04946a64bc183724c6a5d7cd4f175e369c0998d2e975f04b40938d2485db0bb41cc460f80a2183a5d2cd2d1a792e6627a900684ab0c24074825496e70f6c257865f2299276632986551e5522461298101064d1c3e3528ba48dfb17f44ec46fb809a103453c46c388963d42211c43d0a2a05bc37e86fb0d861b7c211800500dd08860228d328223112c7d740c7818e359c9dc93b304422242063cd6d05a235a416b8d6f1aee0b2c6b580c71abe4ecc68f82211ac604a41c28b731aca00a438786d30dae1c1439e93ab20b235ec6b085651ff204449628bc496e70b2c1398d6a844308840558d6b059235a41678d7f0596359c5b98b990d992dce11080ab1ad60b2c6b3939f2749224605682208ea70c14193460f8432417a2a6c5650a99031e063860f0ea61d246bb88911ae612fc2648d791c5e35ea448c7531f164e841f84753818e183c3668221018e02ac6b193b31a3e4e9c6bc84bb1af6017c09082d71ada2f046b740c79ad6224411093b3018e35b43a980ac84432dcc11088908a3f147c0c342219aee01445b99067013e08846be8baf080a35ca5d7c5b92766347c5b9861f20ce0b3c6bf846b08ca35ec6ba8fa10e523e9c7f886c90e6e1b5c53a8ff900be157c6b1812104120de416493c305c92dce6b58b731af92eb62b08cdb00b52dce3078b7320ce16f42df8d7f150e35ca5b9d3b31a3e2eb40298d731ada09cc5b94bad8c1e4ec49d98d1f20ce027c23484651ae635d47d08ff10dae3d8c0148d6504ce359c9d98d1f018e419c16b805f1ade4ea41ba838b1ac51be62328aa8868f0d1c1cb422184ca08841648d688447088c132460fa772359a2e6c513086d0fce21b84310a6e14b21a2c35d053105c62e385cd0cc9031e37c80c71afe0b3c9df40c78df2006c132860f08d235cc2328d75074e11ac6bd86f9015e00740078015175e2eb42dc83f30e462f4c81a834522e205c461480c71ac140d600d9067053235a416983771add183e37c80150036419c04f9035053235a41648d6b0c1e4eb49d2460f85ea183a81ac0150df20074007801b175e2eb48b8848d04ca30a62e290348df3005400d90671ace0b6416582d11afe35ac6b486f905262ef430846f99ace0b5c6b7906706ee0b646bf84651aea11a46b983a708d635ec1688d6905ae35bc057834506ae35840b886f91f4e4e8a5e0c54720ce465c5e08d61015e12fc6b993bb1aea325c3918bd3185205c29ddcbc1003a465c9dd8d6b214e35fc16c826d1acd4eee16790a71afd4ede237843909ae4ed62898548a75f04d402c539da782160a833cd77278e358c9d78d1f279235bc0e381c30396357c8338d7b276e4e746bc81130de61d3c717539da75e347c9ce93b4a76f4e746b9812b081635e29d7d3c71ac635dc9db8d67277635ec16b82cb0aca35bc9e2805f0da61c141be81dea73b4e746af93b71ace071c9d7539da76e359c1658d6b278e358c63c939ca7934edc16b8d66a78f4edc6b381bd275d4e769ce8d1ea78b06f40e38d630252357a9ded0ad05314eee9db8d6703964eba9dbd3b71ac606f49de53b7a7764eda9e0c6ab0c6d4eee9e081291abe35b40e3826d27754f0e6b4829b23394f069de93c11f02071c0e18d5f20ce044a9e0c6cd00be4ede9db8d1ea77f4ee46b553bda7724eee6b582cd1add4ee61368d6ca58b11b496281dea7674ecc9dbc2711ad94ed62058d72a6ff187c9bf53b39ace35b413c82cb1ad54ec616c8d7ea35b0e948d653af85ae35ba9d6c097012a4eb468f8aa9059235aa9d6c0290b724eb483e8d72a75b172c16a8d7ea7570e1461753a9824204a408f8d5e97333e2c5cc8b8b1ae616e41f853a7826a017a9d2cd6d04d23592554c04d1551417e5d8905ea7470fcc9d0c5bf1af94e7e0538c1b1a3d4e7613c8d6ca737149c78e4b7396e635925efcbdf09b14e663f087e309ba1fb29cbc04702094e5627084e315e14d262fb82eb26912ab69c98a7323ee3bfa539caad14e60d945225393947e2a9c1b28a70896b12f425a8664a72324ec497836512694e3e26184c7044925a6416896910794e368c982849a7b387c69e812d1bc94b6e5488a9f09ba2ad26d2c96f12ae13744a6434f910a21e4439834f10592ece0968133026a3692547cbe5176633724ccca8f118e036c4cc47fb8ff64b6a487d11d1055221e445885a8fbb1f74487888d01ae221a487c0d301aa243a3eec7f70fba036c3f84ddd8a7237729c5c54508a937666b88dd89bb74e2c6ed843f1aed4e2e220843b1ae9416e1d1905aa713159c2395387897e0494604538580960fa29c1c0410215346602286690cd634629c0c049021534661d68d18a6ff10ec2384bcf8cd219ac0088bcea6fb3f74238537b800e0fb29bcc36103860d6a0f4c1e90af5495e0e2851f0311222e92b888b11514dde062818494c32884530836515210c968698324a6eb120480f537385e60a12564c53f03e2) (q (ReplayFast.packedGroup 6 0x3ec25bdcd2b064d1f6678891388f6304a40918b7a8f532ecc69087d88eff3e743bf87b12286136c76887a89f3b1ec48ed91428f63450c27e8f9d22861eac3d8877d03ae13dc3e24f9d8f62450c27e87ad06d20dfa695c6630961348e1238f9c8eff1ec48a184db0f5645cc8b385470efe13dc92687c48fb3013c0268bb31a56049c69147d186ca3e1c76347cb8fb21f2c8f587d08f8f177c3e3541f80a6013446c8ed09a7b021c69e47ab89fe450a3bbc53b0a06455c9b187ab0eed1dce3be877327af3b443b64df9809e0c3c249804d217e1f143bf93d702c91f4e3e98df8a83b03fc982941b8cc60c8a9ebc1f127ad5066028804d0501505e29d8578a82b0144027932ca6d317cc77252e58a764da2347c0490d1d40f626e89cc9da7120c769433389ea0cca7aac33b1ea90cce07c8333207a01340278162a07b40f43318333282a4d4c97383cb25c95056183903ca82709741975033845a4622283c3db0a0e3cec35186a5206550462a184b2a81f194c32a85071e553ff633486991ffa468aa06c66b129e128c7a4540b9f060afa73cc6190c3e39e275fcf2117fa14f43764e379c6e159c75f54078a72501aa04c06b018d501e0d7813d03193f7621e846f1fba01c2a02c5f723e9500e76784b0a8030fe42ec4df39be637929ffc0f7095d37ce6fa837b1be54ff634b93fca5cb3b3c97253fd8cca124624893fca4cb2e842459264a7fb123c0104da3853e368a9fdc0ab07160be29fcc583037e15e29fbc2b326291b4609686d09c6b04b471a53f5825a384a9aed35d1a954fce2328430a6ef070c1aa9376936b26d44614e31a7e638c42b08ec0a653013401d9328a7e7158c760417f82fe156c7dc53f1807e0fa275ec8a50fd6036c4094e759d7a186c73a53ef96e22de42ed8b66a7db2dbc8fb8b64a7d72c5c26f8b52a7d30dc48b88b18a7cf25844b585db12b944d689a81aea7cb3c4c38853e3804e04bc02c5135a26a0a223fcc6ab0d461fe2600d1511802325a9f0c6b50a7a18dc22d80a5181d4f6e2fd93db209643da92bc663090a121c8698f9c8a4b14948d592570959303e22d8c0f08a94f7e28191f109663fa424381029323137c8cc4987932222740b5898691bf45044be470991da137446f46bd8d7a1c2411b432d86ca0c04339832d05960df26d4c2eb204d349e693812d1b5134860958d20a7b74f6c2d753dd9116221c46f80d3136d4f5e0068015009a4f5a6d6c3431b594f6e3b182570b6d29ae5358702a7b322fc06d8a20a7af042c0b153478476092401046c787461b1a535c7130e2126d69eb88c890b3120481b4815902a4d1c06a80d31369205642c87ed01b620523ccc799131d29a653585df14d1296e52e85df14b54f5e1b288bea7ab0bfc86b49f394a643244f953d38a9e1fa29e8c27b279f2e2c15f514585ae0b4c721420b84164512873cb0321ce23da9d8c6570c9e4ec29e6c6572763197433193bca293452429840f781ce03dc0104ba18cf62e829bac66b26e9381600d8e04839b16740e640ef8b3a03ba488c50312214d4e28493b0a4e717f493951478bfa451a5a5c67b169521962e58864a6170cd49a94ad982762b6280ec02500b53aae0a08eaa99cf19ec6734fd3824e45f27e4c4f120393d9e29a8fc89bef06a46fb4e0b8342382a554c48126150a260e08f6680471a5c2358fd31e3a045c14483eb0046072c5544f978cd63e5a7b4c4631ed1225e2448896a79717dc59744598a0a1162702c00f1c09160618285808e6304d43984c0b801e302a754c5371d51076629e81d8a2c717ec8b153c980f248d29e3c0ab271b4e3414153c581461b6a935c4811e8249ac0c351878146461a7a4c0471e91147e0818107009240ba0d3c1c50176069c28f438d871a1ab29e1c5271e112fa62f9860b07fa2fa23f4c6b50fd14efe20d938a99e717dc67953bb827a36ce2fe8db2a7731adc1799026815b018c03d80aca767119c79e53b181ee0f7425753ad9e1e13529d5c5911c06173a9d4c3cb09552a860658aa0a74f0ffc33d8481099d44662fe91189ad319ac6b442ed8d6e0bb2484cb3302d624229d2cb7116f2180c5bb535fa6be352a9d1c67b09a94e862ad8ddca73f01ac155533787ae4532993d3370c6d4c262a084aa95172a2c73f52c581560822953c4d50172276a951cfa719391a4e2808692a53338446f881291a91493e0e183749e9f07447a7500b81e2402a313c46d0c4d38fe01883c11c7e01ba8fdc2f7254d465e8cb81b3039647ec7e7817b06ed47ee8cb846b136218428e5c46b0c29465e29c853f2375015e09480568c5718ac31486aca12304bc848518987ae4c22596c053165945260c2818b038a14aa86ec01100360412404c0fb01d2202284bc31f20f14236051808ea0eb117c29b843708ad419e35c91188e43139c3908740a0bf135c20846c784221b1c65a50598b4201748a483c4a07342347e293ae9ef304c462a8f7918613146628805aa06b06cc02081b09f67011c02181b49e873d0c64b4ed9851a49723e0c0bf0f810c9619a853b01f212b43318485090e0c92732d327216d38be05d81869c1702ec0dc81869bef028c6bfc041011535f635286ab21b935ee97d82051c3d35e63368ac1191219925d0c4ff174135de232912e9aeb007c14b4d738062064c83a816e938f0cd44e34d6f8ec616ca6b6c4ff1589) (ReplayFast.packedGroup 6 0x57492c4a7981fe29e48da4d65810e4dc26b0c6b921c90a2629e83ce82c314fc0f881b1051205826aacdfd1aaa04a4712450599e604f2192c505064934e618689da96370eec0658b1a9a670cec7bd4d2b89021f3a28fd3070a3d2dee0ea91f90c3e0e0a129c4b116f6121c242825304820082174c2e9013d34a630e8e9c9a43025c04e82009a3f150c81184ad090e01423fec7fd1a3e383c0968de09a3f1ff469c4c018a2a300266dccdb1a3e10f421d8d949a3f3a1c2208d9699b73664748843f1d1132c61648e4280a301440da4ca984c644da62bc0951f5d31166d591129873070c9114c37a1ba0c9a61ac2f1013d30ce0ff8582983b0294047400d801a50325ffc00d28052ef60068f00970700349184afb801a4ff2573c00d27fd2b7e0069264958300347fe4a81801a3d2253cc00d24ad2926006934681ef003407b49d1801a4f6a4d1c00d27d123c6006932691b3003493a4325801a0c9244bc00d1add20260068d608fb7003468f47c1801a1f023eac00d22411f3e00688f08f9b003440447cb801a35e23e4c00d23f5088600682208f8f003494f47c5801a41823dfc00d269d1ef6006934c8ec700343b147b3801a2bea3d8c00d23451eb600692ca8f57003460e47a9801a49c23bcc00d0ef11e9e00692e68f47003498c47a1801a35923cfc00d1ff51e5e00690fa83c300340f04795801a225a3c9c00d1f2d1e460068ae68f1b00346994259801a09623c5c00d19611e1e0068a788f0700345604781801a2a023bfc00d21a51df600691708ef700348e343e1801a0f823bbc00d21ed1dd600690988ee7003484d4771801a2ef23b7c00d1ed51db60068fa48ed7003461a4769801a32a217bc00d05ed1d9e0068f02848b0034122409f801a027a010c00d0041148e0068ece81df457c077449d81a649e2248c305066a40fa1e7c5fd21710e4e81290c9045a032c69e89d120990e461de8fd123490e362708686870b05a41438c36867b303c04480131e11082e270849c83b317f404382c481373f443414099860219cc322409381ca015e00687d480a700342918fff051e1242028d00d036d013e0dc81a1040101361e79308803337dc0d48103020e02fc7ab401786ae062200ac00d01f62b7a006c77f001a0cf40068eef0efd00363ca801907261eac00b914309b600343bf801502120bcc04d86110f7e013200cc00d07261dfc3d58015002e04241989418802f1dfc0ec879505ce02640498015001a005c00c808d205a501c0db40198032005c02b92370efe07643ca91e90a8a462c229916a8033006400b923707761dfc3ca82e705e61eac89e877d0ef61da43b5804f13461dd2027c3930f56005c89e8771246e07643ca877f05ce024c00683d7011a40b43b94019802e015c91b83930efe07643ca91e9003200341989015227a0fa42a2918b0416114c1c640178efe1e5402980510722005c19483232382450c26d804d8fb61f1c24d40178efe07640fb87c5009e1e541c8923705e6014c026801707ae105c26d876719b61e8c76887a6802f1dfc3ca839105ce0144026800d002e1f2202bc7950efe0b9c028804d001a005c336866904b6015c1c8828080af003433687950efe0b9c00b866904b601440268057070a0a0202bc7950efe0b9c91b86690cda0eec17987ab009a1db402b876f0f621df43bd87690eea268c3b5476f97ae31141958c3280af003433687950efe0b9c00b866904b607640c7837900a2013461c8b8318ae00a402b476d80a2013c60682d717fd1d9e3d593d70ef90e4e0ec854319de1dfc1c9833109e207643ca82e7001a024c1ea808d0a860e440db84a307b6455c3d087670f9a47dc82287908ecf1e543bf82e705e63d643e5439387aa0f6c3ca877f05ce0144026800d002e1f243ca877f05ce0034049808d03b2150c179805300a2013c02680ff06520c8c0db902d23820e2c3e2820b19b61e8c3d3879500a2013c3e3932c84171eac3be8d21282a1db20ecc7ab03b2082c3be41d98efe07643ca82f30f56014c026820b0ef60e4c116824f0eea236495b43938efe076419887ab002a00341948ae5020a195c93f420b8efe076419887ab00a6013400a800d04160414278841683b31e0400680150f56040c04987950efe0b9c04481d90efa1e1c3cf80d3018e01ac3d98ca10f7a1ed43d6420b8132024c027804d175e44f427b820283b31e2c3d581d90eee082a0ecc78b0f561e543bf82e70ed61d9c3c0800d002a040c04980890ee21e0c52490bf018e37e43e2806b07260e440ec876e8f171eac3c5878d0f2e1384797478d801a0054081878c8f17003400a87ab02061e2c3c6d0c304151e2e3ca877f001a00543d58103009e01343c18a49175e1f3c1c887a88f03003400a87ab02061e543bf82e70f261e2c3b4878101a634a43e784f709e21f1485f878c9a53136c270917f0f1934863d587950efe0bcc3bd833100a201342f08281049e1dd2105c4f104151f3e3bf804f009a2ebc1c88d288f93096c14047c7849e1dfc17987cf0f921f1c3e7c5dd0bc21f3a3e4c77f05e6093c3e447959a421e523d2c6b7204d1e5669587a5283e1e523d2cd2b1f3a1dfc029804d24fa0cec20b876d09b613c44ad87a49f3b507c695cd210f3e1dfc93e87ad05fa0cec3be8053009a105c27890d70f7934863bf8051009a0cc41414bb38d72))) (q (ReplayFast.packedGroup 6 0xf2c251816913723cdc29889870f323e921f0c91b13c62734339868509b619ac771899b102e45a433d848107fe13544c793531ada04641e583e08eaf019c33d848107fe4d449a98d6d100e3daa320c58f1152163c1558457130a190433981ff12261a1427191e10fe119064c2867303fe1a1426d90d7139a0bcc3358ee3134e01ac3ee88168b1f163c32088f7245622622f1c4e323c21f922c7c6410556115c44482fd0b72185c44685e30eae1d5476883151f02136c06580d3019e036418990230b1e08bc4af458f85fa19cc5b08ad7164a1b0420f92e10b1e0b642f5488da4560bf43398ed1062a136c06583130b3e191423a91b51276255c1b48f3e91130aac179864105fa201418a80d3062608b44578872900b0bcc35b82fd0ce60c4c2cf864508ea4f0455d4641947e24bc15582331d9a0c6418984db0c811f7619d90ef0cf612045e49353184107fe9728fab0cf612041ff855503fe301c5ef42ab900a26dc40282ab11622354915888c85572014581880508ae1f74155922b12990aae48f8a0513f208cc03582df05551f76402845705e61f74812891f140a286c9568287051a27b418c831301a60bec40e923106b51f761168233123e0bf418a88af0fb920164448805115122be19d90ee900b22244f18457100a22bc45cced109c22032457c8af08ae22244f191b7134d22be44488af09c222e2406d1e1101922e68f088169017478440548af93ae1684957480592e625ec48683bd24a2245c20d897723c23bc4402897901aa3e3a444ca9708ae22248128a97113208cc47b4889915e22d445c878911112a5e06d92bb09b62a5c7154dc1925e08cc51f44579942115c4db84571442409422b8ff71441115e33e8dc108ae19cc8098ed109b623c48f093989fef478417e87dd0629370622b867324824784809868509b61374478880a88af4adc22b889b116a22e47fb888888af4adc22b83bb1b82278c844897a9b83115c95b897f01b619f433d83ff23c2201c1a1810725d2370222bc45717fa4b2e1ff8412a56f4adc492890d1112168496452b7a56e226c11988b4a56f4adc2d08a3ea56f4b244c2517fa3c2201283ac4ff1e79115e2fa845708be1a9429b91f326c23c74305841320ea0184137801d0f5518fe33d863ea0630f54221903122fd4a7e44d895b0fbd4a0e17e90ed08ea2aea90ec41f077649427b6c5f705d648741258f6d058d448689082c088ff107c20e847ea4ff3b44521527d85fa4dba93aced1146d469e58391a7168529f673290229213242453e527193421a12695c66b1a552e6607b8b989b1f107c146806b1b1d48de766822d246d190e06d8643247d48de91b88cca4cb483c45d52598eb6495e9278f26a49b3b344c2523787764aba8a4c53322913e1635a91f282bb0cd43368f8501e219740ae49f192f6208c50b80d713e11246336824709220cd49a493cd064148c617986b71eaa1e2c911c60b0c6147ee690857aa3f34b7413f51eb929e04128f4c8530bbe219a8eac3db23a946961278d5e895716cc8d284aaa3b708b42d951d58a0647c42d991a5890a121c8d251c79106138458a50bf81ae42fa433c86715ee138c42b51a7a5c623ea8d2c251047e00828d1c52322e145fe78e840e9ddf02fc80045b7a2ba1aac351858322fe15fa2d9c5b30b6e197c7774d5f8b66357c2c985951e913ff67fe85b2a2ff12dc9d5517389ee2b428b8c0f7234d444e2a9857e8963003c1f3911307a619a42d7865f0cb2194c258516b81d64c128afccef09e214d48af84d2a2cf1ddc3b185ae99370f6c64d4ae787b61424573515f839611f27b6c6db014a3db28abcecd136d450e2f9845720ea117c23286a5262d44f604488551ed944de4dc819ea2431ee41614ae787a616bc32f859515cd444e2db85b107ce1d8a87dc097013a081a87bcf35129d43d629d86b525ca140c9fc8d2111b2439630a8630a1af43d48758418a1a73f442fa928327c1426e7eb90e0a133032c2504acf959e2d52797c50920463cbc817485190c21374428506187961e1a822c5f70ee218da816cd7f058d31764de86ab09ee15e49fc855518b9407e2848f3c9c0b373c2318e64870f12249d0417591c2041c29c8e0502ea0e1a732c4830a6a39923eed11f04661f7280ac8f712be01ac56b500d89e212ba804c66b0cca1a7c2564fff87ba3ffc20c44b387ba106401d84b29fff00ec2574ffd84d6104a684cd090c6102b60f0809f0ee202b27fdc28f0581342668493431851317635a809f18ba18c27a4c1011e9116662cc865f0b2e03dc25645c78cbe171c26c4fd18d6a4d827d8d1d509593e9635a837f06fa073c16e939c91e31ad42fa87e911e235e2258ca8109613e7617594049f2f14fc3b690089ef7182c1fe85d29edf03548864f6b87960082619cc33013d062e05d818a9eb313dc04f83fb1e793d4e1e591f09e9303b40104f2f879603da791c06701e6142499e4f03845a3b326fcc8f315fe4b8c4e940e5866237a41828ae5047a09346fc866d0d321f0478087cf0f9a03b40728e889e031f0480f4eef8d5612aa767c48b0f9d3a460ff8f529d130c145728331049a383e7938de91bfb02ec0824d61867635826fcc305066240fa6f0c1cb16310576184815c9b334cac7cc82e29b2b13bc42c4d798d6a14f42c14d6f8a863dba0aec53f03e23c8c8af8d6b21d6) (q (ReplayFast.packedGroup 6 0x3f6c3848ca1033617cc1ed8ae705c63b9410292fb0cfa0f6c5c9822d0f3a194c32f85f307a60d0c70d868509b6435c5b9902f2512361c0658e1d087e0c644d342e38e12066c17184db138d0b8e1ed8d7d0955066e0118709135e0b8c8e8819b040e27e41c1cb4709c621e20cdc02314960b8c3848ca11fb622342ee901516c2257c5538b3f11ee275c2c6928303aa0bf429a838303364094592829d0a2e473a446c02314960b8c3848b5b11fe22344ef4a4b947e177452242e3804627bc8e882e313f3177459f84e310e50b8e01189ef0e1247444fc82e316b5081e19a8206900b2cdc271886c85c70b8c52584e3100a2712525c9ef100a203a4fcd11d09c628b42ee8a2a935f44c491d4709804619f454b89f9138e292c38489ed1b4a4b6c55985f30f4247fc18689af169a26dc55f8af9219a43247ba848d10b6032c0b48fea969b137492089cc935f0c344d74af191c62bc451592411385292e4e3802314962ace55985dd15832c0c26e8b3e95672c2c26e8b46935f093c59c80bb0ea514a629489ae954b28b426e8a18888b060c2224a978cfa27e44e3870913da369496d88d51e7e2d348b48a6c949717d43d0918907ae00748a18043227927e601186b7138e0bcc4f788530bba409c428d39510a127be033833b130d0b8e1718331265606f496a8986938f008c8e8498785e64e3249dd1930505245e2448fb90a563c5495484d083332c643318f530ef9008e01181991227150c7a08888919750447d78d1e919303fca0e832311570f741e58782911319ec1ff84f109024a9c91747f19f5e06da28dc5f30cd23f7a1fec97f049a08f449d42ab870e12240bc920883c3046c5d0402383320aac29f86b503c219a42f98be92582409c4de87d504ce008c35641e183320aac0f084db1f2e182c1fe8aa483c3066415589130a3614fc4d884f703c1146e28d866d0d6a17d47e891f322b2441430583710faa4c34644802307f2232a155c1990fe20aac960822d049e19fc09e89870b1f27bc812903c83c319ec1ff8917100e182c4e381e114950aae0cc858f0fe20aac4fc81cf111204f445588c906fd27e626d867b07fe201c4e389f91497292c542c01d14ab122c4ed4a4b849a24ec1f48277082927e619a900a938f271c4f8832701f627de3e092a693e3198c18489da93db28d426e8a208557066409e88890555261e51a901914411fc63f8916d25820eec116824f255e455a3f8c58f0fe125fe190832901f61e0a48bc67b07fe201c48b85d304d22d2c2ec8015064d1fc63428ed10c761fc451f493b802a1e0c19149179696176400a832292273b4448b924c919323544894889833204f42c790050f920cc43ad88892772232248bcdc11309222617986b709b60ffc44481e3073a24160e581c709a123267eb86850ce627c43f8ca1121c228823e4c2f30d6e3f346d8475b812a025c0f983770f91163e0cc858f0fe22b54768875a8fe3136c9668ad10cf60ffc01f83c9100e1e0c00a921906451d6e09e85f5147e288451a89f7149624bc26e92af051a0eec9df8f728eaf0f241fc84128b1f25fc56a8199027a0aae155829506e219f476884db1b4a4b6c46a867b07fe478494d88070686096c7308f871c790aae4c289f71b823f020ffc1eb22250666155936b0b1e07fc0cc82ab1192226445f89050ce61a1426d91691f4a230c1b184570eb60cd449d87f08b1f066415588bf11da19cc342870909c61d5c3f74199833207fc155858f122e136c4c3867f09b63e948f089692026298433d83ff22e64b947829358922f0aac0ff8199122e1ad476889f7147e292c497828d17d6180462e4987860a115c19a88bc8b1f06640ff82ab0b1e245e22b891712770cd41828fab25ca430c7a38d21063e236458c82011da63424032827e8b1f07fc0cc858f09b623c452a8aa712762acc5428589051a0a9c16785ec8b1f066414a81ff14aa24ec559828d0b1e140c81890d7150a36422c7c58f122f0ffc27b9173259a4a6c478827106d61eaa2c7c4f71cc506660ff82ab0b1e115c0cc89168fe71fcc40d4199866a0c1497d837f06c60d6c1ae81690332032c3a9823d0525245e15581ff0b1e115c19a8305140619cc34284db117b19ec1ff8807167236ac9d18f0f09a1163e0ff82ab0b1e245c45e875725f60dfc1b289691dc629b245ec8bd0b1d245e2c781ff117a3b4446a8f3f065a29b246ac36514c2137453648bd91aa22f2489ca6109ba28d246ac2df125d22f645e8a348b1f07fc15588ab0eae280c46a858e8eaf0cd43ab48d592d23b8c54f48ab8cfa280c33992db0d09081e03380f90a12059c0b181bb040d163e52a8a03127636245594457860a2e3c92b8305171e3c941ad43e1808e00820ffc2ab05c60cc499582f3037a0f8411e824d1156115c0ff85231e32080c032858e88af4cac17181bd08ad22ae17986b71eaa2226911809e8fe30a4c79287dd860e30da320c67b07fe421a2c7c37705060c1468444579d120dda1f0cb8f06ed0aae15592c107c226142f9845723ea09d48b944578ce6492434289b72026137440543e1855617cc3d092c1045a45b41e683df07c240942c88fc1115619ec2468ac087c30aac960822d24924094116922714410aae2c788a908ae0aac2c78641130a19cc34284db07c21ad49728fab0a764fe486184b3039e032c1ba93df0332) (ReplayFast.packedGroup 6 0x50e029891300460bac02985f70286091c9a48305112243f4163828f00423c841fc83cb0825050e01182eb0c6217dc31b86a51ac6014c33e81430b8b092411d8523015a22220bec523015a040c01083cb17fd02b628480ad0959050e98a92df0b96407c1a140ad8a124ea407b40778c623ac430a405380a601dc011915307921bf46b180870a8a0bac69e8eb104762924056851080a7008c0be805300ee17dc7ce81af1222050a2c7c5dd14e505f6011817d00a601dc0d793491f060a6400d83af87fe1eaa1a2c177004105f6011807700a6091c9a481af0cda1a641828753051e05363e68f00815b0074007879f123a0074007817d02ee0c344d18361037a0acc0d94053804601dc2fb867d05d606bc1a28053012a025c03d876500ca48ec05690451ac60b1c16183430d361a941ba823b05320a0c898879f0b92172c258801d082605341ac860e868b0bac2fb91410496358c21b4053804601dc0d78f9d00a6050e8e884db0a323cf40a18fe880a7008c17585f71ac601dc0d7867d00a6258c1a284db096209ac67383e925990d161168f030b8a278a029c02305d618c430585f70c6e1a9434d93431ac601dc0d780530b1d05d61d789da80a701dc01182eb0c62182c04f81730bee18dc35281af00a60d140df92a908620eb40d8841300ce05d22e2c9b7134e46dc4eb458f8866027c0b9858f0476478433d83ff0b8a071c0e58c390f8213622e2c17d06be257c159814c8b1f19f498a85c90b96171433e931504c647841a182850f62007424583b9081a276a22dc6730ce228da21bd31517160b021a2c5390302027a0d7c0811acd01de01185f7035e025404b82ef208a358c352837500ee4f2403f82c70586117c22d821b05320f243df843680ef06bc04b8023012a411417786310c2a1a6c9a185f711aa019403b84b109b60d14123849104fe146c3ee85c5060a3c043a944b1882e10641fc83e8868b008c0d7809705de18c430a8d6323c2222a03bc0771acd06be0d784b1013a008c2fb8d6306ea0bac7ce88d5251e3ac431886a508aa116c305846907920f641a2858f09b63cf428c434585d64d2412388090f062e2c13e833521ba041405d83448b1f008c175863108d2182c04e8d6306ea19f44de87a920ea163a4decb8b27ed06be01184b11ac60bac46a81af0c6211a483a44b180462354258465b85d617dc32d934891ab45049398f6c8963008c6b18f9d096206bc46a84db0a324b3433d83ff07920f6404f88070042047495f48d580460bac6b184b1035e18c494786a50d421a6c7ce82050bee23549a482470c2a1f74163809f053202141828753020a3d1c05d801d017e0fcc614845504fe103497d8e170596384a2c7c1070cfa0d0c01182eb1f3a08142fb858f12c73e2498a48d58962041c0118d630cfa0d0c7ce82050b1e12c408380231ac619f41a182eb1f3a081414292fb1af636d4706840d223e168470d41af80463e740d7851923a1196e5c5824723f106be01182eb0bee235426d867b07fe06bc89089630c9a196c32f848b05324a6c3d8496387fe19ec94a84d5039227e24afca551491235601182eb0bee257c445866d2692091c9e688d492bf008c17585f711160c1412388d5a05a0c9a445c0231f3a081433e82eb0bee0d0c08392df0b1f08b48ab92fb111636d20c0c1810b1e14bc3318f468b1f0604298451b9f1209fa288c2eb0bee3e42258c0231f3a478455991e123a106be008823b24a905f600e800f0ef605f404f419b861a123408e817d01910666269840709b1008e011819b033217cc4af819b033212c433485f31f1a008c7ed867d0a2206bc4d787a1001e023448886851b4a27b42c7822d27720dc41a192db11aa3c2c1be41af8336066425885110cd217cc7c680230cfa26bc3d09005001e038c04691d109b627b496d88d506fe073c90580c1035d14460cd8199096219a42f98f8d004619f42a2918907ae4cdc9168ba90a22197c32c86530b261d8c7f6851b06e2093c1a191d109b627b496d840f08324a2446a8275070e05e410484c9151638646f9812b10d512c62f985430f3a0f6c258865f22d61d8a4afc6b50a7e26f48a7846b1a3524461278790919720842708a14911b1ddc8a641998336008c4468543149626bc46586b512223eac28192e5152e12cc9fc854714f202344b1819902f606849b2895f08ea17745b08ad71dba2c924b1ca4b1a3e257c06585dd14e2294c4eb48cb804626bc525819b111a150c09e89c709b640c4465895f0bba2d8494189d692bf257c4b148cb81fe232a446c19b0046271c5598ac911192a5e95082f3239618c228cc8530bba214228bc4ff0a310b8e2fa83c927163aa478e84128337008c0cd86b505c6409c2f989bd229e11a428b913108d60274179820109ee15ea28bc50f1e790b8e0cd86b505c63eac281853b27f2008c4d7851721ea0bcc4fccbbd0c61257e5ad922b13bd145e35a85030a764fe47ac42e38046066c86982e30a2e4744446c7090bba1e2658184e110e51c2658584e110f10b8e011819b21a626bc04782e30f1217743844789820e405488f80c68e132d6c56e896316162db43c489de85c7008c4f782e28a2f143c19a8fe91e7a0dac1d5877f213e0fa2171c0230336434c35a867d0a1e3fa479e92ef07560fec1f4914f00221aac9fc88d90c6241dc98a419b8046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b4440e417584a2353a06cc0d90bc2478488f822f23c2033c26d92cd22e619ec1ff8175079200fc145422f9fb2008c768805281b3033c06c822f07920f643e684db22e619ec1ff828b80ca201c010848d143e15542ab809e84a7287442b88a5219108be57180ce81b3036406791e102eb0dac8b984f70cf60ffc0ba93f081b3008c4d0868509b64b32067c0d9045e094c1ed80cf0bbe0a2c4e2897d1dc61e4c407428b845e4404129c0d9019e17842ef89c312f6273c771880c81b308bc06785df01b2094c65083db051626f445b428b87b6475c3c98927205e136c9b38ed11049094e06c822f019e17842ef80230cfa2cdc51b895f1da2432456984db100a032c3c9902307762b3c3ac40d984a603641174253845e328406785e104a60a2c2f188e28517033c2f0828b1456432406991e110c10a2e12984db045e033c2f084e305164784421846d09024e9c33d83ff15a2222426a85471e4214d486492911b0a15b2145d1e11045094e11780cf0bc2490c9b3844304a60b9c178808f1da228ac4928a07104601ac23685091b41094e2f080231da228ac503882308da142480f8067067639d44328282845f033c2ef822f12da033c11785e104a62b541454253819e08bc1298437054e24e221bc22f019e17244d584e110150a9e768897912e618140e9917e851726b427c89c2845f033c2f085df004619f4145822f054e19cc34284db23d22d641eb8fe8854f08bc14580cf0bbe2a944fe422f85162b54117428b819e177c011825305160a9c33982fd08f61a1432190c909b647a411680cb1fd20eec3c08af311ae2ae43ac846d083e11245758945091210da3c0c4dd21aa239223dcb0511f24b8c5a042a7943222dc552895b01b62094250806709fe0eec20c428b84a6033c8a0847b05fa3b442e4878115ea234c55b894300d6409411688cd0776112430f828b054d1e0633e84e123c243549cc45c9a282136c86b867d09ba138c31f91e115a21fec9cc883f04e236ba23dc47b23c211fe46584dd09c6207223dc47b1162478494f447b88f60eec9b391e1241e207223dca4b04a7033c2f085df0cfa08bc5ac8aa6845f033c2f087651da2478442840cf84a6033c1ed822f004627244c08ee308f508be12980cf07b626f41178253019e0f6c0118a311516136c2718fe9105108be12980cf01b30f6c466822d14e23b32067c0230f02094c0678ad511b625d2067c0230b922d1401185c9133a409411682fd062a032c26d886712763fa41dd91a704a6435406780d9157a2c348768475086e2524928822f08fd10de033867d209617ec98f87770cc2194c08c90d902c603240af833b038a470c21b499d9462137450e493b804628342e4c02314f2094c011859107fe18fc7fe83bb1da2499450e447b9d923fa440942538046094c4c089c912763b8c8f0881284a7094c2e48ca108f518be59d85dd168511ee33e802315a624f44fc8ed1090211ec2ee8b69157614d43178b2688f7008c240867d15a627e417e867316ae2cec5ae858d21da138c55d90c90a6a033c06c90251646107c23d85eb0be216f41088c428b93094c65085c88f2714247f445c984a617244ce80231da2136c17e867324564324812822d0b3e191423a8abb0d561a7c3c988e909c647843f54793819611d425783cb1ffe008c33e80d30cf60ffc3c98ad109aa03047908ef9023236043ff9247068518be20f862e933b008c51889d309c626724e9c02311764d9c4ced1e1105117260118a3b11e60bf486591e110dd094e01182530bba17245a1893b127a4b8c58345c9804617243c0c9b3139213744ce45c98046094c2e4878100463b4450e88bb13a6168490745c98046094c2e48ed1141b478443345c9943a28342e4909a927b23ec2ee88f2924f26f445b8a2d1412249c520893d14452ace08784d4954f178454bc5df24e92a2e0118a79a43e49fa49ec41f127929c626d859109023caa525cf0311992676011899c91b7008c46d90330f0127f64ba85df0bc23b443219033146d25d6011927f11b63b442ee822d231228ea38fc97909ba25d21e2c3bb21b5002e005871f078927e651d85dd1485190e81288b714322a9432148db93f24a3446d49f9a04a274e5188a1d09ba190a4e3c53526c526f676882fd09b6476c189496d8a5247424afced109b6257a4b1c1fd242d257e9019154927725b44e9491185ce35823c0c02304a6219c2ee8781234e25b23c0c67b0f0123567688764911713fc6d547cd804649c23c9c7930042098c8e0478187fe35b440383c907b2008408c8ade8ecb28ac50b897b25c622d2307c9c909ba26ca2e4c05309ba28c2221c5e10d0a19cc51589fd16f622d2129cdf9167505f632a865f2489050e1478ca880ef37d40968d4a80a728742f08a168047008c029817d00ee150c07f825307ba0f2c123878080ef008c029814302fa0bac32d807708851716278901a84930f6c5c9417d8286014c01185f70cfa0bac6b186370c6210dc35282490476148c056834302fa171400e80eb260a1bec49d45c5804617dc175867d0286358c21b80530c6e1a945248511879633ba0bed1310d4a05f465091210c2a0a6404e8375003a1dec05d922e8287014c650802305d6014c33585f7028614442e282472692146c9e68d231e41171601182eb028617dc31b86a51ac6014c33e85c512c5) (ReplayFast.packedGroup 6 0x37c1ed854301c74bb425540df81be019c01180530bbe026405a80cf1da2136c29482fd204a432411680cb267a038c5448245040e2c12122d04b263e475c196859307be1e5c52d42078bbe008c09e894524fa296a071c0530046177c04c80b5019e19cc26e849515361914196858514d24c7409e40df804602648f48ed0816b008c04c8673062209448f48684813305c404c80530bbe02d4287809103e2277c86480cb241604643fc87a0816b475406f4099813202d4127828b064e03a445988970eee0c4415c80df80a6177c3848ed0813302d4145824f062219a476880df0b2205d48ae869d0131037e02985df0e1102d61ed901723e2357c07684850489014e01180b501be11ec02940df8892008c05a80530622033c64d899d1936287418889810d0a48dc1b540b5840e014c7a08023089202d406f86731da2183c86480e309ba2c52071cb4916762bdc24a918c81bf02d4103844900a6008c19a83fd01be0fe467a8ed081bf0cd44648598816b014c8f08053040e3b4426d80b507ae17e42a2899f0f42197c33080e30232482c06481a308bd02d60118449065e014c1038c9b1da2183c17e818f0ce6048486490250066125c5868abd160e163487680b501be1b8c7c092e121520b6420e85ea892f137424a8b4921da2d0a103c05323c20244224805300ce0cd424b850901f20ccc10393c702cd125e24b80230892166631790b3268115b627f833500ce3fa479e8517165a12ce3d3801b00ad125e0298311012111260118449149d11ee8f089f88893014c24b844901223d0425991e1004611ec9a044b38a1e153c90a449780a6112423ac475012111ee4f38b7516de2ccc17e929288eb07c42878f3d25721fe426487a101c6482a224c05323c20cbc01193ec865f014c188c24f05160cd419040538046014c188847508f611d422480530622150c0118889065e18ba23ac05324420c42224c31100a6008c224847508f7244c4fc447580460c4422480532116150c861888901964324641444980a60c44281854307b612aa221c5971fdd0c460118b1500460c44441443783960dda1b5c67114850ae6131863e8517198418383090eee40aa129c2b920a1014e0298091004609444d0828b04a50c4627087cc84a7008c12986848517008c029809104a2471c768425187b6469204cc7dd1e020c9a029c0530046026406c82a70046094204cc28b01320dac01183110886014c28180911942430c42c80cb079610dc892936d06c605a48df890888872a8c2ee8aaa886f153c77891fb08610dae029828b054f14ec444428b80a6008c1538a31105227e40e984e305150a9e0118673054e18bc7708310854f014c048822f090213c433d83ff13e24a9c1938277082d08be24084f1054d02660298091045e008c04c82518fd623a42718250813302440298099045f140c19890c31552216407683cb045d026601180990c5e27e4197cee306234bac437409981220cc4029809909b61204153c67b07fe4a9c4f883228133008c02980991da228c40e9828b8ad6151c072c4f1274d02660118ed11051014e029809100460cc43e684db04a60a2c2708b0d15fe17742c48b0701ca19ec1ff8a5d13e202641918475254d0a2e011888284a3008c94540538f9a014c01189a104a2008c12984db01220a9c2708949161a2bfc8b485dd14ba0a2c58342a78122008c3ff887b10de45a42ee882f10ea0a2e18288bc80a7008c02989a104a2024412387dd0f9a094c58a84db09c221bc2ee8875065a19ec1ff882f0ea64a9c3e0803b00921f5a129ca1d09c220a2128c0231072404c54640538046219c029928b00463b444148f6f04a1014e029849715ed09467708a3081270cd40498de8845f1e0c02b4143849a4282048c091028608bc2ef89de845f024401189e68287033c0b8814284570eec48141718b2219a48b984f70cf60ffc31f8ae3100e09ac3bb915d091a1a743dd86648287024406781710bc208ac0a189ac845722e44bd4171819e050c0488023134226cc8f090131025036649e85df262102460b880d90bc2177c04880cf0a0614ec25980230cfa47549ef91b911de28dc1dd83d521922aec569847509062c7c56789231dad05c604880cf028714ec8f0888881b303640678091004647540a189f881b3033c048853b1112024406791d50046140c29d84b327be0f2c1dd901f01b2050e17e802323aa268429d8abb08ea4094322859f16c90366281853b0b3226843358a4714761624844822d046624ac06c831513e60bec34c814322e205c4147822a8287050c29140d981960c4487993648123024406c85df1616177c118822f104a49043f3422f8bbe033c48188ff07764b2206cc0d90046094c01180d913420244117868509c221d4128887a845f008c06c89a1202620a206cc0231342024406c822f2482240447d825185fa17bc342422f80462c5206cc0cf12060eec0118a1d259222ea048c0d9045e19fc8f0809104a21f8445882fd219218fc093941284a319fc26d80cf09c21f7c17e867b07fe18fc571880704ba1ddc197848d156502468f08107045e03648a08ad502ea0244128828b21924784069888685172074502891f01a65022128c0db09c2031c86487f2845f03648a08ad502ea02448f0822f1da248dc458422f820e4d9c1178ed10fe6031a117d36701b6)) (q (ReplayFast.packedGroup 6 0xca23ebc2ad1e491f360138025018d1eee13282828f1b0e7c7cc83988f131ae474840df81be3b0c73b861d1d751e0633083b88ecb3d2419147098bfa463a340c88516a6074c4854671851a252a31ec3210646011c77a463b87fe19ec4f884d506420c8c2469396892f4e9431d433d892e0ca2192c4830f1a0eb429842a99a7a43e48a986fd0436012c1d687c70f3e3e6a122d10d0d01060e1228231030619c401183250d0626847ed8a03125e0aa4300913a864b19c40119141201d0c46011900e83071e24188867115921ad427d823100460c94384833d03061a0c7ed8d4d125e284445f921d22d90c963c48311064a08c4011863c8e3f00945d6463d959218f2384c67106221ad46d442ef85de022c9e546718ce20266011868301323f6a338c231064a008c3848687130a288424c92788c7b1a0c31e88bf130a4354510432586221e24192823100460c444c2918524f10f16116910886231e04188823100461d940ce431186221e041e2823100461a1c341867115aa2a92188c78104621e24011819d084e1c7c88792790d060eec18890db250d1e0665083c58462008c1e287b28ecb1a0c3388764878b0f143c4878101f23f223c0c0230f1208c41e28f410f9a1eec3c0927912f225cc44d893712191f360118231078a3f24065868324f219c446f47bb92e249e43c0c0cb1f910f161e2823100461a0c34386710eca008c118868709b60f143c480f90f02406a3b2c0991549109e4688a16878b08c43c48023084e1eec34186870eca19c488783c515491eee1188023130a1c2424092790776032c80644278462008c21387b393da1a1a188c4dd0932443c18844279e821e2219ec5f509f614f46bc93d30fd207ec19e8426830714cc2a789170a663eec778854f03064aa42be84d124362df46f447b181e603dc185828f0f2f0d849bc8e2e8f23007c1758a490bee3fea3c6c4831ce2373a3c4c19d0f1208c441384e109c6286c517853b054e4d8c52091f714711e26118882d046206742708a21033a138c11884db00461e248ea83db02ea1a0c3388a2c8f130674271823109b6008c3c482a7201d1e26515910f0d060eec338817514591e061dd8709a21e28fa37dc28f0f511b96784819e8d3b03f407587628c8b454c3c686fc85df17dc17793b10581190e75e88a510ad18fe32b89f08c77183474d46398d6a26bc27b89b127f20802317c65713e20fdc3c1460f8be622cc3c8425584aa2742294c52924263f2c54c46058ce6499a12ec66304b9024e182809283ff14cc0ff45058d3214122e3c6530b8d070e2518eee802f070c00b45ef86a64ec20b6c35702d917ae34c87b08bc700a482c45c9807e1bea2cfc02b1e85166627b87b28ad304cc372425984b225fa294c8c50fca075c4714509915a074c4fd44b39046034c45a44ab8d6a480224bc049194512562fb8d68890f041400e80bb260e37843df447fa6f249ea23dc29903b104367328431013a0434702447580920fa2224c76d0361033e33d83ff090213c44ed4099819e026220ec4db15a1100e126909e87c7081c8f8436b9e32080c0538d0905050cbe0928dfe865b1a5c24487ce8623433c51542bf9e921dfc19442b9803a100c52a425d860e3d241f1878284a3161433092970b49082e340863b0ce620b4510820b117d038e1ff867b100e038a05ad35b082502668f08099046209140118ae30776443c05a424580462c84341422f866a1e0c25940998132478411742318046433a117c023033a433c23f40578662198c243848500ad02668f08098840f0f741e58f490a464d9204cc02301321a1a0cec0230d0d026626d8099077605d61ff867b09024a9c80d4099804605c431c86730b4602620b8c0230d05037e73c8e748123150c278922f19de3ec407583cb0efa2924010828f06c2069415f4053a27e380c904402381be0244011831108e9008e02985df004605c40ba8aa523a105c68f0809180a6177c06f8023012247540ce8171143225f4118882482e302440b880de833b008c048805301be177c8ea819d1432209427091d08123014c2ef802302ea081c0488a19145a25f485f88248123081c04880df00a6008c0ba8ad5045e11fc12885690a8e0ffc33d82ab048a28944138a1b2162278a128ca0512e642fc40d424581be0aa4300867b07fe05d40118053040e08bc048847f0ad2151c15586850c7217ac20f8977246e284a117c47f104225e44ad8a14840f008c0ba847f00a6177c06f819d145a2094127828b23122b945048fd513fd067606780de82eb037c0ba9221012105d612880df8046014c2f080df0bbe478451b40df80a6178401185df146e02d61c48099904613842718a17054e28aa011c0b501be05d404885430132008c489819c82eb05d406f809900a6177c2f0848109e23b4440283ff0cf608bc4f892a7064e09dc568417581be05d41928f41012106760ce8c8282eb014c06f80990a76177c2f0888916b502d604c805323c202d206fc0df23c23b4404c80530bc21e22071c9f106622b94191824d13ed037e0298099016b177c2f08b5a8133026405a92070d560f6c0714099816a47847688099016a037c339863f04ba05d41038ee310b5081e4d5884f05fa4ccc864417589ba138443540df816a033e145824f22ba0c9c34e81750b2219a431f82631e0102d604c80b5019e) (q (ReplayFast.packedGroup 6 0x3bfa286ceff09834e9474243e399b60f8c46744b986e208142948b652726050c71444a180ae18f4609831d06620a1224dc183086f20c4415830107eb060c4b4880110620d2c43e43e394ae2b0c7a78a828663025417c4187830e2c62103cdab1fe60d720a1ce150c3e388a02bc057028615b206fc0670a2d015e19880df0d721e2402b82f31b6247d431886ab0ed2346a02bc33101be015c1948323049a0a2a071cb3509722c5a02bc0e3049e091c11e833101be1e24336805720062ecc29f801504ea12843c5906707ea126a02bc0df01c608f402b82471d12037c0718331040e1ae413a878c840f038c06f823d00ae091c74480df01c608f402b8331040e1ae41cc824d020a02ec18e824705220e7c0de919e840f038c12680df047a015c082824f040e0f8c35c8437246614343ba43e3803a1ae420c85790a7a0fa2103c4f701bd015e29d820700ae4342071c66d15ca198406f8663060e0cc45c783e30cae197425091eb00c2038a25cd1991215038e19884f701c6209a250c6b9200607dc29f8377039615fa145c4f70c5d037e19880df1bd23664198828b049e093406f83230f060c2431786570cc2198c25090e909b6215c306882889430fdc029919487f347b47de436b96ee2ba458b91b716cd094e1fb840e81bf0cc406f8db11fce06f4179828b048e0c74126823d0f82094c09e875b1f7e1f12129c20306d601949c640ff8c062d6a06fc0df01fe094c19883f92086128425a84968943037c07f828b049e094c25091d087f30a2c129824f07f213f41168b6727de43045bb43f984a6136c8e842538516037c3b580e9047a0934105c3f90f8219ec0298b4a82ff094c4b740df84160a2c12380df02fe3a2225ad3eb1109128642891f710a5094e485868122362ba20bfc28b047a0cc407682bf079613c412983f7205e1a946a38f191e1a486a06fc28b049a08f43e0820b063a032c1278247045a0cc43c686a30d4a1acc12981050c7a02ec0bf863b01be14c498387bb17fa12d442b92a5094112d600e89b88943128425a85a916cd12d6433909310a1037e3c686b3104a1eec5fe8bbb0c26215c06f87fb107e0b3c6d18e6e81bf037c437417f84160cc43c686b3051608f43528253049a04143368247049e0c7431e84b5260e151c34d84b923d6161425b80bb0f8214c4412817f09b60074116843109820ddc1cb8413039e0eec2b585a7167d130635286a317fa103422f44b58f8220943c686a50d6604140bf84db0d36032c2ae84c10816136433d84b489831eec14185c7101d05fe04a817f0982464c33d83ff09b21bac0e583968983136c06582830816213c25ac61310f621bc74a8d29105d094e19880ed0a220afa105c28b048e082c09e8252893712d42ff42538516082c3b582f104ea0fdc2168253082d10b61c3842d0f29094e145824f0416099c3b5833104a646a4673885684a70a2c105876b049a0fdc19880e904ea0c7412782470cda2e1424d809d1f7e063425a8253097a17fc82744bd8d4a0e540d944b58792104a24dc4db05160cc48d4826719ce0bc413a824f048e19b404f861303c6126c128868716f24e944008871256621f224dcb8509b60fdc2608bb12256126c9d28eb51aba3ae42cf8eb684a3354471081291bf5082e42c828b0c461dfc05f8331048e093c605823d049a1d9413382f104ea08b48d483ff07f6027c10584b7098e06fc0e5855b174a1f2c2c28251121e1f4c28c8865112e21c2128ce990b4a2144438420b8516188c42c83ff066246a4127823d049a1d9416e820b10ae20fc74c420b8516188c3bf80bb10b20ffc11e8331049a1d9412791a905ba0c74123822d0cda136c25e84b515f642941058ad304a2226c54b895d273e23d244dc5db0bc223f49cf896084a34744483939f12d5082e145824f1136094456b820b0c4e2cf244dc24f04a22d9225ac4db04ea08b425a887b90f6225c54b8b66912f176c443c5e116e121ee9388864896b136c5c284b50b0a16941058b6690df082c4324859851609d442c841690cb241c5898b31110226445a748598516099c1988247049e188c3bf8c0b017e213c11e824d0eca13f426d8275019608b442c83bb0825216625091d127dd128624d84a10b522c02427c67b0ba6380c26c4623851609d4126801d020a0f2c31187ff87ee1052311c28b049a0074278810485170cc45c787c906620c8432b828b0cda0ca432e8661060e213c994830907ee09f413286570cc61762145c3310642213c33683290cba195c330830726521ffc16e806121d20a2c31784db0c46215e01193ee8fff0fe43ff484f86624dcc19883210612213c4bf8857104d188e24d93a50c462de242bc6570cc60fe42ecc0530bb1213e198882706420c2406783ff067a104a41fc8390c46403c9d2483996a2219c58a84df110120be10593a50c462c548428b309053126c9d28e9c827f04fc26c482786420a041838264827f04fc26748259e323efc1cb481d8056314240dcaaf2392047a409c0b70da10cbe6ef832f1ab10d461a8801d0869203e6de8ecf004120366ed8dd91bad202e7a881171f263d843dc442d885a027a3b2c7830ec92016a0d84ae8fff09bc8e046558caa0ee23fcce51025a37c23f9c7f30b7a16fc74747f39c9616ec72b47eb9c6635640948dfe8fcf0acc1b047e5803a004c08247df9946) (ReplayFast.packedGroup 6 0x7c14b83391696060c91d8b6701ea0eec1d683ab07923ebc1118b710b0e168c2d385bb1d4639a46ce85e90542259a111c371044503d603b805700a603b40c188c916ce0dc419c801f052e2d2c07a85f505c618c49c5827504de0ecc1178e3b16e103d61b88b6714fe2c5c07a83bd086e399a07aca83141e24fc8b48ae081db015c02980ed00ee007c15f833901ea060c1b891a905dd0ce602b818323523bfa177d3a51aea088a168cb0f0ce2297a15fc24708f503d60298b4a81db0fdc03b80f505a246a400e801f0eee232402b8183002603b481f824726160afc206862e85a303d41d88053232903d607a805305de46a416842ef8b2e19542e742d180ae060c9d28eff003e0dc4168903f052e088a168c6630f0103d68d480f4845f3abc16c8e5c81eb0eb41db80570306014c1b88eff205603d49d288571d5d03d61db919481db3bfc16880f481bf433c213405380ee0ff41fb807700a6037c07685f5045e4e2a076c0df0c1a03b403b8053045f0f241fe40ed80ee110c1fe40df80a601dc94280df067219447a640df80ee015c1fe8183003e0a6494293491dfe0dc457e8e6080a746a4029409394da2a7c1b28a3480a7014c79e84ff00a7014c049863f207d024e02b807700a635bc049822f21d603b411e827503060a5c77f84b506e2037c7398d9f053e39aa076c05301d908be029841681db01dc194832101d2198c32b89da81bf0dc49c88ea51d4e367c21e894080a7024c03b83fd003a037c81f86630cae19841dc840d23ba014a06fc057012601dc06f88c9091603b420683b926d21984117832081db01dc464805701da007c15f824f045d03b6009801d09b6015c1b88093022e01dc336859703063bfc464848b1fde1f3c1dd840d05f60fd407682ef063a4d746fa8517023e315c89a42efa1320ca206fc60d003a122c33d8052812701dc04983fd075a2b1427f80938cda448c03b83fd01be0c8412783ad283a015c049822f845a060c1b54093876a0eb404986790d2e0d4206fc07707fa195c1d6841300ca0ed4216835081332c549258b10812719e45134077813201dc06f8092813301dc04c903f0cae1a4c03b8403079e0bbc11780670a1e0f243ff4401a6960b021e7c09900ee124403b840301320bbc117903f060e198432e8663048e0a6c02b837102420c3c35d83cf00ce0f240c184011dfe50049d28e411d42355c01b849a880317f43068299058a1134308840107710bbe03b8099048e40fc183829b00ae0dc42018121061e060c1778eff00ce115c9d2860d1c82355c014849b80ba1b3c36582352146084472f8b8b1cd9115e8f08076886f060c57e43e383062d9a1a7d0cf147d0c069c9818301e90b460c18b77162e215c3628ae882874d0458940998132050c9aa42bf84ca0a020a1c0990a0201da04cc099049a08f403b80df0f4d04060c18b7081eb29bc51e8b5f06020402071c8c314b201ac49a409981c601dc194832101ea0c1c0a1806701320a0413282bf0eae1e9a15fc321060e019c14082650cc23df419480f50961026603b805706e2026477f8321060e0a5c8f093a50c1a088e57e8e6c827f0fdc09f414389fe01da080ca6f06962572076c56d1295038e03b80f925e20c8c11e8309057e13d41e5880480ef03b403b8305171e37a481f824d020101de07180ed0d2201dc12387df00c240fc32b84f713e20ffc111828080ef01dc02b8099086d01de07680e302860b44126805706e213dc3ad863b030618e477f86ab00ee09d48fa433d84ea1062168c0570cda0ca4190833d0fbe032c331865d061201040308d6b0826060c954914907c5050e0768143049e093402b837101c613dc3ad863b155a060c30684c080ef01dc73f4143828603b41908661067a40ac3ef80610652038c27b84a10c760d3a0a1c0ed01c61f7c03087dd0652015c27b84a10c762e94775933e81c746a4294824d048e03b407183051c1d04066fe8f2681c714a412380570936015c1b8820501da14a4123824f01c6040411e814304d60a4473082d11c8d050e9af863d063a2592071c529048e015c24d8529049a03b425c852900ae050c07684db07fe19ec22b806504d647042ea8f7b0c7a197c0c18fc7013e156c07144578a52091c02b837101da0934102868106461e143c18dab0eae060c6488eff1b06242a0a1c529048e015c22b814284a7074c0e88a9c84a3176c440414380ae14a4123849b0a52015c1b8824f01da0934102825104ea09ac0a182530eb60404741850923d24faa284c7d31316142471241019dfe2984270810084a70dc426d81011d06094c9f78fdb0bba17847708b42820326d477f810114c2035412241438a520934076814309731d6c31d41438a5209ac13a805706e2093c1168205081619ec2ea8585030612e45bc8eff0b4a4bec0a1425180ae0dc4294824f048e0814375859f0b520944080935e8eb718bc31e46eb8a52015c10280ed07fe19ec34083230bb3198c18485d88d030dc418e863d0a224d7a311c85310ed14a607687dd067a14a43ef458f8bc249c2129c371040a094a294c06105024b2c13242538a523862080d3930b1e3bfa076c10109e2188c19180ed047a0afc1e582528c470c7445588048bff21a40ea883a82030c842788329020218ba2d4cc0b023d167e198938c8adb2c3c1a58a5e8a2f06ec40d45118306)))) (q (q (ReplayFast.packedGroup 6 0x1ac6c543258a6a0c920ffc6b903fd0136242804c8763503c28343af8a764f7a048c48101210e66240915e86d7005498a43658a7e11221a8c0151841006602080188673151c71843378796172219ac5350a3e408a194c01d01d22022193d32512810c8e341932523f90bde17b878b07310c86175851a8637010412643018cbe1a74982425585e608f2086ca7d204640bc1d6810c8463095491083010462008c3d9430184aa060c0fb830100461a0c33785b71fb50c261738f9e8603282c12a42ef9292490444a4255857e095401182e3a19e4f6493c42bf802a008c145d1fd0d05091606d824484ab067426d814c84a7046c940424f88d64042126c2990801091e035894a8483295c20f8a64847b17cc8fa422f89921042111cf21230e057a105ca831562107c54a41d1843e34020d7cfb32569061e448832104821d920bfc763111905860088088829b0f6c2d9414387761712080c5a72112161c5b540ef9602137c59e405780421f0405c84d280a70e8c40e40519476177c51b401580ae014419b8053030600540b080ef050e4d2457e40f583062ad2077ca7f1d8e294203bc2530202075c475405380ae014c07a8015048e17dc17582c70ea60c1407781a500ed03be029801501ea196c6508053048e1d4c00a85f705d60b1c02080f5060a014419a80571bfa01de58c809d21c9014e182801500a601dc127860e80ef0054029813d0d6a14fc33680f50d32014419b805707c603bc26d80770c2a11ac2bc4077802a014c3368699027a015c028833707c603bc26d853f0d6a18c48f184170af24fe423388d880a703d4028833500ae014c1828615013a050c232846b0416006c0c387dc80a7005491d8051066a0cdc02b8053194201dc0bf80cb029901de35a85030a7601da0bfc18302fd014e028801500a605363a982730c61014e07a8305002a014419a8057063e4374132814300a5040641d8253118d03d61828699002a19b407a8101048e06bc111814d0ea5040607a801500ae0c14336822f027a3e3435a81010c1618a423f87d51e4a09fc1498f4700ca49ba07ac01500ae014419a81d1048e0bac2fb8f9d04461d4c16380410c620c1407d86990cda19ec40783ff0f82165c26c8f491e8e2ef407a84871e35074600a83050d32014419a8057045e0404305847f1e4a3cc49ba80528203015c182822f2421014e3a983050fba2ce40298dfd11b20bba029c29326f10056028833700ae060c5bc805703060054028833702023bfc0e8860d274a3164029824f231219b42fd825523ae4c7c1ef865f0ca64ef420041d1802a015c028833702024504029410180ae060c0288337002a0c140b0810104aa07449d28b7116ee25bc2c690552105074600a824f04aa0afa080c0570306014419b8b7702022dc42c693a50bda0a1c0e84223851e07420b0c0570306014419b8ab48203015c028801522820c14117824f119a1d4c19a83db02c1005602b8051066e060c5bc801500ae060c0288337274a088c1b88eff0c1a0f8c08085db1d5d088e02b8051066e00540e882870306081e9d28b7717d62d9a0e8c30500ae11fa0d3c1d122f506361fb8d2c81f736ac47340f59e8e069c58c401581f6091c33d83ff100e0634193801501e906361ff867b00a20cd42ec40f581f6091c07a818d09e20ffc02883350fca081c13682711f06502c37b804107d2104a103c0510cf60cd42ea85d30cbe44fc609884e831b0ffc33d880700a20cd41118a85031a0c9c1718f49235d03d61ff867b100e03ec12380570306014419b83350cda0c143a980cb040e005411184db09e213dc35d823d07c603d42e38f47163238bc58b914725862ba207ac6990cf61bc46de80f50cc908f633d85d50cbe213a07dc05700a20cdc029805105160c6c126823d00ae03ea105cf2508fd03ee34c866d101e3cc492c401580a20cd407d80e904160052145c05700a20cdc145805285df018413f42e38cf60ffc953841500921f02145c28b057f015c182822f0ea603a407d83ae8517015c182822f00a20cd43a9816109e20a2a0b0d0dd167237f4030827f052605841ad41879ece061a155c2ab026a04ac69842ab9a7e04b46f3428b80a20cd41828753040e088a117d19d08fd088e1ff817da18a13448ad919508d605f20c6c65707fe27c20b0c91d05f10576174827e8287345444740f5891244fc0c340f18bfe1fb203bd3f90402160a029c18312de060c5bb8a7f156a45a452840518cda01dc029853f01e2014425585811361014602980f109ee23c402980f100ee14fc35a84f70af2153c0ae824f21161a4402b8183048e08b402883230602032c58b920d08ee0ff41fb840f0776127a028c24d048e14fc331865706120c7407a92b5028601420aec07700a603c4190832901f6057414540f182c22e3c12780530d22015c07881830c1a4e9442b8e9c82c3014c34880f10c1a015c0c183710a19050e0468095031903c603b866d01e21a641828b8f1bd20ff412680e91d9d03c603b80f106424104191823d049a03a410583fc81e319ec02980770cc603d4078807707fa014c009828a81eb3bc42a783fd0766489415540f181e213ec0b0405380a60c1403b903f027903b658181430bc22c22029c07707fa03b4029824705d64d247c1827c80a703b407a91a900a503d61e6936880a7015c1b8805301da) (q (ReplayFast.packedGroup 6 0x39242d987370e9a11bc2a584390a2644b22d9cfa707e10f8605280a105050ece6a48c1b1c71005e72980171c9a0ecc1f08d8d014202946a48e45059e16dc72b873727e63f0c22585c887c30f8436e86e11f861cf42db8e45015602a42e743e19ca6005c72683b30b66352405480a71c8a384416782c91cae390c9f984391e3a45bc8bb85371c72370c983821b07c116ce2ef8e45015616ca2efc5b70e6e17667e1901c8b67005c7268e4f0b661b3436b87490e7a4eda2e3c1931c0d16ce708802500aa171a00bc5b30e6e1cd47e1872f1f6a005c72280a5015602a46c685cf9c22352401285c798ee4ebc2e340179c9e0b341648e471c86173c6c680171c9240742e8c4091a91005e8d08c6f0a2614540c780171c0d173e05080a31a92384402f93e302424a647f98dc28b932ed472445b39c9e11bc21e8d8d014a16cc72245c7a53216ee25f8e508b6f393c2d9ca751ca916a60998dc28b4b352401289cb1c9d168e6e1858f1c99167e0cb8ccf23c9165e2648e4a8b1f063c0c98e070176460a2c0cf251c8515b625d92988a8338446a49299025e304c6e1453397f22fdc3564385870a06d2286c0130c890cf620d8758865334bc18281771e721f9c194432b851e0732130c26106fd0b8e4c49127209909860e782e284ab17f4041864483f7447c1fe881483d33bfc1fe9392811f00542bd808f03f607a42b6408f8d6a15e429f87e904aa037c29986ab282e15ec083808f065647d47ce82f505e6103c20c908d1706135c13c8691102a36b44068dcb04c23742195c469081d098628a8ac2811f1ad42bc853f282e041c3f4825501be1aac2bd91f505ea0bcc16e8201037606f4047841700aa09bc13c8691102a37246e28dc31ba6371c6d3820f0b7e0cac130408f8af61ad42bc853f0d5647d417a82f3040206ec7ce87e9282e041c12a80df08121d840478343175d095635a85790a7e505c3f486170af6150442a91b3067a012c2c0810704ea105c23483ab17064e1412a8273040206ec0de8baf0ef625a4286458183d215048d9856d950e3cf219ec33d0a831ad42bc86ab23e905460a8853b894e4002294c9930bb6265a235c46b13a9148e00893008a3f19f414583428a3746c48cb43eb87d6146c13787f31caa0b6474e451b9aa616ec6a844258c12109228bc61908e1095e76586828487095c12180208a1b352c7408d931cfa1c7c73f45098f9a0162283c0a30f71140605c8bb1150113e62ed83c2836f06dc0d980bb25f913d609e8294825b04ac0968d4289c704f45dd44d98436005412d44c78c9e0d82260c2330981130e3be8b18898300544c144b987fe19ec95344b5898a132c10f44b1898e130c10f44ab893e20dc8d044a188823ba460a449f887611ba15ecf811f164dec08941af857a06ba24ec9290c250aae1558d548937254c6938133024e34c2243c1b7090e06d2197c32f024e04cc69a439f8d4a0e7a248c01b001e096a243c1b9258912165fe8c1d19220a12047c8011096041c40a808f28121fb220ac25b25d2251a0b5c16b137d03f6278841501fa0f74982447b85ce0232235c9e50bb6277222fcae9077a2c5a22cc3bb045a040222bc6a507351126856840088871e440104437808e096a216c3dd0b89109e1479312882b41843d6441185823e0c13d40ad8a4602b2201cc2700bd020e2a2808324690ff6145818287eb05dc1b0428b80460a2a1e8cdab09a50f3e800845e870702e41e842e394a62a841a6428b85161a1c171809b0a863c8c44491f707050b8e86789ec8517148404d41f783ee4b9204dc023002a0b8c193809b05150b8e171828a8137150404d43c58d723b6c8f843b78e2a08321dac37903050e4613385d0871b011c61d8102864f008c1e280de86471b3c02e431b89f226b2177c31b165d026e343809b163649e206fc0df030509162c383ce81bf008c06f8231069d037e011819d06460bbc06f8acd09c6478442640df85de067426d80df0646091417388af02ea222407283dd0d5614d478d808b248d09161228323033a005419388af05ba30741c690cf125e0ed445f438d93ce189c4e6432789b600541c684e30722205a177c323033a037c00a82ef134e2b34271884d07fa0c9a177c3b706760bbc1fa43fd80ce12049a982e7067609ec9e88b8b01160b043518f5487eb0fd48678a45209208cc49743f587ea091400a89e713be11b400a86210c06278a1fac323212a2d1a1e7c2330b490ede191819d002a0e34271909510f10e3647689cd093a21aa177c2e7050a09f479093ce848b358c191819d05de09141798acd09c621341c690ee85df0c8c0ce824505e6136c17784e3071a43bc1c8c8030fde08cc03590d71b150e3619d932510050bbe9928956848b0bcc00a89cd09c622bc40b40df80460bbc191823101be0e34177823111ee0914581438d85de005411889d685df0c8c1e7838d06760e441db85e100ce0a14173858f133a48ac17743b7876e0e341efc33b07bd0ede1db839087bf0b9c8774391879e0e3400a8231072247846414391802a0c8c4e689b70722269a1e7c38d079b0cec17990ee871b008c1c643b985e618c48e58faa8647008c1918459201e0a9c191c231069e08c41c6832312220ede9929279129a036c44c4323922200544eb832312350e361c6801527ba49e21c6c015102e0e344db43b58466) (ReplayFast.packedGroup 6 0x65c1a98e49012e498403740978146393c04b8439087a44b47264017802e02ac72282cd0592391c2f78e428147144c0a880c51c0e028c6c68193032a38446e180a701560614023827a830b005c2898151018a381c0518d8d032a370c05e80631b9e1092051c063002e198c28980c50a5a14dc3558dcf1c0e05440c780a31c2206446e180bd26424e0c18e8305060e0bba062c01702a2063c0628095030a0d649bb81eda28a391a0a8c15100c60f820a8c1511c22029c0f6854b1b1905460f68d8d1c9e018c7298017012a073c2b281f31be20d4c72485490e9a1d3c389870723ca076c6e19299025605447284353888218ba0f6ce4f00c6394c00b8095014638442b281ed03e7030c08f854902421d3c38381da83db393c0318e53014638442b280a12532076c3818fc3022905b68488e0680c7005c72780631c9207b40b68d491efe1b3436986d71f163e0438a87050e7a327472584b7099239446f887111c0e45f40628dc303e638440fcce0b0a26149c8d08e4c83e7159c5c0849f031e47bc726416d83da018c72480171c9e025405480a1014e07cc7228d8d1c22392c25b84c91ca237c42b3859f1b8600ec0b686dd0dbe1c4c39687050e22139c0ed8e070926063c783920482db005c32b8e4f18fe31bc762818f03260a6c14f8e071c8605b48d541ed83da029c70881f31c9612dc2648e51025637c20f9c0631c9202846c680311c9e110464e87230e5e3ed42f441ed80c639246a481ed00a6392a0f6c4b709921fe208ac05f1a91018e00b811500c6394425b84bb1c9637c40fc83531a920edc89c8e111e2215c43888e0726ee0d540f681f316550d4e00b8097012a02a472282cf0592395c721822706a60a441b98d630c2107e600b81f9014e0da470841f98242005c04a8d490ada04946e180bd0092129c082810903e60c141b7406389b6018c6a481f9026a1fe40998e11155e370a031c4db002e195c331806308121352031c0170cae198c06184c900c6276a0fcc115002e393c6a481f91c22159c1d98df1018613247768e4b009244e4382871909ce124c62a8425831e042e00a810a87670ecc78886d300bd0ece0fc8e11002e393c5ed87110002381c8348379076507e600b8097012a1dbc6c68c770d9a3e040fc8df10e22381c9bb835503e6298a0fcc017018633540fc891c822b025c72381151c221dd41bd41159c8e04546a480a906f70b3472243698246370c0a8c015017a054208ac37b1b1a005c7278025076e39442b3813507664ebc36686d31f021c148a2836926ae2e0408a8e07031e37c41ac8f1486f7393c05080a5014635247228e1106f60edc3988e50876f12dc2e78e4a8767159c09a8ca7275d005e1d98d8d084a39441db8d490146384409a8e4f0ace029472280170a82419200bc5971c920ecc6c680a31c220edc6a4801718fe320400080270052370c71c85a31c9631e46f884cb098a14022d1c3b71a921094728801709921b446f84597884a39441db8d49076636340518e11026a393c2b380a51c8a3dfc36b873d0b6d0ece1db8d49084a394400b8e4f076639242d187f92322165a2d1c5a5012e005c2d18e110eea39141db85ed1a910ece2d28097002e168c70887751c8a0edc6a483b30bdb42d414d82a30b030a7c2c08e388767169404b80170b4638443ba83b71a9210947288c7f19021fe40998dc30172132c2628bb115020eca2d2c0171c9e10e430745a3876e352401284251ca2005c7278567275e04d436986d70e0a1cf49ab8e070b4639242d28439087a17b22d2c46f1c9d168e1db8d49084a394401293af0dae1cf43678fb51c9e159c00b8095088231bc24f91770b450ede2128e51002e393c04a80a1014e363470885670b4a39242208639031e065c0c98dc31c0e163c7178e4d0a260edc8d046398142363472785a51c9211042128e51014e38442b3862fa4c231ba2d2c5a50c13102472545a5814236342128e51002e393c2d28e490c1210e421e8629a5f23932304ce4f014e38442128e51002e327c39b87351f4e1cbc7da8c3d0bd302846c680a71c2245dc6e1809500de17a40c781930a26177e7178e068b4b029c70880a11b1a393c2208621193d109672785a51c96177c6c68425015239143048e490882395430f862108e1189e23786219dce3272304c40d084b177c6c685a51c96005c04b8d490c1238443ba8e450c4210921d9ce451c720ecc7f1916e8c4310e400b85df1b1a393c307c43d1c9a110497c8e488c13173c6a445ff9c0e17b672c8e4c8bd302548bb806f22a2168a2efc0170b4a392c0508d49014638442e7c4bb18f237c22d9cf8b1939169625b8016884b393c72a901d0c3e41c200bc01707c3393c72985651c22029c0558282802f394c00b8e4b07c236342128e11014e152e2a585a51c99152e0538d49004a393c5e28e4f012e10e4220903b1c91150630f8e54884b10942a08d490152391416682c91c8e390c2db87370e6a3e9c7da854b192e39322a5ce4f0a9645bc71c821b1e4a0a6414d83570b8e01ca2a5c43908824fcc1d68e488a83393c04b85410e6e1d342378439087a11047268e49276a44b22a0c055039e02547e18c77094304842a044259c9e395c2508e4d074e10f423787370e6a16cc39784248943395c1678e450156384472784a11ff21ccc3a4854c8943393c04b86070942))) (q (ReplayFast.packedGroup 6 0xabc8a240739f2a01040d48df70dda12943af88551945013e0278d48807b002401b8e11002e31fc640803d1b86013e09281330b7637c201ec1211bee06a42288453231e06ec20387f88013002472480d5024635243fc84071b1a00dc708804f0372381c0df8e531c96048c06a8df103ba39340048e491a921fe40928dc3094e01240de8e47007a02740908c7f190201cc0f981ab03c60b4c315833124be390a0f9c1050fca02fc1f94123806e384402781bf1ca606e4703809d01aa37c401e80091c923634090840d04ea394400a8e390812049c7258dc30386048c08383d51b9e44b472681dd887a3002091c02f013a063c6ee8cbb14ce3932027c0d5007a00247248d8d006e38440278e510ff2352420481dd0246391a0eec1dd1ca61e8c03941dd9c96158403986f91c9a064e21e8d0c809f0024724803d01aa37c46c680371c22048400b8c7f190210346a481251b8601240918e4703260804962804f031e06ac2b885771c0e1ab472980b708460b4c7268e43075a0ac43bd82948327048401b8e110012392401e80d51be210346a481251b86048c2538193200602820c9c03d006e38441ca80d51be231fc00b8121001239242068d49024a370c0918e471902080c82782d31c860ac427a412387160dd206ac03d006e38440dd81211b56047c00e800f0036035472382d31c861dec14c40d5871634543b9403f817214ea01ece450012392401b8e110242005c63f8c81002a0a0c206803f1ca209f401e8df1024e370c0e180d50206041c00d875d07b610541648e43059a0ad472381bd231d035601b8e11001239242068e51024e370c2048e4b0242395430f80151b1a31fc640818f0592390c10d833711c203549f884391df6028a06ac1ab0b5a16ac98f86ad09c615cc90d403d8012392414180170242391472a861f04fa00dc708840d1ca200fc00a8c7f190206ec01e8dc301aa16b42d5823f263e0f6c8b380c10246064c10486950f4a20e20c9c3d70a7e4ad2091c121040608f445240d5806e38440dd80091c920a0c00b81211c8a395430f827d007e035410182010abe0de453a873b0d920b241728e430536136206acc8118fe048401b8e110012392400a828304fa00f40c78d8d00123924722801702420a0c72a861f0812392c6e1802d014610e413e80371c22103465d8e4d075a4e143ae900681474df4037403d881200fc20680b915b6042490d84b5066d00266c68009007a0b746a48441006e38445da86cf0dae3ed439e8c4708e20a6c30b93fb1c8e0b4c3cd82a4807b00246a48e451b1a176422086dd188e45bc14d858080133634004803d007638e46e18e550b42110401880a301aa392c38d840b078e126472840d5888200dc70881210dba1cdc637846f031e06542af8bc11c0d028e2208031074606141e14053993a392a004cd8d088200c472a805304ea38e42d080091cae186428b87371f4e1c6c3a1905b078e179c72584e108163942004c0371c2239540298d8d04ea38e40048e0700aa11043d18e5301461c6c8cd91ad0742429c72640a388821b7439b8c6f08de06542b08136801300dc70881b91caa168422080310242028c1a98c6f0abe1b742e1870d0e3606848cd83c71b86002406b8238814700dc70881b9002a0eec0908017031e080c2af83af08de481439b8dc30e3603541e340539caa00546c6844100620eec01b8e110242005c722827d0c3e014c70381b908e21cd47da8c6f00e2063c14d829f0406080472183af0d72136490290270c86370a029c61f08820484238844100621cdc39a871b1f6a31bc038818f032a0a6c14f8dc31c86041c26c84930b3a0f1a01bc12100a635240518df10256048c7288dc30816103401d8e4b1c92393c1d180151caa031470380b7006e36340c9844106a631bc0558d7303ba15943708ce91c8a1cf49bf4037814637c409081231b86014c6a4803b025639442068e491c9e102c72583a3002a031470380b7001607740988037179507760518df100a635240958e51081a39242058e4b0746395413a8e39233606162d987168017395400b8439011a0a6c01b8275213a002c71c8e43077a0efc0a8c2110d7900de722827d056632c2005c275213a38e472180370b42084400541319caa391413e861f08e20b2439a8e4317a6086c1598c230521031605d81030212063c0d284931b1a02ae2208e3e814704846d580531a92028c6e181311ca210347248e071b8612ec729840b1c9e395472585650322327439187271f4e2f4c38287371262077453a83668147048405c8cd50242014c6a480170076005405c92fd0206028c2a181cf1ca602ac20683d50386393c2bd8565099e3fcc32b8e4706ba024c1cb847b036502ae05c812100a6352401d8015020636e497e40a3881236e2029c1cf00aa04d494c8e51097e014a050c015020d014e02a81cf026a3944725812f1b864a6405c8121002a14ec0298e48812b10f4237407385b6395a031c0150211005e04a801700e6363405084a100e636340508d49014a39140318e53002e3844727856500be1b4c36b87050e7a077c1708ff8812f0b34723407380c6394c00b8e111c9e15942d2846f0e6a1ce47da8705012e0774037802f004a38e46a482751c8a0b7c0394097812e370c00b8e11014602540c781930bbd025e72780631ca6005c7088565005a) (q (ReplayFast.packedGroup 6 0x1c1c23780c503b5077672780331ca600fc72885610012005c0ee8e070342382c0dc8513040615240a4874d1a923f0c7bf41dd8066394c01f8e511c9e07746f8856100121c4410b86f31c961d3c2a485130a2a3c7472641dd806e005c09c81bb047a080c0ee8d4880670eec01f8e4f006e00240f58e11037e08bc6f8803302924c6c0c781a9034236347038c6f0db21c42019c037007e0eec0f58e11045e37c472780091a923dfc3668f810e2a07e401941eb877600fc01b81eb1be208be117823d817200ec09d806283d707ac6a4823980ce00fc7288e4f006e002400a810725fa063c05d8c5514d6381a0f5c10f1c9e00fc7288567039e00dc00480551efe0594369870503b6063c050403f89fe00fa062c18f0421028e6a4800917c100fe72780370012028c01f8e4903d63524205803b1c9600541d192fd018a02e47038df1042f4f9464e42018012076c1a987071b1a1cf4005846e83d708040f54211802e10e42208d7f1b190806004803f1c923dfc36987051c22063c0ed8565076e394a01fce11040237c400a803e8403101c725840d18f235220f5c0370141028e72780370012028c7248049081a101c6a48e4b03d6041477b80af1be207ce3ec811283d7393c6a48e4b0012063c0d48d8d004a31dc36686cf1f6a01bc83d84391c9a0eb431a8259007e0af46f840a3806e07ac6a4840b1c96395400a83a3020e063c0d48d8d0062110463780a301aa1b7460a871b09f107ae00480171efe1b347c081dd040606ec0dc80331be10776004818f035233946c641ab8ac642049d74133802a4e02079caaf1c2100de2788e511c9e124c0048017006e03cc65093551afe363479e83f701ee06ac38c86d318ee35242048149205e33bc70886ab0ace2b9c09941ab801231fc64084e709d2158406f84b11ca504ce79084d719b62b2c1938ac6806f13c4650813307b6128c72a8e511c9e124c0049355006e07ac7258417002a2b6426893a30356077431441eb802e1b6c6c6800907fe06ac21e92a91c9900de2789355194204cc1ed8e551ca2393c0048037082e2b440d592a91c9a10f46c68df71c22159c43088630bba21a201bc0eb09e24d54650813307960f6c0248e551ca2393c249800908121eac72581ab03ba39342188e5508ca008c01b93a51cad07760048c97087a1c9c6c687191bee139c2b38e108357210c42585dd108904ce7288e4f0012392420c902f081e135c726843b1082159c2b08e111ca606fc6dc931a81ab0e8c3918fa70e161cdc8cd8e3904ea391430f8470807b00f49a28870807b177412840379caa2eac2e987f300462dc2019c7111c0d002672780371c22048400b8009006600f406a8d491e422ff429e875f05ce081206ac03d0066002401b8e110242005c06a82030aea14f47288d7f0b51035601e8033001200dc7088121190206f40dd81331be2081409286bf19f6370a01ec033006e3844090801701aa04cc01e8200826700cc004812102663c845fe8691194249cc00a81fb020e370a099c0371c2206ec6f88033001204846408d490ff204942bb8dc31bee3e5414484ef020d00f606a855f006600f47258009006e3844099908d113e10e4022846f0c423922099cc8118fe005c09080371c22002401980d503d6463c15b82bb026504c6790870917f903560198009006e38440908017040608140de8e4701aa33141bd40d5806e384400b81210066080c0dd8df1037a391c1028009190235240928dc319f60dea019c03d1c96002401b8e110242005c0d481ad1b8600cc6a481251be206ec06a8209026239241d181aa835f119472641ab804e3142098cc7f190204c48108cf106f6391a098c045002e04c2099ccb11c89035600480371c2206a46e180331a9204cc72881ad002e31fc64085770d5a035472480450263114c829808d1c8a0adc65840d5801200dc70881a31c0e06a46e180331a92157c0928df10376009c01e80b31c960e8c02d8bc520c61b5c21d80030e7a1dbc726847308ca181c72b4033801200dc70881a91b86068c70380b3035a063c01e8e4b18fe320401c803301aa37c40938e51081a392472a81310abe15c42bb8e530d5a32743a58fa70a2a1cdc7268a75089e414c7224131824200f47258017001200dc70881a91b8600cc06a8df1024e39442068e49074600e40d18e070166002c01a8e55031e08240de8e47193a1c8c5e9870b0d8241cc65a919b0786162c18182168067002401c80371c2206a46e181a31c0e02cc0d6818f007a392c63f8c81012e33c41c5839504ea0b9c8298e471c724a742298033052a39243638e42812f025c70841238046179204bce45034606b40d48123071e025a091c27d1b86381c059818f18fe32040d784390261035601b8e111d5613dc00480371c223aac348855f037600540d48dc30346381c01e8e511f76395420780730e4e3e9c38c873714ea391406a80d709c226fc09192690fe62dc2091c7a30df2394c28a8e4c81ab157c02784e480e7392c64b83f11c9a35dc3f9404f8046395201ec009006e384400b8121007a102c00a80191b8639440938df107f6301a01ec009006e38440278dc31f2a01040d48df71a9200f4090801700e606ec6658ef7078a080a039c009006e38440278dc31bee3e542fe81a91a9200f4090801718fe32043fc8073089a463c0de8e4706f6) (ReplayFast.packedGroup 6 0x394400b8567009900b672780731ca202ac0008dc3005a005c03786e10e7a11bc64f804d8ac20132055c007001200046e1802d1c9e393421e8cdf1a9232ec30440739c9e00046e1802d001201cc20680079c9e39240048ce51a9200046e180071ca202ac2058e4a815731bc95186dc800f31bc36e86e7093230c400380aa814311cc39b872d004613aa039cd4919ca392466f843d012a393201fc0011b86002425f803e80a701cc203805280e7112c00b86db000245d400b804508960eb41f486db1f5e01cc36185fb02f2090c3b185b080e7112c97c40539c96011422580170db63ebc1d680011b86002420684f11a9239541f480272096016411086cd015e3e2c02980731be212ec0bc40958012005c203840d1c9635247278e5518ee1b347c583ed07e2001c3f9805308ca37c425d8e53012a301c70840958002370c0cb85650129014e00481f2809b38443ed8e52809302c48b28112808332745948c30807f45f46f84037802e11cc30c8a871cad00ce0008dc3001206fc0e28e111c0e06440ed402b9efe309c24f4001800200fc05b8e49005637c47278d95235e01246a4402b816e392400480410176381c01b8d490056319401940378082000402980b7017e40dc01b4041821e02dc01f80010272381c050804102163522020ce11016e39240298e51007e00042af8009002e015407981650da61c149ab8d8d00823d946bf81050206013412e8186814304e470380531ca200fc000855f00121c443798f110e8e1b4c2738493032635240a480a0832702dc2e44139816e3924029803f0326382c76a902f027205246a480491c9d064e0c98e5300a6394405b8e49007e00042af80091c22042c6a4802b01e606ac3698705076a077a085c03b1b2a042a0c9c03f038a47bc7178e4d0a2602dc72480010abe12ac7274139820e04140238b8e81e700ac9d740b79c9e02dc0298417016e03cc01bc03f006d03ce7258053007e00042af801701e60eb40268e4d0db604560c98d8c81e7124c72580531ca200042af800909ce1d043968f8b0e6e325c72681150a9e03ca08ad21b0af503ce031842e816f174472780f31b1a009402a80b70002157c0048c770dae1cf408a8439087a393423084d720ca185c1d5855f002e395453a8e45013e07fc17c8a49050104560048c770dae1cf4836800081e700242048d49080603ca05bc03f0002157c00b80b71b1a35fc0628e4e81e700fc72780171afe00042af8062818b002420481f91a9102de05c8df10176381c004840918ce3522029c0010a0600fc28780a0809300fc000855f001208446438f7e807f00042af8009031e00fc6c68041035206947088e07018a392472781db0e063f0c7bf8d4900a6394420580491c9637c41d180b70401014e000803f1b1a03cc00480c51c92393c0d48e110abe063c0ed87030e0e1cf47d384db022a014c26b846f0876393208ac009018a392401f8d8d035238440d28e070002157c0c781db0e063f0c7bf8d490e022f4c289902f1d3e08f46f840f38012393c01f8d8d03523844000855f031e076c383873d00c5031601f8d8d035238440c780010abe00240ed87031f8604540628e4b007e36340d48e110002157c004818f03b61c0c396840d1ca201746f8823d0926139a062c5d1007e36340d48e110002157c004818f18f9018e21c846e807f00040c7855f007e35240318e11012b00246398c7680c700fc0d08e0703ba02dc0048c1f1a9200243668c76807f00fc724818f0002002472780631c22068470384091caa392c5578df1016e3c5c6428cbb0fe606bc3b64063800200fc724840d00d214fc0c7855f0012073c2bd81b3038a1024725805d19d637c202ec1db057a1bfa024c503047900fe1dd8001007e37c4024806300ba3522031ce070002157c0048c770da61c149ab80f280bb365411e404983423844018818f0002157c004804900de1b7c38281da80931104727403f831e00fc36f8c6f1c9d00fe0c780010abe002478887050e22076c70381a11c2100de03380a080673524004805c800300dc727803f1ca200cc7248049012a159c7088001017204e40314001807e39440628e4f0066392404a85671c22000472981bf006e002400b8e55082e052410480152086070c8628623177a1fca062ce4f012a00fc7288567042e384204ac095155e37c404a8217018a392a10bc0011ca607ae0df80170267119c04f40c5807e394400482bd0e82013e02784ea812b00dc7088095047a08e46f840959c9e38440008e5300663924024803f0012352406282171b1a04cc63b81eb02ca1b5c0e4873d0b1e025472642178012005c6bf81f988723232062c0c51c2107ae004802518ee1b3c3698fb50e0a01bc83d9357087217fa062c18f1a9200fc7288a931c9d000601f8e511c9e00dc062818f000237c411e8d4903d62a4c70841eb800207765578df0800303140c78e4f007e39442b0800903f235240f58f8103ba044c7088001207107e601f810f0a8e00cc0fc8e48818b393c01f8e510ac2151c0198e49009200dc0628e111dee37c40ee81eb1a9207e620484d083d7002461641dd80123e043a487110a92381c2898e0a818b00fc01b80c50142073c8714133806e00246fe85c70fc503160198e49006e02e40994033807e394472780331ca6077470885610a9a002439f874f0e72))))) (q (q (q (ReplayFast.packedGroup 6 0x10e421e93c51b1900ce6f8800b1c9a392c0198c96807f0d5c14c40338002370c00487271e2245f2016c02d1c9e15940058e4d0002370c004803f1c9600cc7248035074a10ec015846f1a921cdc205871b1bde3942019c03f1c9602ac6c6802d1c9e15940008dc3002e101c2048e511a9200cc062872a807f02ac6c6802d1c9e15940058e4d0012005c1d380491c9200fc72883ed0e4e3e9c382873700863152024c00b1c9a0e9c0168e4f0aca10ec23787250e6d00fe0558d8d005a393c2b28009002e103405187030e6e010c0ed4033804e4ebc7e28b80805b00fc72b802d1ca2394c0008dc3002e01246a48027275e1b4c3828bbd0066159c72740498002370c729803f1cae005c5de81c51c0e064405981c91be200b472880091c9e159c7bc805d0c12392201fc03f05b6391a021c18f00c61b6a020c0b31c0d00fe0168e511ca6002c72680011b86002400b8e4f0156159c6c687691cae00fc6a4802700564ebc8328e490dae1874022873d1c8a018c84e82d51c8500fe0058e4d1ca6393c0168e51007e392c02a80170ed2395c02083eb1caa3e8430c8fa70e6e4e22020ce53002e1da472b82cf1c8900fe00b81cb026500b672984b71c96002c72680011b8612ec64b80491be1007600b8619177a395a005c00b1c2200740558d8c803b010c727800b1c2200747298565087200fc106401d805a392c25b801c805b01340168041002e027c0e58e47228a0b3472282af02c20a4a026c00100160134021844d036101360168041002e071404f402d8086393c0168e490016384421c8e530aca189a020c0431c9e002c70884390002370c00484630852394c020856503b611bc0c781910e66381c15e92911be1010e0058e11005a392400e80011b86010c25b84bb1c9637c464e80499e264792021c00b1c22393c0168e490012394c2b2804103b6063c7908d491efe00fc3664041807e1bfa005ce4f005a3924004803f0d9a3dfc0058d48807f00b4724801d1f163e0464e803f1c95002e0208d8d005a392400e80011b8600e42058e4b1caa0e8c64e80d50872461c70380b3001501060168e49003a00046e1804102ae010c7258e4f000e110464e818f032a3e9c703873720da2f02021c04108160072020c069005a392400e80091a92010401f8f110da63dfa020cd49005a392400080091c9614242d986cc805b007402980951b1900760268041003a1024724401d8092063c00e8e070086394c0008dc301663944004849918621ba43a3802d1c9d01260248d8d009a00e40218e531ca200046e18009002e022c2258e4f1c92158424c84e70ac200e400b808b08721cb439b846e808301246c6804d007239440008dc3002e392c020808b0872112c0398e488083394472580011b86007470380b300923634004818f0082014c724404d8086394c20d804c808700046e1801d1c0e02cc0248d8d1ca2002400b8c7f1902028421c844b089a113c7248043010e02246a48f7f0d9e15a438581911f46384472581bf0162463a044c0a10092363402180870002370c227844d003a381c00b8c7f190202240c88e11037e019c8c7408980923634050844b1c92005c05740438002370c0248d8d0142112c7248bb70872007470380b3002e010c044818f015f02bc3ed8e10808700046e18e51093200d400480390086352471c8f7f0d9e1c2c7bb8fa3078e038472582330fee02c626481628143028400989b88143028472484630002370c00e8e07016601246c68e510012005c045818f18621b8c21084330a2605ba057c0011b86394400e8e0701663de472740a18092014c6c64073830a3e8a00ec0731ca602840c7801c814339440248d8d00e6394c2318527225e39240008dc3001202846f880b118621b8c7c58c9d2736392a050c0491b1a01cc729907f034638442938463225e39247278e51014210e49e180011b86126401a83a107821c6c39b8c9e814301246c68e511c9e01cc729907f034638442b3852708c644bc72480011b861264004842f22520e843908e4a80e7393c0248d8d1ca200046e180090ac201cc05781a31c22076c38187131fa637c40e085610012076c383873d0e061cb437f841b002e3fe4050809e815f01cc0248d8d0836013472880011b860024790844b1c922edc24c80670fc101ce0248d8d0836393c0268e510ac200046e18009031e3c8421c844b1c9200d424c846f0e6e1c6c39683c7013613b2024c0011b8601240398e10809300046e180491c0e06540034049883601240268e530a4e118c003818f20fe3c3405b8df0809339440008dc30012393c003818f032a381c0578df1016e02fc7298561009102fe29384631e1902de0008dc30012157c0248e53003b149c8f7801d1e1102be0dc907f1e0a3be4060930f202102ae0008dc300e7065c003404d9ca239340008dc31a92009c0048e4f0ac2016483286cd0da61c640508073009902867c585611c9a002423084651c96395c30c83f10b821a0c27540739ca2393c2b08d49001200046e1802700b21b5c39e846f087244b428980379a92394472780011b86002401380590d9a3e047e98df100e61b5c39e8561082e00dc72a40738002370c0dd81c102da3842026d06b1c9100b62b084e6800f393c03980ab000e0eb40168439009a3954050861927e6395a050ce4f00e6394400480a0809b) (ReplayFast.packedGroup 6 0x3c06f83db0776120406490c501ce19e45b88b6724da019c5bc85f70641039e2788481019243147a08ca10156003c06f83db07764d4c04b866b215a100435185f70d1a2dc40788b7881933d042788ca10156003c2409353012e19ac06490ad044a1004355922f19ae04ec14040c9899a3cf2055c3cb090245c41e58b99001e00fc1e5848126a63d042788ca10d5612a4200814902320a6405590fb241502ae08c848126a63d0465084f10ef6066c11182e9058d003e01f83cb07b60eec24093531e8213c4335822d01561dec3d487bf2522086c06490c5015a003c35286791a66060c5b88cc116cd02ae04b83cb09024d4c7a084f10cd602ac073821f2346008407b8119025a134c0af81bf08f9039e7a084f10156045c08c80e7221614940c491c5037210240af41178796292207ec0210efa4c8a064c0fd004100fe80f83cb09e2102408b803f037a071c0af80e7149100fe08b840907f60f2c11d848126a63d042788ca123463cbc05680f70042157408c935125b2057c0648507238600fc863411799423d041fd811702c20f2c24093530efa057405680f700421aac08c80c9007e10020aec3fb194212049a983cb0efa102495480970cd6006c147836124d64e3c0ae41619ebe027a08bcca108124aa41e584f1037a072c0e38f6702be1ec40598370812f13c465086990d2e1a7c67783cb1ea2045c1b881611e822e641ef86971ea2045c34c809704320ddc5c3840912090586278869919421a5c34f8cef1ea2045c1b88fbf0ca2120432e8659201212e430a830882af1adc67941498b8a0f7401041418b360744008844882730c544f4413390663f0440b412d8812103495f40f1a4da2d9a03bc07701e103be3f5812d01dd04c6213813c822b198c69c40178d7e005c1cf411397ca2f9c356410d8cf60ae2085d25b10a1041651989cc81fb087410d92391e5103ce7878fb115da12b2077cd35026a37aa076c81714a620ca070cdab275a134206cc0c31b79003e00d800f1e6a17aa06ac02304ad034e5298a6c80a327e42f08050818b00f400a801d01ae03b406980cb018a496c06c40c5a4b6030699c88f4807b00f443a888710d902fe24092a68017002c6f140b79a8a38d46f6404b80960d42059c1e704a502c674c80af802a0d0a055c4831eae0432034c6b100d1016602c91368147009466f40a18d7230ca04bc697101502566ca8398811f4e54077408d89e205d2045c50b0d4a1a32044c3451671021671583bb108e0c6203fc48101f901e696b823080e71abc6d440698d66024a031c8011232035c4a54045808a24b202ec0d311d5016601b86e480a74334507404f80a617cc27b804e80a71ad481385550aae2362027c6b5011e18b2026c24114ed01061b6839c806f010401b86b5027a013c29b85f5009a01640298c0e80b301e4963404d802a013c020804d0e1d013e1ec85370082014c01b86b5027a013c35085f522f2303c052863122620164185832c80b300dc02783c90041014e00a803700821adc215804d033e00449e18c2f05260d7a027c01b0889013602086b7033e156c21593c30985010e356864f06b501060218040808b130451e404380861a5c29b85f52172067c29384c70d59010e01b80410bea0a4c114919d0852207c8a740418bea14dc34b86ad0bea45e43268959006e14dc2fa8c41181d00de01b85370086060403f8f1f013d00de01b85f50a6e1a5c21480450082013435640418c9e0bac7a3809f00fe0102026c2eb008a10ac2fa8a4900930b1c97a8085051e0082022c037085610a4293801b001e0c343de8f470ee247cc35b89a2806f00dc29b92d30a56123c02180850885010e2fa9178808317d416182c7258e0a3c3e34037802a067a019c3ff0cf6033c27892be805b29342ed8a3c805707bc2a2808703660cec173834721f1007e2a28087070a0762009c01f0026096a00ecc8308d5005e0de931a80174fd469d4009867238dc76040079dfe3862000c001000e394a000c0171c92393c0058e4d000210f46c68045087200b470891871c0e00ac0198515006d001e0168e1103d6001a000c009005635240008dc3004e393c02c86d70e7a39540198e51005a384423784710ac2394c0df801c802f00046e1802b1a92009c00483230002370c0198e51093200240158d49001639341d280271caa178c71c802d1c22005c3858f77078210e421f8d8d0f72063c0d18041186100ce0158d49000e00b4708800b1c9a002400b84071c9e39547248f7f08760e948a586d70b421cf471c937f0a2e391472b87d708d21f140f6402b800e10240158e511c9e002c72680011b8600247248035074a10ec24c83c10e3a1c6472a802309d100ae2058007801639347258c970e4e1c64003855f001200ac0278e50805713dc003c00b1c9a392c64b8ff10dae00ac0168e11031e001c6c681ad0346393c01980011b86002400b8fb71a923ea47558043087202341738096808700b47088033001639347258c970056063c0038d8d1f4e1cdc391872f0346381c72781bb222e11c4729801d1ca900ae0198e4b005a38440058e4d0002370c004802b1df2352401386ee8057393c0168e11006606ec725800b1c9a005c63f8c810abe00ac0a081151e4204c42288ebe8057393c6a4802d1c22002c72680011b860024013802b00b2392436b873d08de)) (q (ReplayFast.packedGroup 6 0x19b41408b8d000212442df907919a62a3c9c3811281ef03dc011811b98e209cc67040f785e6025c008809d845a305c140409785e60bd427f933502361a9c35086690c8e193c333864d09fe436461780f71e8e07a46158b9119da204c606401184de049c27f826d05e609bc35486690c9e1a84333866b0d4e19b45c682650022006c084811303f602746048125012e0dc44b48ccc813b1aa408f8dab188a02741b2412784da0994099812700fa2362099c01b002219ac3368109151d049e99d9028823b0bfc18a8d411f82032c0b4822d1db22dc48ae88cd0d5617e43db411981362bc202ec05d1399045e4f7803e82034aa420740f98ade2732039cd63228201cc8b182eb04962e2c1b540f7838a1d9a079c0371ed2067a006c3d301ee16542d7800d0b6103c61fe8b3e809719ac10f804b086e12ba073c67b21b60ffc40392e881a7122c1fb9262819304c43cf40798192001c4a88079166a03241d88b25002a26a2064c079166a0324577801513821ed4514407981a60ff459280791451034e00a89c081930d0442f40c181820a841518c988183316c14f8c5e817b1a841ce8c168163425c18f83e4815b16e409140ab828e36aa050c03d1072146404785db16e1025e5c5847e80830db40b98041036206cc94e8eb306bd024e1dd86ec803f032c00f40918196050a03bc89317d501ae4d288a700d62462004c24b063e08b403b80cb0676060c18c89e3134a229c4df89e10012477a03bc23f04960a5c18f8c91019608b46928051086a136c0ce831913c6269445389bf131a363c48c405184ee014420c4053816e04ac09a8d3680a30c7c1ed8106809f041c33592fe809b035c57c403385e604843e48fe71b620db401993b91ac618c409e8203263644c4141828504c6172c974841280671a4409087c90f12437c0278db106da0bcc35b8d630c6e3e1431886ab090a00cc08381fb1ba6373417b80230c16119412789871b9610346b88a0f21922692019c6b705e618dc35586311b620db41dc85030c160282018c0d31399005e4678a8303aa2b2a004c16b1319001e003800f11121a9437a80cf0066030c00b83dd023a36ac27884810972408c07282a712260f2c2ae8f19001202bc0c180770061002600b8ca1000e244c072800f054e13c424084b920463c6c36d80cf006604742ae8f191f9e222435286ab07fe491c9559046800f014c9178015001e005c1ee8051020602ec05e8009000e013414583db07763284335832501221e5c2eb828701cd024629180cb16e2040411682ef0bee43fc936801d14a629ea029c0530d56001c028801707ba32842008b8b05ce47e2029c0170012001c026828b08b1014604b800702ae001c00b80150012013414582e716e21204278838101960eec87f85db0122014a026c009002e0f6c5b3801707b6116c0b840219fea0b1a003c009002e0f6c1f18097000e1254004800f015e13c4249855f0306125c9d2860d16e2139439687371d3a3a5c2ed8472800f005c00a8009001e02bc1ee83cb09e2328424081830042001c1c0807f01963d44026877d051e11fa026c3711dfe04e44f48e7b05fe0132003c0090306008400b800f015e0f741e584f1040a01dc70f8051095236d40038077040a1df405780fb1bca049c4424051801e02bc00a8183002e0f741e58ca1245e040c05e80bb006202748968e1d000e1dec601820a800f0dc400340218306005c00a800f015e0f741e584f10a6a408c0108335040a040c03b80f30ab602f4018c9a31632001a010c4f12046032c0c18017002a003c0578ca101d60e1c08f832502f63b541b88eff1c3237d473f812b01d9002600a801707ba0f2c1ed800f012e13c465084810cd6410c33c905d1e961bd435186a5245e032c95384090042006c291823b215a0b141608df7034a0b7407e80ed006233541b8800900a227343cc8e2680a30c54223885c80130024864831505fe27aa004c9cd132a14a4004403186e203bc155939314e6024c2ed8447132e43245004021802e0f2c1ee84f10dea1a94917867909021a8c1ed8097194219ac3c38021017a05044a7400b8b7a002a00bd1d7002e003c67786a50dea02bc6ca8db9040a02b4355808d09e240bc650829b081e135c0288f210c6e336c5698d9b1c423a4c0588e8d1d2a00c42b38fdc80a313c420c4017802a358c055822d0b8a032c18c85c50902003c27880ab008e44cc05c8db923ae410c056808d1b2a40bc6778ca1003a03041cf86bf002e006404a905f19b619bc02840c184ee1062028c68300a102b61738db90b8a13c4817800f01562e74156879704ea011c1168cef0d4a12046ca82050dea02bc00a913301722e9409940ab99de1a9437a800f011a32846dc80ab1b2a02b410280df00ee02bc70691d705d6081405780771c36388401e85a10182005451e90cd13a902b617380ab99de1aac6dc8ca109e20b1c790841880a727cc4f34051919e2694029884a801f003c3c9403f8d0601448128c82801f02ac19d8ca11e8212049a9800f01920f6c01f80df015613c482180ad0036025c17692f7050e089c695820681cf2ddc9d28bea815b02b4355824c819313c40558f411942003c01f83cb09024d4c3bd87a90f7e4a4414787b1015a088c35592468157003c01f83cb09024d4c05580e70df60322073c0f9101103266508f4109e2) (q (ReplayFast.packedGroup 6 0xc00886a90d421a9c336805f0816056c31b9181021e01bc5f18bd717ea2fc429985650596187c4e68605146101be33486670cd619b40fd405f8002016c012866b0cda00a402f806d1a16313c57c89cd01b623b2036c66b0932312c57c405f80b6000c033802d97e619a4335866d0a3e2142014c029005a01d45f6405b800619ac336814f020d00b600186470c9a0512014c0110cd21a843538cc31a16313c31b8d170c3e0ff459d40258d521a842bf400180060044334866b195e00046708025081610349a18cd919a6334430f8067193a1ca47d386c90e6e11c42398439088221245e390eb05360b941668f44804b000c0338cdd19c2000c00886690cce19ac336864d151e4bf405c90c526860282002c067000500066708011195e336400280030cd2199c30f8025081a3344165800104d6318c2d0802316c5009600186a90d42160c9fc8579014e2ef2001c003000b00449a14003800a000c01282cb1915009600280250c3e000c013c2cb1925009601286670cd229341fe8a3a804b004400187af0cda40944f3401d841e19b44d38667003a22148ec8682803b035c0668f2c800b004465f8b89000a1b4c382800318f600740128027031e32bc0148667002219a43258cc7103e00f2014c01102a6052c6618c55187d009e01280111712000c63d866b0cda041c0088cbf195e054c0a58cc3187e0b5c1be8730804b004465f8b89000631ec00e86690cce19ac3368be3004a00a40fd8011197e2e240018c7b003a00940148bc317c6001436987050d9e3ed4016809b00ea009c66180a9195d00a60088bc3000a1b3c7da86a90cd219ac0c781b51fca3394051907b053632dc21c8cbd075a2f3c9c280c105ae415c659402580222f8c65f8b89000631ec0148024805b199c336866b0022000c63d8caf0676266416b837c805300445c480050d9a3e0403a8011195e330c0a38159180a479461f40278cd219ac33689e715fe036c479402580222f8c00e86690cce19ac33681fb00222f8c00286cd1f020094602871123ca30940d18c3e804b00446578be3004a02ac03a8cc2804b004465780252605007600286cf1f6a0044657801d17c604bc61f8025a11e0b5c659401d82420044334866b0cda2384083818f003a2f0c0128c6f00de32dc21c8474803b0484335866d020e004419f81a9017230fc0948c04800b0044334866b0cda2ed465b8c1b203a016c02f8c5f1786009c0908be3195e02c44708107010e11d2001c0030022001465f80a500520a745c58ca4800b000c0028029171619a4333866d00da00740118b7100e240940164071804619b43348667003a00441198b630c3e18643068cc880db00446638c71053a32aa014c0031716004400186a7000a0b0401486690cce008c9f340298022331c167860d1a3900161348219000600443dd400380062e9c008806d000a000c2dc86a7059e34742e58d0308263384134802880db0014001919d059232aa014c2c718e23464014805b1a0e31847d04005800600446634003800600440028269195d000e0018011000a2e242dc8c5f18361b543a28122800700440028b89197e16e4333866b0d4e186466485cb1972104c20b84db012e09a40018c5f183600a436686cf1ec63e2c7da86cb197a0fbc68c83a917860b1c8ce807d046e08d4038806d0bc248fc12340a98022054c0ac8be3187e45dc0cb846d03b5025e0088caf000b16e404b80050c36187c68985cb19fa104c052802918363d8c3678d051f6a119468c8bcd22de10e481d4005812e16e416780a904d2048c2dc87550ea23e2c36b805b1836001463a83ef0b9631a2054c2cf0b72025c0568ce30eaa1d442e58f8b0dae334c02d800507dd0296635826919b1025e5cf861f0b7210749388ba3173e187c00886690cce1a9c33685e516c61d547c58b8d04d22dfc04b87c3080e0b1c5cb8d191f422e6a04bcb7f0b422e5203ec01101822f0c5dc829d177d00660a580188087004416c8c7a805b19a4333802c808316fc5b8402f97de16fc5ee401180220ffc052802f05e209b40088097171a099c6318029015232b435486470d42193403e804303c601041fc839a815316e4202907d19a50296325881f0021025e008864b04de207a021c6a90cd21a84333866b0d4e19b408380f6805f004432580970306004401782eb05ea192c88a809f2662193402180a503c21aa435086670cd61a9c336888523a6035c08981070b320412052c6670cd619d2021c6670cda27a2017c043002216e432582f9015202941ff881f04da099c5c68bc718c6334c017907c808700440218375038e072c1ff91808087010c008864b012f09b440f404380223334354864b0c8e193c32486a10cce1a9c32681831dfe0d7402182ad18c64cc404b8ce10b42334437883ff1c06105c4458198812f192c323826f17a9011686480448023025c00880b30cce18349d28d1c8167199c008866910ad01f627f8067016601f461a40ff96c2180c5b2409d813a2d5204bc0110046183468e809716da19a41fe809d81fe2d5a04bc669012e180c1fe8b64812f19a41fe8b608023025c13c80111fb6027207bc1fb0225027667080670ef21a12008c011012e09e413a866716e20bac334866718c6000412f8044812f0044333809705e603dc5b88885013a0bac08d8c170d5219a4350866b0d4e) (ReplayFast.packedGroup 6 0x162406f822d05d647cc31886a52376169c0cf809281bf01dc17586f680ef0bac03b403f95f22a4479f803e802f005c052c37f014901de143803b00e601dc00240498bfa2924174804881b345040634005800a2d9a015c0050055006e002801a81ab001408e405d800a0172035c00500d503360028884802f001400b40c7800a2dc2062c00513c10306002845e817b00143e140b5800a0b42059c005102902c600293a4815b00144aa40ab800a283a054c005127d029e00289a4814b001454140a3800a252a050c00512d50276002896e813700145bc4097800a2ba2047c00514fd02360028b528113001458b4085800a295a03ec005126501d600289f480e3001452f406f800a230202fc005121501560028918807f001446e403b800a2dda011c00514a1007600282f3162e005400993a5003a1644042800505e64e943008591002a004c17382f10196036c06b890b110a07bc1c8915d119a1aac2fc87f0803b001400a8013162e007406580db01ae242c0318884803b0014173801c802700144f4400f82f201e2004c0ff013900160c18005001e0f6c3c98005001e0f6c0468310800b00240078023007e0014007800700460024007803f247a037c00a838d00aa0054004800f004648f401f80df00261a6426c825b0f523ca41b68ed3007619bc0b84055885a003a01fc6b703ee1412011c05f002a0ff4011800f1942037c1168055069e19fc01f806f0632409407384b280df0ff4008405587fa3b3400840238a42003c79183fd002a275c1fe80f10046032c085838880470ff48648811042900260078ca100be015400782311776008c1ed867d26c613c491089c71f921aac4ec90d70012062c3d08d9b0172038c04a834880ab0ff402a405f800e003e0078231045a035415f400f87fa2c0c0c1800f0a42017c1fe838880c7019c27f933c801f00541fe800f11aa018c0078fd880c7018c065818300db019c2878962801f018c03680cb001d01b626e82bf07fa01b4929400f80ce136c00781670676060a036c063057e08ac7154063857e0ff400a911f00c61384032d0c91045018e1fe8015223e3f6202fc3fd1581016e2a28177079d00860bb80870bfa008412a400f801e07f40c1400f80b6017c002c00f1942037c116809b000a0c3c073845b022e060a002c09b000a328406f822d001e19cc0c1833301ce045a02fc05b0136005408c831b00b6026c873405b83de060a02bc7d11f810156011834e8057015401588a3162d015600a89e8805700ac48540459d163a1c28a8e08803f08b400f4001800243da021c00101b10106000880e807b0004319403b80020d4201cc001277500d60009118805f00046d9402d80023d6a014c0010449009e0008cf0804b0004356401d808a0c6200dc9e905fe29fa008c01513ad001600a897a80070c042c9859507ce0222000c0050002000c0088cc919c609c41658c94800b000c00882cf195e09c402140018006000413b80030036004435086a70c6e1034205800102b6001401286a90cd2192c32386670cd619b405a80c5198e31c400e8063237a0a8c22a90eb17a10076001801b00221a843538637000a19a4333800102b6192c2068647081602d406282711926340c67c83a3006a00946888c710cd619b440a9153237a007421d8d068037001403a8d17004a0004001801b005209c4013402980ea001200dc005004a000c204807500221a8435386370cd2199c661802918d9001601280010006004433486a10cce1a9c00282710036330c6368d17004e102431b80299a1633dc30f85a116c5009e6478d170c96191c3338cff0baa010200dc001000609c4008801b004e331a00dc001000a006c001840b005a19b43358107047a460401e8028805b000c0008271004a1aa432586470d42199c353853317e6102c20680b5005e2dc200dc00302b6016a002c005007200b400186a90cda19ac03292fd0036041c0db88e10076136c323805726762ef2016c6a7002200e41638005004a000400186a90cd2192c35086670cd614cc01687fb04e247d440f93e68073199c0128005110a000400180110cd2192c33586a704e2015402f806d00722f642d0808f23ea207c3064039800600e426d80010c8e19ac33688e1020e006497e801b0052015a036c00309b6000435486a10cd61a9c3368533003208f4629812b1831015600186a90c8e1a8433586a70cda015429992fd047a04b202fc00309b60004335866d17da006411e8c490256304202ac003000209c426d802500221aa4334864b0c8e1a84333866b0d4e19b420486370baa02845b88583003200ba016c01117b22f8c15180c6804b00040018025039e0554016866b00060154334866d0a3e017c581887313ae035c09b403d800610340018155039e015400886690c96191c35086670d4e102c31b80b5018a04dc01e405f89b61aa4334866b0cda147c60b901110a100b60018025014e06fc5de4025804a0004001801100ca1da403380bc8053000400180110a3602f2012c001000600443358025005200b4205918104e208f45ee82cb17c500b633580030c8e1934002802d047a134a02dc14f17e500a602d86a9019606c400180290816222c8c0402980b6032c0c780250cd619a4336802900da31346858c4f15f2273406b81db0e0e1cf423783bd17f5016e000805b004a)))) (q (q (ReplayFast.packedGroup 6 0x17e435586a3005203343da80888053001c27d81f10112025c2be854720de042a004c00900ee001c187800d82520222004c12f00ed001e004800709e20034014801507b63f243ce8249019627642c98595045a011c792802d012a1ea409a8012805b02e40bf4029801200140038015002600f404e400d805213c4240800d23c212e2006c02909e2001c6508009002a00b41ed922126c63d740a693210d5603c44ec822d0076040401880a700d6003420f80511b2d00c68e68028805b00540048007000a00a406580a1018e001444b809d048a004a014c009000e13c47e4901b000a0eec00a8029018e161c2d3926d017900a6278900701e2120486190c501ca072401493b3024d00a624084f1218a0ffc33d83810012001c00a900701e23f24002869f20360eec8618ca1019a033c07080430186161401d802d0b4e00dc05e841f0eb2017401840098012022a005c1bf024d002633c90ab1f5a001c6508015076219e4279904309021bd405f905d09721a6c35283f707f6012c6778409001601fc857802904fe0cc41ba8613258a304c98984d3086202a40b4803f008a03bc02982ab0ffa002453985db0466279a022c817106625a41a6403fa7220aac401400b89e6410c00a8679017e1bd43528cef26aa10242408fb10762001c34d804b07f612e482e8fad0196013c0818cd70a46081433080bb007e0cc413683750c262c6407680ef00a60aac0348a73136a074c005403f84ca09fa01ec2330632024476f4027804e031a01cc06f01b601c200dc0f7003600e401e906f007500f62a180888073151404b401b8a8e14fc07b86ab0006150c2a28097011a03d40448477002a006c00290e10ac614441bf401b8a7e02342a1808901ee004c3558003003642c40668093045a13fc3d08efd0b61009609189b901ee01e2001c0250006022423b802b0076008c00a8013204a0bf411690ed0189009e01d80b10f1d000e0158027045a003c2d886610005009e00a8027002500be80280cc8057005c01780050072025c00a8013005632840444039802a00bc002801304663b7c1dd83bd1b2a0222017c00f013900ae015800f039900ae119902501560ef476f4027a04a008a012c105001e009432f86610ca600b2012c017004a042c02c4025802e009c34c803d01ee0094007802b00f224842b981b300e6479c799809e8057005c01380f7001e198c07f83611e4e2ce4218832b1e661db400281b3022216d2013c0f7023204aa00bc13d001f003c00b8521259e001c013835b050e00fc002800f020a00ac01d81691dae16242f8841b0dfa025a013c00f020a009c015c4770111009e1828013001e0d6417d810502d200ec1898ed7045a076404b400f802e00fc002800f004e0d7c8df835d050e0a3c186803b0b1200e429f85fd010e35940da81f11de619147f09000804f005c2908c2f000e00ac00b85210a7e009c2fe80871aca00540da81f111c23bcc34789a2804f0d8c00b8521005e073c013804506fe2a42022c017007e148400283bd0149009e00b8521005e07c40158027001e2c6468a80af0cae0c3408f81250332011201cd0bb012d00be00b853f036240d401580270a422c644d18657060a0c3409f81088057005c29f803f000a07940e38c391aca40d4065802f01fa03a4075802b002500be0c68016805702240608e2a804f005c29f866306c20a3c01381e5187240d43e040278cc6005c2908b18801f005c29f812b002e14fc00781b3005607d4013402b8a7e0d74331876d023201e2007c0170a7e020403d800f0232045c04f400f801e01e407f80fc804f005c08c81cb013d005e01f8005004e025c01780170076162401c841f245205a401d8007005500e6017803f000a041407b80d8805f009c04b808d007e001404d802f007203dc07380070236030419e4039804e026c046803b012e107c01f8005012e1d6400380c0805f04140b480270076001c071402ba5620222013c087007200bc35d801501e6009c8c58007010e17f4015805a804f00bc01c86bb01e615142fe8699004e0082079c0870072359425e838f0551036600b835f06ba0a1c331803b25a2046a039cc2f06bd00fe06c91d700e616e4058803b0b1a412c3bb8213007d03168ae80c680b3041407b811c805f00bc2a286af002e04c402c83291a5e191202cc02f0d5e005c09886fd01e60164186850c816b031402a80b5051a035c536813789be38b2050c0a122c2279a09ac075062d04ce11680151c560eec4668005077a00da097d0c9004501f603a831480ab028c02a93d500f901b628e80150026008c03690c88253004c06d805e80db005429091850196147403680b2816f3f04038404f81161a3434d804e80a7014c05b8e010252356a095c0e700f1049e289855c824b144c21941238a2610d203cc52d00f104762978078823714c403c41198aa201e208bc55300f1044e2ac8078821f156c03c410b8a9e01e2082c17b00f103fe247807881ef14e403c40f18a6a01e2073c48900f1037e065832e8067005401940a9a16e157203bc015002501d617f82fd00e900de05382330151005e00380770bee4bcc7ce8d63045a005401b807706c600ec039801701be05a40bd807901c70224958809681bf0d8417d80938626004a01fc30d07e9005e0028017236e00fa01bc015006e3e7401d8073000a) (q (ReplayFast.packedGroup 5 0x1c00a8b1d00320684557800b165e0a6402582c28017008c1ae800b25b101ae0248015139a011c0268dd4808f001c26f806b008d01f600389cd0242041c01b8db70077075c0e9803a80f7001c4db4079809a12e402f90c480c700540248063123600bc4c289e322d2069c4c788a9002604f2031c01513ce012600390c90026288409b8a34804b013402183ff022a018c0be4023800e009c35280e700f20414089810f00a2046c01188e1061a0124012407981ce013401386a500860f4403c4077800e003a03ac4df0011006e00090008033006400d407384e2006a022c045003501be136801a809709cc00d404786fe00f2014c01b008e00a40134047807e012c023801700a601bc02ac047006e1a9402a406f87fe01ba005c053001501c63528383114101be02184d509a2002c0734055955e017a00ec055003901b63cc802e80d7075c26f803c8007034c001400d801a121a034c00d0939019e006924e80c7003407d405f801a311202ec00d12d101660068a6080ab003448e4053801a24a2028c00d1229013e7d68002809b13f4001404b9e76000a023c6b1000501163448002808719e4001403f8cee000a01ec00d152100ee006889c807300341b84037801a0812019c00d106900c6006883c805f00344cd402d801a2062015c00d0fe900a63458002804f1bd40014023801a2c6200ec00d1a1d006e8d48002802f0d040014013a0ba000a007c003068200544db93dd21922882006d1070005002602689cc800b000c27e86408007001c03b80030012023a001c00d0006003c047932f0006006c00782e7000a0cec0f78067257a1042002c0cd27aa0222001c01b0a42005c18780030c2e004c002822d231200ec00e80cd00aa02d406a802700e2035c099401d80260014116803b2312000c30b801700360cec0f78067050a0b74178801d0c4a02b401182ff1a820d2c0b4836308ae440a011ca6d08da0212002c017003600140114013805600a40098023819a444405b40138056006c002c07521e2018a001c01b0136358c0168013002e01dc00180a300e23f0411993b90009000e03b80030136004c00d80d7005d004e00a801b004600c4001c0150026026c00d8d63000601f2018c33b016500b6036801a804700cc0168031004601da019c09b0036358c00140318036026c019802e805b026c00d8033079a033200dc01b0112002403b805f24ee023a00dc01b001e000a00dc0f50a22023c03b801b04c10026004800280530014119809c801b294c00a800c804708b47e080390631002600a8009000e0222004c00f0026017c06d812e800701dc0118007001204f401d802b0006) (ReplayFast.packedGroup 4 0x1c03b881701b6041c032807701b64b240098037244e43242d0802d104207546df40038fde000600a80070002000c06b8a2102424f74002836300b2409400380130002035c510803d0196048402680270d461a9402f800f020a05dc3d08b03046625341c98abf004a2c4420f80991ee1001600380030002035c01e80131e8a0022001c9e7000e002c002807b00da048400093dd06c6004c4e684df0196048402680270d461a9402f800f02ee1e842b580110a8e134400183ff0192277c03085db01bd003e1ae805125b1002e009800a800b001401481210002032c009804d004e00740348055093601cc0078ead05b2396a007c0471399001600380010026001403a89b6800b009c00989cd009a00040658005114200bc0eb80671c490016003812127b900060098007009200544e6800100f6137c031800f0076048401b81070009003e00a89cd00f6137c4f3801506c601b4098800b139a03e423689a70bfa020c8a983c90f3d002e4e681d7005d0006003800b000204840248015139a018c00790bd136d003e01180388017001c0908001003a012400a89cd020e003c26f803b000b01346dd4001809a0054035804900fa018c00380150242009c351869b001600046d580708003001c021801502420aac03992fd000a000409691d68017))) (q (ReplayFast.packedGroup 3 0x1fba002c0010061000e0008015102e00240198003005608cc812802c8007000400480050006005440b802d001620cc864801f1f81002e003800a8013002400280030002005440b800d10660174171400d800e0024005c003000a151400a85fd010e004c34c8035008a002c0d981b50052014c470801b0046173422e400b800e17f4043854500b6003401040098002005440b8803137621ca002c013002a000440b8003000a21cc426800710b60ef4004926d10f1002641680092456200a004c03f07fe201c026810d004e1a9434d86a300f2197c331848d103e0104524806f01020b1a002c0011105000e00080150006) (q (ReplayFast.packedGroup 1 0xc00280090536216c40b859d105a475c8a082fd077621e443f8e2b24ba43b406e80d108f205448124009902e20b4003880310b6015c9208833027a) (ReplayFast.packedGroup 0 0x13c00b80130002220c0038001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36555 : (runProg 6 (evenMask 217) (s36555,get4 s36555 0) p36555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h100 h104 h107 h116 h117 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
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
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36555 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z805,(R Z5440 u91 91),Z805,Z805⟩,⟨Z1803,Z6184,Z1803,Z1803⟩,⟨Z2825,Z7289,Z2825,Z2825⟩⟩,⟨⟨Z290,Z4901,Z290,Z290⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5604 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6412 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7738 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z486,(R Z5051 u117 117),Z486,Z486⟩,⟨(R u57 Z1248 57),Z5777,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2278 107),Z6644,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3470⟩,⟨⟨Z641,(R Z5324 u91 91),Z641,Z641⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5976,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2505 u104 104),(R Z6922 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z4054⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4806 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z6244,Z1888,Z1888⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z7451 u28 28) u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z361 71),Z4946,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1082,(R Z5639 u117 117),Z1082,Z1082⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6468,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3200 126),Z7775,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z546,(R Z5214 u91 91),Z546,Z546⟩,⟨(R Z1336 u94 94),(R Z5824 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2326,Z6731,Z2326,Z2326⟩,Z3642⟩,⟨⟨Z679,Z5368,Z679,Z679⟩,⟨Z1659,(R Z6012 u104 104),Z1659,Z1659⟩,⟨Z2576,(R Z7027 u104 104),Z2576,Z2576⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4852,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z895,(R (R Z5499 u91 91) u117 117),Z895,Z895⟩,⟨Z1937,Z6308,Z1937,Z1937⟩,⟨(R u57 Z2946 57),Z7538,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4977,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1124 u94 94),Z5729,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 Z2225 107),(R Z6516 u104 104),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3319,(R Z7849 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z577,(R (R Z5267 u63 63) u127 127),Z577,Z577⟩,⟨(R u84 Z1440 84),(R Z5843 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2391 126),Z6789,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3725⟩,⟨⟨(R u71 Z742 71),(R (R Z5396 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1734 u36 36),Z6056,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2630,(R Z7085 u28 28),Z2630,Z2630⟩,(R Z4634 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4883,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R Z5550 u63 63) u127 127),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u71 Z2016 71),Z6360,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2962 121),(R Z7643 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z464,(R Z5032 u117 117),Z464,Z464⟩,⟨(R u23 Z1191 23),(R Z5748 u117 117),(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨Z2258,(R (R Z6562 u28 28) u116 116),Z2258,Z2258⟩,Z3380⟩,⟨⟨Z595,Z5305,Z595,Z595⟩,⟨(R Z1498 u94 94),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2459,Z6885,Z2459,Z2459⟩,Z3854⟩,⟨⟨Z785,(R Z5413 u117 117),Z785,Z785⟩,⟨Z1755,Z6124,Z1755,Z1755⟩,⟨Z2677,Z7188,Z2677,Z2677⟩,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4791,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z809,(R Z5459 u91 91),Z809,Z809⟩,⟨(R u100 Z1848 100),(R Z6194 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u23 Z2838 23),(R Z7354 u28 28),(R u23 Z2838 23),(R u23 Z2838 23)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4922 u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u23 Z1025 23),Z5612,(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6428,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3104,(R (R Z7743 u28 28) u104 104),Z3104,Z3104⟩⟩,⟨⟨Z490,(R (R Z5055 u63 63) u127 127),Z490,Z490⟩,⟨(R u121 Z1271 121),Z5781,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z2283 100),Z6672,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3488⟩,⟨⟨(R Z649 u69 69),Z5334,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1639,Z5986,Z1639,Z1639⟩,⟨(R u57 Z2512 57),Z6937,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4810 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5487 u63 63) u91 91) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z6256 u28 28),Z1899,Z1899⟩,⟨Z2908,(R Z7459 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4951 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5643 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2180,Z6484,Z2180,Z2180⟩,⟨(R u126 Z3205 126),(R Z7788 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z551,(R (R Z5218 u91 91) u117 117),Z551,Z551⟩,⟨(R Z1340 u94 94),(R (R Z5831 u63 63) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2339,Z6744,Z2339,Z2339⟩,Z3649⟩,⟨⟨Z689,Z5374,Z689,Z689⟩,⟨(R u1 Z1674 1),(R Z6024 u116 116),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7044,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4856,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z902 84),(R (R Z5504 u91 91) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6318,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2950 121),(R Z7589 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z436,(R (R Z4990 u63 63) u127 127),Z436,Z436⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5734 u117 117),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u107 Z2233 107),Z6530,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3326⟩,⟨⟨Z583,Z5274,Z583,Z583⟩,⟨Z1461,(R Z5847 u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),(R Z6808 u28 28),(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,Z3750⟩,⟨⟨(R u71 Z749 71),Z5400,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1739 100),(R Z6064 u28 28),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2657,(R Z7130 u28 28),Z2657,Z2657⟩,Z4682⟩⟩,⟨⟨⟨Z247,Z4887,Z247,Z247⟩,⟨(R u84 Z998 84),Z5567,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2022 71),Z6374,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7653,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z472,Z5039,Z472,Z472⟩,⟨(R u84 Z1220 84),(R (R Z5752 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2266 u36 36) u43 43),Z6580,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3420⟩,⟨⟨Z599,(R (R (R Z5309 u63 63) u117 117) u127 127),Z599,Z599⟩,⟨(R u23 Z1558 23),(R Z5863 u117 117),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6889,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3982⟩,⟨⟨Z791,(R (R Z5417 u63 63) u127 127),Z791,Z791⟩,⟨Z1763,Z6134,Z1763,Z1763⟩,⟨Z2735,Z7198,Z2735,Z2735⟩,(R Z4747 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4795 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6202,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z7413 u28 28),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R Z298 u69 69),Z4931,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5616 u63 63) u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2128 121),Z6440,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3120,(R (R Z7754 u28 28) u104 104),Z3120,Z3120⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5200,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1296,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1296,Z1296⟩,⟨(R u100 Z2288 100),(R (R Z6682 u104 104) u116 116),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3505⟩,⟨⟨Z653,Z5344,Z653,Z653⟩,⟨Z1649,Z5994,Z1649,Z1649⟩,⟨(R u121 Z2535 121),Z6978,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z881,(R Z5491 u91 91),Z881,Z881⟩,⟨(R (R Z1920 u69 69) u117 117),Z6272,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R Z7481 u104 104) u116 116),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4956 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1106,(R Z5648 u117 117),Z1106,Z1106⟩,⟨Z2187,(R Z6496 u28 28),Z2187,Z2187⟩,⟨(R u126 Z3302 126),(R Z7809 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z559,Z5227,Z559,Z559⟩,⟨(R u84 Z1431 84),Z5835,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2346,Z6755,Z2346,Z2346⟩,Z3670⟩,⟨⟨(R Z701 u94 94),(R Z5378 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1695 65),Z6036,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2608 u116 116),Z7069,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1968,Z6340,Z1968,Z1968⟩,⟨(R u121 Z2954 121),(R Z7593 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z450,(R (R Z5011 u63 63) u127 127),Z450,Z450⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5739 u117 117),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u107 Z2237 107),(R Z6538 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3353⟩,⟨⟨Z587,(R (R Z5291 u63 63) u127 127),Z587,Z587⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5851 u63 63) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2429,(R (R Z6846 u28 28) u116 116),Z2429,Z2429⟩,Z3756⟩,⟨⟨Z770,(R Z5404 u117 117),Z770,Z770⟩,⟨Z1744,(R Z6094 u116 116),Z1744,Z1744⟩,⟨(R Z2661 u116 116),(R Z7134 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4702⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z4892,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u84 Z1004 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),(R Z6394 u116 116),(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,⟨(R u57 Z3020 57),(R Z7693 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z478,(R Z5043 u117 117),Z478,Z478⟩,⟨(R u84 Z1225 84),Z5768,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6596 u116 116),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3428⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5314 u91 91),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R Z5868 u63 63) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2487,Z6893,Z2487,Z2487⟩,Z4010⟩,⟨⟨Z797,(R Z5425 u91 91),Z797,Z797⟩,⟨(R (R (R (R Z1790 u3 3) u36 36) u39 39) u43 43),(R Z6150 u104 104),(R (R (R (R Z1790 u3 3) u36 36) u39 39) u43 43),(R (R (R (R Z1790 u3 3) u36 36) u39 39) u43 43)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7217 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4800 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z5468 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6226 u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2884,(R Z7444 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4936 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5632,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2151,Z6450,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7764 u28 28) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u107 Z523 107),Z5206,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5817,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6702 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3633⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5350,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1654 u94 94),Z6004,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2548 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),(R (R Z5495 u91 91) u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1924,Z6298,Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z7491 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4962 u91 91) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1114,Z5712,Z1114,Z1114⟩,⟨(R u107 Z2221 107),Z6506,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3306 126),(R Z7842 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z573,Z5245,Z573,Z573⟩,⟨Z1436,(R Z5839 u117 117),Z1436,Z1436⟩,⟨(R u126 Z2384 126),Z6779,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3692⟩,⟨⟨(R u71 Z733 71),Z5390,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,Z6046,Z1706,Z1706⟩,⟨Z2613,(R Z7077 u104 104),Z2613,Z2613⟩,Z4570⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),Z4866,(R (R (R Z163 u3 3) u8 8) u36 36),(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨Z910,(R (R Z5541 u63 63) u127 127),Z910,Z910⟩,⟨(R Z1973 u104 104),Z6352,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2958 121),Z7597,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z457,(R Z5017 u117 117),Z457,Z457⟩,⟨(R u23 (R u7 Z1148 7) 23),Z5744,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u107 Z2241 107),(R (R Z6550 u28 28) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3372⟩,⟨⟨Z591,Z5298,Z591,Z591⟩,⟨Z1490,Z5855,Z1490,Z1490⟩,⟨(R u107 Z2438 107),(R Z6879 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3795⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z5408 u117 117),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R u100 Z1751 100),Z6114,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2665,(R Z7147 u104 104),Z2665,Z2665⟩,Z4722⟩⟩,⟨⟨⟨Z286,(R (R Z4897 u63 63) u127 127),Z286,Z286⟩,⟨(R u84 Z1013 84),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2091 57),Z6404,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7729,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z482,(R Z5047 u117 117),Z482,Z482⟩,⟨(R Z1232 u87 87),(R (R Z5773 u63 63) u127 127),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u107 Z2274 107),(R Z6622 u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3445⟩,⟨⟨Z632,(R Z5320 u91 91),Z632,Z632⟩,⟨Z1606,(R (R Z5872 u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2501 u104 104),Z6897,(R Z2501 u104 104),(R Z2501 u104 104)⟩,(R Z4034 u117 117)⟩,⟨⟨Z801,(R Z5433 u91 91),Z801,Z801⟩,⟨(R u100 Z1794 100),(R Z6164 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2815 126),(R Z7253 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4783 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z806,(R (R (R Z5442 u63 63) u91 91) u127 127),Z806,Z806⟩,⟨(R u107 Z1805 107),Z6188,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2826,(R Z7297 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z291,(R (R Z4902 u63 63) u127 127),Z291,Z291⟩,⟨(R (R u84 Z1021 84) u116 116),Z5606,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2115 121),Z6416,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7739 u28 28) u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z487,(R Z5052 u117 117),Z487,Z487⟩,⟨(R u57 Z1253 57),(R (R Z5778 u63 63) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u100 Z2279 100),(R Z6646 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3471⟩,⟨⟨Z644,(R Z5325 u91 91),Z644,Z644⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5978,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2506 u104 104),Z6923,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z4058⟩⟩,⟨⟨⟨Z35,(R Z4807 u91 91),Z35,Z35⟩,⟨(R u65 Z851 65),(R Z5483 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6248,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7456 u104 104),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4948 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1088,Z5640,Z1088,Z1088⟩,⟨Z2171,Z6472,Z2171,Z2171⟩,⟨(R u126 Z3201 126),Z7776,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z547,(R Z5215 u91 91),Z547,Z547⟩,⟨(R Z1337 u94 94),Z5825,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2330,Z6733,Z2330,Z2330⟩,Z3644⟩,⟨⟨Z680,(R Z5369 u117 117),Z680,Z680⟩,⟨(R u1 Z1663 1),Z6014,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7036 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4326 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4853,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,(R Z5500 u91 91),Z897,Z897⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6312 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),(R Z7568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4978 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1126 u94 94),Z5730,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2226 107),Z6518,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3321,(R Z7851 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z578,Z5270,Z578,Z578⟩,⟨(R Z1443 u91 91),Z5844,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u126 Z2393 126),(R Z6791 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3727⟩,⟨⟨(R u71 Z745 71),Z5397,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1735 u36 36),Z6058,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2632,(R Z7097 u28 28),Z2632,Z2632⟩,(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4884,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z947 84),(R Z5562 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2018 71),(R Z6362 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2963 121),(R Z7648 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z467,Z5036,Z467,Z467⟩,⟨Z1197,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1197,Z1197⟩,⟨Z2261,(R Z6566 u28 28),Z2261,Z2261⟩,Z3412⟩,⟨⟨Z596,(R (R Z5306 u63 63) u127 127),Z596,Z596⟩,⟨Z1553,Z5860,Z1553,Z1553⟩,⟨Z2461,Z6886,Z2461,Z2461⟩,Z3866⟩,⟨⟨Z787,(R (R (R Z5414 u63 63) u117 117) u127 127),Z787,Z787⟩,⟨Z1756,Z6126,Z1756,Z1756⟩,⟨(R (R Z2689 u20 20) u36 36),Z7189,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4744⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4792,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z810,(R (R Z5460 u91 91) u117 117),Z810,Z810⟩,⟨(R u100 Z1853 100),(R Z6196 u28 28),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2857,(R (R Z7360 u28 28) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R Z295 u69 69),Z4926,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u23 Z1027 23),(R Z5613 u117 117),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6430 u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3116,(R Z7745 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z491,(R (R Z5056 u63 63) u127 127),Z491,Z491⟩,⟨(R u121 Z1279 121),(R (R Z5782 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2284,(R Z6674 u104 104),Z2284,Z2284⟩,Z3489⟩,⟨⟨(R Z650 u69 69),(R Z5336 u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1640,Z5988,Z1640,Z1640⟩,⟨(R u57 Z2516 57),(R Z6957 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4811 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R Z5488 u91 91),Z859,Z859⟩,⟨Z1902,Z6258,Z1902,Z1902⟩,⟨Z2913,(R Z7463 u104 104),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z368 71),(R Z4952 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5644,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2183,(R Z6486 u116 116),Z2183,Z2183⟩,⟨(R u126 Z3207 126),Z7791,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z553,(R Z5219 u91 91),Z553,Z553⟩,⟨Z1358,(R Z5832 u117 117),Z1358,Z1358⟩,⟨Z2342,Z6749,Z2342,Z2342⟩,Z3651⟩,⟨⟨Z691,Z5375,Z691,Z691⟩,⟨(R u65 Z1689 65),Z6028,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z7049,Z2596,Z2596⟩,(R Z4358 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4857,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z903 84),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1957,(R Z6330 u104 104),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7590 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,Z5006,Z440,Z440⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5736,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u107 Z2234 107),Z6532,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3327⟩,⟨⟨Z584,Z5275,Z584,Z584⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5848 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2425 u15 15) u39 39) u63 63),(R Z6839 u28 28),(R (R (R Z2425 u15 15) u39 39) u63 63),(R (R (R Z2425 u15 15) u39 39) u63 63)⟩,Z3752⟩,⟨⟨(R u71 Z751 71),Z5401,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1740 100),Z6068,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2658,(R Z7131 u28 28),Z2658,Z2658⟩,Z4686⟩⟩,⟨⟨⟨Z267,(R (R Z4888 u63 63) u127 127),Z267,Z267⟩,⟨(R u84 Z999 84),Z5569,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2023 71),(R Z6382 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7656,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z473,Z5040,Z473,Z473⟩,⟨(R u84 Z1221 84),Z5763,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6584 u104 104),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3422⟩,⟨⟨Z609,Z5310,Z609,Z609⟩,⟨(R u23 Z1564 23),(R Z5864 u117 117),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6890,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3986⟩,⟨⟨Z794,(R Z5418 u91 91),Z794,Z794⟩,⟨Z1765,Z6136,Z1765,Z1765⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7200 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4796,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R Z5465 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6212,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7419,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4933 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5628 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2136,(R Z6442 u116 116),Z2136,Z2136⟩,⟨(R Z3121 u116 116),(R (R Z7757 u28 28) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),Z5201,(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5786,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2295,(R Z6686 u104 104),Z2295,Z2295⟩,Z3550⟩,⟨⟨Z654,Z5346,Z654,Z654⟩,⟨Z1650,Z5996,Z1650,Z1650⟩,⟨(R u121 Z2541 121),(R Z6992 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4825 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,(R Z5492 u91 91),Z882,Z882⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6286 u116 116),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R Z2928 u104 104),(R Z7484 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4959 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1108,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1108,Z1108⟩,⟨Z2188,Z6498,Z2188,Z2188⟩,⟨(R u126 Z3303 126),Z7812,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z561,Z5233,Z561,Z561⟩,⟨Z1432,(R (R Z5836 u63 63) u127 127),Z1432,Z1432⟩,⟨(R u126 Z2377 126),Z6760,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3689⟩,⟨⟨(R Z702 u94 94),Z5379,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1698 65),Z6038,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u116 116),Z7071,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4546⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,(R Z5517 u117 117),Z907,Z907⟩,⟨Z1969,(R Z6342 u116 116),Z1969,Z1969⟩,⟨(R u121 Z2955 121),(R Z7594 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z452,Z5014,Z452,Z452⟩,⟨(R u23 (R u7 Z1143 7) 23),Z5740,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u107 Z2238 107),(R Z6542 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3355⟩,⟨⟨Z588,(R Z5294 u117 117),Z588,Z588⟩,⟨Z1484,(R (R Z5852 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2431,(R Z6847 u28 28),Z2431,Z2431⟩,Z3757⟩,⟨⟨Z771,Z5405,Z771,Z771⟩,⟨Z1746,Z6100,Z1746,Z1746⟩,⟨(R Z2662 u116 116),(R (R Z7135 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),(R (R Z4893 u63 63) u127 127),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u84 Z1007 84),(R (R Z5580 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u39 39),(R Z6396 u116 116),(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R (R Z2055 u8 8) u36 36) u39 39)⟩,⟨(R u57 Z3022 57),Z7701,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z479,Z5044,Z479,Z479⟩,⟨(R u84 Z1226 84),Z5769,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2271 107),Z6600,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3430⟩,⟨⟨Z628,(R Z5316 u91 91),Z628,Z628⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5869 u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2490,Z6894,Z2490,Z2490⟩,Z4022⟩,⟨⟨Z798,(R Z5428 u91 91),Z798,Z798⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z6154,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R u126 Z2809 126),(R Z7238 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4769 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4802 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z5469 u91 91) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6232,Z1871,Z1871⟩,⟨Z2885,(R Z7445 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z329 71),(R Z4937 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,Z5633,Z1076,Z1076⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6452,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3195 126),(R Z7765 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z5207 u63 63) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1316,(R Z5819 u117 117),Z1316,Z1316⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6708,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3635⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5351 u63 63) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1655 u94 94),Z6006,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2556 u117 117),(R (R Z6999 u28 28) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4836,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),(R Z5496 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1925,Z6300,Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z7492,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4963 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1118,(R Z5713 u117 117),Z1118,Z1118⟩,⟨(R u107 Z2222 107),Z6508,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z3315 u127 127),(R (R Z7844 u104 104) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z574,(R (R Z5246 u63 63) u127 127),Z574,Z574⟩,⟨(R u84 Z1437 84),Z5840,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2386 126),Z6780,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3694⟩,⟨⟨(R u71 Z736 71),Z5391,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z6048,Z1712,Z1712⟩,⟨Z2619,Z7078,Z2619,Z2619⟩,(R Z4574 u117 117)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R (R Z4867 u63 63) u127 127),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36)⟩,⟨Z915,Z5546,Z915,Z915⟩,⟨(R Z1974 u104 104),Z6354,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2959 121),Z7601,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z459,Z5018,Z459,Z459⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5745,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2242,(R (R Z6552 u28 28) u104 104),Z2242,Z2242⟩,Z3373⟩,⟨⟨Z592,(R Z5299 u117 117),Z592,Z592⟩,⟨(R Z1495 u94 94),(R (R Z5856 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u107 Z2440 107),Z6880,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3799⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z5409,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R u100 Z1752 100),Z6116,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2667,(R Z7158 u104 104),Z2667,Z2667⟩,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,(R Z4898 u117 117),Z287,Z287⟩,⟨(R u84 Z1017 84),Z5584,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2100 57),Z6406,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7735 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z483,Z5048,Z483,Z483⟩,⟨Z1235,Z5774,Z1235,Z1235⟩,⟨(R u107 Z2275 107),Z6632,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3446⟩,⟨⟨Z635,(R Z5321 u91 91),Z635,Z635⟩,⟨Z1614,Z5958,Z1614,Z1614⟩,⟨(R Z2502 u104 104),Z6898,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z4038⟩,⟨⟨Z802,(R Z5436 u91 91),Z802,Z802⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6172,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R u126 Z2816 126),(R (R Z7255 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4784 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z807,(R Z5454 u91 91),Z807,Z807⟩,⟨(R u107 Z1808 107),Z6190,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u23 Z2829 23),Z7298,(R u23 Z2829 23),(R u23 Z2829 23)⟩⟩,⟨⟨Z292,(R (R Z4903 u63 63) u127 127),Z292,Z292⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5607 u63 63) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 Z2117 121),Z6420,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7740 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z488,(R (R (R Z5053 u63 63) u117 117) u127 127),Z488,Z488⟩,⟨(R u121 Z1268 121),(R Z5779 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2281,(R Z6654 u104 104),Z2281,Z2281⟩,Z3472⟩,⟨⟨(R Z646 u69 69),(R (R (R Z5326 u63 63) u91 91) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1637,Z5980,Z1637,Z1637⟩,⟨Z2507,(R Z6927 u104 104),Z2507,Z2507⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4808 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R (R Z5484 u91 91) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6250,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7457,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z363 71),Z4949,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5641,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2175,(R Z6474 u104 104),Z2175,Z2175⟩,⟨(R u126 Z3202 126),Z7783,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z548,(R Z5216 u91 91),Z548,Z548⟩,⟨Z1338,(R (R Z5827 u63 63) u127 127),Z1338,Z1338⟩,⟨Z2334,(R Z6738 u28 28),Z2334,Z2334⟩,Z3645⟩,⟨⟨Z683,Z5371,Z683,Z683⟩,⟨(R u1 Z1666 1),Z6020,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7038,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,(R (R (R Z5502 u63 63) u91 91) u127 127),Z899,Z899⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6314,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7578 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z430 65),Z4985,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1127 u94 94),(R (R Z5731 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2228 107),Z6524,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3322⟩,⟨⟨Z581,Z5272,Z581,Z581⟩,⟨Z1447,Z5845,Z1447,Z1447⟩,⟨(R u126 Z2394 126),Z6792,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3729⟩,⟨⟨(R u71 Z746 71),Z5398,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1736 u36 36),Z6060,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2652,(R Z7118 u28 28),Z2652,Z2652⟩,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4885 u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R Z969 u87 87) u91 91),Z5564,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u71 Z2019 71),(R Z6364 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2964 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z469,Z5037,Z469,Z469⟩,⟨(R (R Z1208 u8 8) u20 20),Z5750,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R (R Z2263 u36 36) u43 43),(R Z6568 u28 28),(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,Z3413⟩,⟨⟨Z597,(R Z5307 u117 117),Z597,Z597⟩,⟨Z1554,(R (R Z5861 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2463,Z6887,Z2463,Z2463⟩,Z3868⟩,⟨⟨Z788,Z5415,Z788,Z788⟩,⟨Z1757,(R Z6130 u28 28),Z1757,Z1757⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7192 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R Z5461 u91 91),Z811,Z811⟩,⟨(R u100 Z1859 100),Z6198,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7401 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R Z296 u69 69),Z4927,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1032,Z5614,Z1032,Z1032⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6432 u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3118 u116 116),(R (R Z7746 u28 28) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z492,(R Z5193 u91 91),Z492,Z492⟩,⟨(R u121 Z1280 121),(R Z5783 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2285 100),(R Z6678 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3491⟩,⟨⟨(R Z651 u69 69),Z5338,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1641,(R Z5990 u28 28),Z1641,Z1641⟩,⟨(R u57 Z2518 57),(R Z6961 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4214⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4812 u63 63) u91 91) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R Z5489 u91 91),Z864,Z864⟩,⟨Z1908,Z6260,Z1908,Z1908⟩,⟨(R (R Z2925 u104 104) u116 116),Z7464,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4953 u91 91),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1103,(R (R Z5646 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2185,Z6492,Z2185,Z2185⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7793,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z555,(R Z5220 u91 91),Z555,Z555⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5833 u117 117),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2344,Z6750,Z2344,Z2344⟩,Z3661⟩,⟨⟨Z693,Z5376,Z693,Z693⟩,⟨(R u65 Z1692 65),Z6030,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,(R Z7058 u28 28),Z2605,Z2605⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4858 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),(R Z5506 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1959,Z6334,Z1959,Z1959⟩,⟨(R u121 Z2952 121),(R Z7591 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z443,(R Z5008 u117 117),Z443,Z443⟩,⟨(R u23 (R u7 Z1137 7) 23),(R (R Z5737 u63 63) u127 127),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u107 Z2235 107),(R Z6534 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3351⟩,⟨⟨Z585,(R (R Z5276 u63 63) u127 127),Z585,Z585⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2426 u15 15) u39 39) u43 43) u63 63),(R (R Z6843 u28 28) u104 104),(R (R (R (R Z2426 u15 15) u39 39) u43 43) u63 63),(R (R (R (R Z2426 u15 15) u39 39) u43 43) u63 63)⟩,Z3753⟩,⟨⟨Z754,(R (R Z5402 u63 63) u127 127),Z754,Z754⟩,⟨(R u100 Z1741 100),(R Z6082 u104 104),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2659,(R (R Z7132 u28 28) u104 104),Z2659,Z2659⟩,(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4889,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u84 Z1001 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2044,Z6386,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7659,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z476,(R (R Z5041 u63 63) u127 127),Z476,Z476⟩,⟨Z1223,(R Z5764 u117 117),Z1223,Z1223⟩,⟨(R Z2268 u36 36),Z6586,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3425⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5311 u63 63) u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1582,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1582,Z1582⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6891 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R Z3990 u91 91)⟩,⟨⟨Z795,(R Z5421 u91 91),Z795,Z795⟩,⟨(R (R (R (R Z1787 u3 3) u36 36) u39 39) u43 43),Z6138,(R (R (R (R Z1787 u3 3) u36 36) u39 39) u43 43),(R (R (R (R Z1787 u3 3) u36 36) u39 39) u43 43)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7201,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z827 1),(R Z5466 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z6216 u104 104),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7435,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4934,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5630,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2140,Z6446,Z2140,Z2140⟩,⟨(R Z3123 u116 116),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),Z5202,(R (R (R Z518 u3 3) u15 15) u43 43),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5787 u63 63) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2310,Z6690,Z2310,Z2310⟩,Z3613⟩,⟨⟨Z657,Z5347,Z657,Z657⟩,⟨Z1652,Z5998,Z1652,Z1652⟩,⟨(R u121 Z2542 121),(R Z6993 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5493 u63 63) u91 91) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6292,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7485,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4960 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1109,(R (R Z5652 u63 63) u127 127),Z1109,Z1109⟩,⟨(R u107 Z2217 107),Z6500,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 Z3304 126),(R Z7817 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z564,(R (R Z5234 u63 63) u127 127),Z564,Z564⟩,⟨(R u84 Z1434 84),(R (R Z5837 u63 63) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2380 126),(R Z6762 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3690⟩,⟨⟨(R Z703 u94 94),Z5380,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),Z6040,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,(R Z7072 u28 28),Z2611,Z2611⟩,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4864 u117 117),Z141,Z141⟩,⟨Z908,(R (R Z5520 u63 63) u127 127),Z908,Z908⟩,⟨(R Z1971 u104 104),Z6348,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2956 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z453,Z5015,Z453,Z453⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5741,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u107 Z2239 107),(R Z6544 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3357⟩,⟨⟨Z589,Z5296,Z589,Z589⟩,⟨Z1485,(R Z5853 u117 117),Z1485,Z1485⟩,⟨(R u107 Z2432 107),Z6852,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3793⟩,⟨⟨Z774,Z5406,Z774,Z774⟩,⟨(R u100 Z1749 100),Z6108,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2663 u116 116),Z7141,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4714 u117 117)⟩⟩,⟨⟨⟨Z284,Z4895,Z284,Z284⟩,⟨(R u84 Z1008 84),(R Z5581 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2083,Z6398,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z7723 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z480,Z5045,Z480,Z480⟩,⟨(R u84 Z1227 84),(R Z5770 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2272 107),(R Z6610 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3441⟩,⟨⟨Z629,(R Z5317 u91 91),Z629,Z629⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨Z2493,Z6895,Z2493,Z2493⟩,Z4026⟩,⟨⟨Z799,(R Z5429 u91 91),Z799,Z799⟩,⟨(R u100 Z1792 100),Z6158,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 Z2812 126),(R Z7248 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4803 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z5470 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1877,Z6234,Z1877,Z1877⟩,⟨Z2888,(R Z7447 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z331 71),Z4939,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,Z5636,Z1077,Z1077⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6456 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3197 126),(R (R Z7768 u28 28) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u107 Z532 107),(R Z5211 u91 91),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1322,(R (R Z5822 u63 63) u127 127),Z1322,Z1322⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6710 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3637⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5366,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1656 u94 94),Z6008,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2560,Z7002,Z2560,Z2560⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4837 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),(R Z5497 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1928,Z6304,Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z7522 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4964 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1121,Z5714,Z1121,Z1121⟩,⟨(R u107 Z2223 107),Z6510,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3317,(R Z7845 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z575,(R Z5264 u117 117),Z575,Z575⟩,⟨(R u84 Z1438 84),Z5841,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2388 126),(R Z6783 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3696⟩,⟨⟨(R u71 Z739 71),(R Z5393 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,Z6052,Z1729,Z1729⟩,⟨Z2620,Z7079,Z2620,Z2620⟩,Z4582⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R Z4879 u117 117),(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨Z917,Z5548,Z917,Z917⟩,⟨Z1975,Z6356,Z1975,Z1975⟩,⟨(R u121 Z2960 121),(R Z7603 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z460,Z5019,Z460,Z460⟩,⟨Z1182,(R (R Z5746 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2254,(R Z6554 u28 28),Z2254,Z2254⟩,Z3375⟩,⟨⟨Z593,Z5301,Z593,Z593⟩,⟨(R Z1496 u94 94),(R Z5857 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2451 u127 127),(R Z6883 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3800⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z5410,(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R u100 Z1753 100),Z6118,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2668,(R Z7164 u104 104),Z2668,Z2668⟩,Z4734⟩⟩,⟨⟨⟨Z288,(R Z4899 u117 117),Z288,Z288⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5585 u63 63) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u57 Z2102 57),Z6408,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3071,(R (R Z7736 u28 28) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z484,Z5049,Z484,Z484⟩,⟨(R u57 Z1239 57),(R Z5775 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 (R u100 Z2276 100) 107),(R Z6634 u104 104),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3449⟩,⟨⟨Z637,(R Z5322 u91 91),Z637,Z637⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5968,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2503,(R Z6899 u116 116),Z2503,Z2503⟩,Z4042⟩,⟨⟨Z803,(R Z5437 u91 91),Z803,Z803⟩,⟨(R u100 Z1797 100),Z6180,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2818 126),Z7261,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4780 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4788,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z808,(R Z5458 u91 91),Z808,Z808⟩,⟨(R u100 Z1846 100),Z6192,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u23 Z2832 23),(R Z7322 u28 28),(R u23 Z2832 23),(R u23 Z2832 23)⟩⟩,⟨⟨Z293,Z4921,Z293,Z293⟩,⟨Z1023,Z5611,Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z6424,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7742 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z489,Z5054,Z489,Z489⟩,⟨(R u121 Z1270 121),Z5780,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2282 100),(R Z6666 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3475⟩,⟨⟨(R Z647 u69 69),Z5327,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1638,Z5984,Z1638,Z1638⟩,⟨(R u57 Z2509 57),(R Z6936 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4809 u91 91) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z5486 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,Z6252,Z1898,Z1898⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7458,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z365 71),Z4950,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5642 u63 63) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2177,(R Z6476 u104 104),Z2177,Z2177⟩,⟨(R u126 Z3204 126),(R Z7787 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z550,(R Z5217 u91 91),Z550,Z550⟩,⟨(R Z1339 u94 94),Z5829,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2336,Z6739,Z2336,Z2336⟩,Z3647⟩,⟨⟨Z685,(R (R Z5372 u63 63) u127 127),Z685,Z685⟩,⟨(R u1 Z1672 1),(R Z6022 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7043 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4855 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),(R (R Z5503 u91 91) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6316,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2949 121),(R Z7588 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4989,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1128 u94 94),Z5732,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2232 107),(R Z6526 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3323⟩,⟨⟨Z582,(R Z5273 u117 117),Z582,Z582⟩,⟨Z1458,(R (R Z5846 u63 63) u127 127),Z1458,Z1458⟩,⟨Z2401,Z6802,Z2401,Z2401⟩,Z3732⟩,⟨⟨(R u71 Z748 71),(R Z5399 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1738 u36 36),(R Z6062 u28 28),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2655,(R Z7128 u28 28),Z2655,Z2655⟩,Z4674⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4886,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z997 84),(R (R Z5565 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2021 71),Z6368,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7652,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z470,(R Z5038 u117 117),Z470,Z470⟩,⟨(R u84 Z1219 84),(R (R Z5751 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6576,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3415⟩,⟨⟨Z598,(R Z5308 u117 117),Z598,Z598⟩,⟨(R u23 Z1555 23),(R (R Z5862 u63 63) u127 127),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2472,Z6888,Z2472,Z2472⟩,Z3974⟩,⟨⟨Z790,(R (R Z5416 u63 63) u127 127),Z790,Z790⟩,⟨Z1758,(R Z6132 u28 28),Z1758,Z1758⟩,⟨(R (R Z2692 u20 20) u36 36),Z7193,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z5462 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6200,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R (R Z2874 u87 87) u117 117),Z7407,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R Z297 u69 69),Z4930,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1054,Z5615,Z1054,Z1054⟩,⟨(R u121 Z2126 121),Z6434,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3119 u116 116),(R Z7753 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z493,Z5198,Z493,Z493⟩,⟨Z1288,(R Z5784 u117 117),Z1288,Z1288⟩,⟨(R u100 Z2286 100),(R Z6680 u104 104),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3503⟩,⟨⟨Z652,(R (R Z5339 u63 63) u127 127),Z652,Z652⟩,⟨Z1642,(R Z5992 u28 28),Z1642,Z1642⟩,⟨(R u57 Z2524 57),Z6976,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z869,(R (R Z5490 u91 91) u117 117),Z869,Z869⟩,⟨(R Z1919 u69 69),Z6268,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2926 u116 116),Z7465,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z387,(R Z4955 u91 91),Z387,Z387⟩,⟨Z1105,(R Z5647 u117 117),Z1105,Z1105⟩,⟨Z2186,(R Z6494 u28 28),Z2186,Z2186⟩,⟨(R u126 Z3301 126),(R Z7796 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z557,(R (R (R Z5221 u63 63) u91 91) u127 127),Z557,Z557⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2345,(R Z6754 u28 28),Z2345,Z2345⟩,Z3663⟩,⟨⟨(R Z699 u94 94),Z5377,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1694 65),Z6032,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u116 116),Z7059,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4414⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1960,Z6338,Z1960,Z1960⟩,⟨(R u121 Z2953 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z446,Z5010,Z446,Z446⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5738,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u107 Z2236 107),(R Z6536 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3352⟩,⟨⟨Z586,Z5290,Z586,Z586⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5850,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2428 107),(R Z6844 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3754⟩,⟨⟨Z758,Z5403,Z758,Z758⟩,⟨Z1743,Z6092,Z1743,Z1743⟩,⟨(R Z2660 u116 116),(R Z7133 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4698⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z4891,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u84 Z1002 84),Z5575,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),Z6392,(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,⟨Z3018,(R Z7687 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z477,Z5042,Z477,Z477⟩,⟨Z1224,(R (R Z5767 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u107 Z2269 107),Z6592,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3427⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5312 u63 63) u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R Z5867 u63 63) u127 127),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6892,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4006⟩,⟨⟨Z796,(R Z5424 u91 91),Z796,Z796⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z6142,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7211,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R (R Z4750 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4798 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z833 u145 145),(R Z5467 u91 91),(R Z833 u145 145),(R Z833 u145 145)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6224,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2878,Z7440,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),Z4935,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5631 u63 63) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2145,Z6448,Z2145,Z2145⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7762 u28 28) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R Z5204 u117 117),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5788 u63 63) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2313,(R Z6694 u116 116),Z2313,Z2313⟩,Z3632⟩,⟨⟨Z663,Z5349,Z663,Z663⟩,⟨(R Z1653 u94 94),Z6002,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2547 121),(R Z6995 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4834 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),(R Z5494 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6296,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7486 u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4961 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1112,Z5710,Z1112,Z1112⟩,⟨(R u107 Z2220 107),Z6502,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3305 126),(R Z7832 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z5243 u117 117),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u84 Z1435 84),Z5838,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2382 126),Z6763,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3691⟩,⟨⟨(R Z704 u94 94),(R (R Z5381 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1704 65),Z6042,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),Z7073,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4562⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4865,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z909,Z5540,Z909,Z909⟩,⟨(R Z1972 u104 104),Z6350,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2957 121),(R Z7596 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z456,Z5016,Z456,Z456⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R Z5742 u63 63) u127 127),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u107 Z2240 107),(R Z6548 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3359⟩,⟨⟨Z590,(R (R Z5297 u63 63) u127 127),Z590,Z590⟩,⟨Z1487,Z5854,Z1487,Z1487⟩,⟨(R u107 Z2434 107),Z6855,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3794⟩,⟨⟨Z777,(R (R Z5407 u63 63) u127 127),Z777,Z777⟩,⟨(R u100 Z1750 100),Z6110,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2664 u116 116),Z7146,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z285,Z4896,Z285,Z285⟩,⟨(R u84 Z1010 84),(R Z5582 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2089 57),Z6400,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z7728 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z481,(R (R Z5046 u63 63) u127 127),Z481,Z481⟩,⟨Z1228,Z5771,Z1228,Z1228⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6614,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3443⟩,⟨⟨Z631,(R Z5319 u91 91),Z631,Z631⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨Z2499,(R Z6896 u104 104),Z2499,Z2499⟩,Z4030⟩,⟨⟨Z800,(R (R (R Z5430 u63 63) u91 91) u127 127),Z800,Z800⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z6162 u116 116),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨(R u126 Z2813 126),(R (R Z7252 u28 28) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4805 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z5471 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z6240,Z1879,Z1879⟩,⟨Z2897,(R Z7449 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z4945,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1079,(R (R Z5637 u63 63) u127 127),Z1079,Z1079⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6460,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3198 126),Z7769,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z540 u91 91),(R Z5212 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1328,Z5823,Z1328,Z1328⟩,⟨Z2325,Z6713,Z2325,Z2325⟩,Z3641⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5367,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1658 u94 94),(R Z6010 u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2564,Z7005,Z2564,Z2564⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1931,Z6306,Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z7532,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1123 u94 94),(R (R Z5716 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2224 107),(R Z6514 u104 104),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3318,(R (R Z7846 u104 104) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z576,Z5266,Z576,Z576⟩,⟨Z1439,(R (R Z5842 u63 63) u127 127),Z1439,Z1439⟩,⟨(R u126 Z2390 126),Z6784,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3706⟩,⟨⟨(R u71 Z740 71),Z5395,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1730,Z6054,Z1730,Z1730⟩,⟨Z2623,(R Z7080 u116 116),Z2623,Z2623⟩,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R Z4882 u63 63) u127 127),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R u23 Z935 23),Z5549,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R Z1976 u104 104),Z6358,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2961 121),Z7604,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z462,(R (R Z5020 u63 63) u127 127),Z462,Z462⟩,⟨(R u23 Z1184 23),(R Z5747 u117 117),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨Z2255,(R Z6560 u28 28),Z2255,Z2255⟩,Z3376⟩,⟨⟨Z594,(R (R Z5302 u63 63) u127 127),Z594,Z594⟩,⟨(R Z1497 u94 94),(R Z5858 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,Z6884,Z2454,Z2454⟩,Z3823⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R (R Z5411 u63 63) u127 127),(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨(R u100 Z1754 100),Z6120,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2671,(R Z7168 u116 116),Z2671,Z2671⟩,(R Z4736 u91 91)⟩⟩,⟨⟨⟨Z289,(R (R (R Z4900 u63 63) u117 117) u127 127),Z289,Z289⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5586 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z2105 u43 43),(R Z6410 u28 28),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3079,(R Z7737 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z485,(R (R Z5050 u63 63) u127 127),Z485,Z485⟩,⟨(R u57 Z1242 57),Z5776,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6638,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3469⟩,⟨⟨Z638,(R (R Z5323 u91 91) u117 117),Z638,Z638⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5974,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2504 u104 104),Z6900,(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z804,(R Z5438 u91 91),Z804,Z804⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6182,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R Z2821 u117 117),(R Z7288 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4781⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36555 ok36555)
