import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s32532 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116553870163979) (lf 155653) (lf 155653)) (node (lf 53330676293663) (lf 900818886352912436) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197695665) (lf 1130480481410842632) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273252903) (lf 12349177868) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217805837) (lf 1080990363466727526) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565637) (lf 1117002666804314170) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 1130493676490096662) (lf 15503777987) (lf 15503777987)) (node (lf 132507192107185) (lf 855785095008075808) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801122323) (lf 900803496814116888) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 1035933475868033088) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 1130514568285077542) (lf 5704933443) (lf 5704933443)) (node (lf 1157561459784024256) (lf 1507432) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1269787) (lf 954848891365916700) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 8486529211176512684116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029609626) (lf 1130534361910591562) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260743))) (node (node (node (lf 1597587) (lf 1026926274868150283) (lf 1597587) (lf 1597587)) (node (lf 106113677893785) (lf 8855337974269622157364) (lf 106113677893785) (lf 106113677893785)) (node (lf 14161584323) (lf 1130525561388253192) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 7453223277486374420500) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918828892453732493) (lf 8412417942723020161048) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11208532105) (lf 1035951066443415610) (lf 11208532105) (lf 11208532105)) (node (lf 58829979623499) (lf 1130493676758532122) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007251) (lf 828755800930730020) (lf 2007251) (lf 2007251))) (node (node (lf 117108257235077) (lf 8855446045267516456984) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452263) (lf 9150539933640156676168) (lf 16040452263) (lf 16040452263)) (node (lf 5704810516) (lf 138000118644778) (lf 5704810516) (lf 5704810516)) (node (lf 3195149) (lf 13556842570) (lf 3195149) (lf 3195149))) (node (node (lf 119857237680274) (lf 1035913684658733084) (lf 119857237680274) (lf 119857237680274)) (node (lf 104465954029718) (lf 8855446081551400173658) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825498701903) (lf 666607518621007880) (lf 69825498701903) (lf 69825498701903)) (lf 702645113813434392))) (node (node (node (lf 10000375941) (lf 1080976068271767563) (lf 10000375941) (lf 10000375941)) (node (lf 3422871587) (lf 8412724202890844700724) (lf 3422871587) (lf 3422871587)) (node (lf 112713432342723) (lf 1130512367516958732) (lf 112713432342723) (lf 112713432342723)) (node (lf 16175177957) (lf 828755799991205910) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695919) (lf 8486313005409049673752) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 131949851967546) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 1130500274231050272) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 828759099868315690) (lf 2039929) (lf 2039929))) (node (node (lf 1252017190627065862) (lf 8043555121041219354652) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953460911) (lf 9150620998433449492552) (lf 12953460911) (lf 12953460911)) (node (lf 1843413) (lf 2007224) (lf 1843413) (lf 1843413)) (lf 3277079)) (node (node (lf 121506840682645) (lf 7379562415175108132908) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711688377) (lf 1117012562812010586) (lf 16711688377) (lf 16711688377)) (node (lf 15101321437) (lf 93467615510536) (lf 15101321437) (lf 15101321437)) (lf 864776894657298443))) (node (node (node (lf 79791760533807327459983364) (lf 119855828156506) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894275589) (lf 98964503085108) (lf 55528894275589) (lf 55528894275589)) (node (lf 7822338331541218279556) (lf 134702523645972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 110620845065368920025317422) (lf 7453250302382673575962) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1204243) (lf 83571339903000) (lf 1204243) (lf 1204243)) (node (lf 26391299309580) (lf 8412697187890150195264) (lf 26391299309580) (lf 26391299309580)) (node (lf 1695823) (lf 1130507971080994852) (lf 1695823) (lf 1695823)) (node (lf 1941725) (lf 1071953475720249392) (lf 1941725) (lf 1941725))) (node (node (lf 10268893333) (lf 8412580074508629049372) (lf 10268893333) (lf 10268893333)) (node (lf 3557187603) (lf 1026932873683042380) (lf 3557187603) (lf 3557187603)) (node (lf 15101141145) (lf 16443277380) (lf 15101141145) (lf 15101141145)) (lf 3309863)) (node (node (lf 6375596055) (lf 8412724198492798189612) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719070832476190) (lf 1035953267077333092) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1876069) (lf 130851011411976) (lf 1876069) (lf 1876069)) (lf 98959939239947)))) (node (node (node (node (lf 286739) (lf 7114014727) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 1116991671687921716) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231119024) (lf 1130491476527284232) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 65428391780391) (lf 8781559983183671934988) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 81000834017453136398098442) (lf 126452293746695) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1324083581831888902) (lf 112158642372666) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 57729259987013) (lf 138001058545686) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153054011731837104) (lf 999900283084193824) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 46732801187861) (lf 8855355973274968883224) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 9150666030031676768320) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 134701315325990) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 12751536190) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 9150566931048665137180) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416606375) (lf 1026937271729553492) (lf 12416606375) (lf 12416606375)) (node (lf 14832853205) (lf 16443621486) (lf 14832853205) (lf 14832853205)) (lf 3293515))) (node (node (node (lf 872488965) (lf 105562176995392) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 9150503893848021368884) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235342531) (lf 1130485979237498892) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243913) (lf 101165002719252) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 385055) (lf 702645113209454616) (lf 385055) (lf 385055)) (node (lf 12416589989) (lf 1035953265466703930) (lf 12416589989) (lf 12416589989)) (node (lf 99740291179273090748661770) (lf 138001058578458) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056371) (lf 1071957877390688292) (lf 2056371) (lf 2056371))) (node (node (lf 117110136348821) (lf 1026904285038542872) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622125) (lf 9150566955237920948296) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832803989) (lf 1130507971886301232) (lf 14832803989) (lf 14832803989)) (lf 3162383)) (node (node (lf 18143888236557) (lf 9150666010240467468316) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 8855464095949909688410) (lf 12416622745) (lf 12416622745)) (node (lf 15101321435) (lf 5903651732698609958920) (lf 15101321435) (lf 15101321435)) (lf 954846692946640920))) (node (node (node (lf 13221666949) (lf 1035944471588290644) (lf 13221666949) (lf 13221666949)) (node (lf 12013838499) (lf 9150593965840568942644) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1130525561656688652) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676909) (lf 12349259798) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 810731504266543128) (lf 2214731789) (lf 2214731789)) (node (lf 90068884532267570048622602) (lf 8412616123096857378880) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336164282380) (lf 1130512368859136032) (lf 42336164282380) (lf 42336164282380)) (node (lf 991336) (lf 101166479114282) (lf 991336) (lf 991336))) (node (node (lf 1253527) (lf 8043591149838238384156) (lf 1253527) (lf 1253527)) (node (lf 11879686289) (lf 109959619362888) (lf 11879686289) (lf 11879686289)) (node (lf 1843401) (lf 16845832296) (lf 1843401) (lf 1843401)) (lf 3244315)) (node (node (lf 990879889489084556) (lf 9150449846254446313516) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34088820293658) (lf 9150612004428334268512) (lf 34088820293658) (lf 34088820293658)) (node (lf 17248821409) (lf 891813890416492552) (lf 17248821409) (lf 17248821409)) (lf 1035913685262712860))) (node (node (node (lf 10268778629) (lf 1035951066443415563) (lf 10268778629) (lf 10268778629)) (node (lf 15369281699) (lf 900825483422728250) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172896167501956) (lf 1130511268542185492) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131957436235982) (lf 909828290133966874) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3422773267) (lf 8412580072309605793816) (lf 3422773267) (lf 3422773267)) (node (lf 95119232770189) (lf 981890280339488832) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 16845668388) (lf 6375989319) (lf 6375989319)) (node (lf 69826975096895) (lf 104465953521726) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12416393367) (lf 864776898818342940) (lf 12416393367) (lf 12416393367)) (node (lf 12148170899) (lf 1035940072937799756) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 1130534361507938372) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 12819112095) (lf 9150611975841031946284) (lf 12819112095) (lf 12819112095)) (node (lf 1581121) (lf 1080989263351119972) (lf 1581121) (lf 1581121)) (node (lf 55531914428452) (lf 6272586616372495335436) (lf 55531914428452) (lf 55531914428452)) (lf 981883680853491723)))) (node (node (node (node (lf 1106053) (lf 136348502523962) (lf 1106053) (lf 1106053)) (node (lf 53330676293649) (lf 8265006135112823734324) (lf 53330676293649) (lf 53330676293649)) (node (lf 1597507) (lf 1130500272620437512) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 675621314945531924) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552868493) (lf 8456585227) (lf 112711552868493) (lf 112711552868493)) (node (lf 10847144907794593103878) (lf 1008926169741606970) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512069) (lf 1130512368188047382) (lf 13490512069) (lf 13490512069)) (node (lf 974931) (lf 882793494874718240) (lf 974931) (lf 974931))) (node (node (lf 117108257235091) (lf 8855392002071987912728) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 8043699260418551283784) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 1130500274902138922) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 111063828348996) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897477251082) (lf 9150593952646429409308) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416508055) (lf 1035944470984310868) (lf 12416508055) (lf 12416508055)) (node (lf 15101305037) (lf 134706147213416) (lf 15101305037) (lf 15101305037)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 1035937874518523976) (lf 1409392645) (lf 1409392645)) (node (lf 8264866511433774596240) (lf 8855392017465150701620) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1613893) (lf 1130493675819008012) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 9932963860) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302673) (lf 9150359763266782461976) (lf 1302673) (lf 1302673)) (node (lf 828759099600830600) (lf 126450951569466) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410416455883) (lf 1130514567479771162) (lf 120410416455883) (lf 120410416455883)) (node (lf 1126034062429536434) (lf 11006705700) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 7822230220957885309074) (lf 8855473066865280729112) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695672337) (lf 1008916276150272072) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728711) (lf 1130514568956166192) (lf 1728711) (lf 1728711)) (lf 3293455)) (node (node (lf 17594132414476) (lf 8264952087519248678956) (lf 17594132414476) (lf 17594132414476)) (node (lf 1515673) (lf 8855473103149164445786) (lf 1515673) (lf 1515673)) (node (lf 14967070927) (lf 7305631303900850290696) (lf 14967070927) (lf 14967070927)) (lf 1035911486239457304))) (node (node (node (lf 319495) (lf 1117009264881107028) (lf 319495) (lf 319495)) (node (lf 15235080355) (lf 9150611980239078457396) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 1130488178797658132) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826572574827) (lf 108861718052886) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288604689) (lf 954846689523875864) (lf 3288604689) (lf 3288604689)) (node (lf 11544125602) (lf 900825487046672448) (lf 11544125602) (lf 11544125602)) (node (lf 121509793800333) (lf 1130525562998865952) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105595) (lf 882806693846089776) (lf 2105595) (lf 2105595))) (node (node (lf 18143619768341) (lf 8855247889082935050268) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460881) (lf 9150539935839179931724) (lf 12953460881) (lf 12953460881)) (node (lf 1646745) (lf 1130512370872401982) (lf 1646745) (lf 1646745)) (lf 3211553)) (node (node (lf 2214846491) (lf 900814491930394668) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956091) (lf 1035951068054077536) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 104462731952136) (lf 7181475939) (lf 7181475939)) (lf 810742494416699403))) (node (node (node (lf 13490135177) (lf 123153758814219) (lf 13490135177) (lf 13490135177)) (node (lf 12148121765) (lf 105560230330426) (lf 12148121765) (lf 12148121765)) (node (lf 12027736546106405347334) (lf 16442884116) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1080995317645164718) (lf 111061009776666) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013707411) (lf 864774699795087384) (lf 12013707411) (lf 12013707411)) (node (lf 792728653582860428) (lf 1008911878103760960) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 1130534359360454692) (lf 14966972619) (lf 14966972619)) (node (lf 69826907979838) (lf 107764488405060) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 101715094446217) (lf 8486421093999130017820) (lf 101715094446217) (lf 101715094446217)) (node (lf 3557179428) (lf 8412697198885266473044) (lf 3557179428) (lf 3557179428)) (node (lf 51683154083866) (lf 1130525565549002822) (lf 51683154083866) (lf 51683154083866)) (lf 3260721)) (node (node (lf 14966579355) (lf 9150620983040286703660) (lf 14966579355) (lf 14966579355)) (node (lf 4362469408) (lf 126452293779558) (lf 4362469408) (lf 4362469408)) (node (lf 1099008066820260036) (lf 8781343810401557757964) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1080962874132037643)))) (node (node (node (node (lf 1204359) (lf 954868679756480523) (lf 1204359) (lf 1204359)) (node (lf 106113677910173) (lf 864790092957876276) (lf 106113677910173) (lf 106113677910173)) (node (lf 5570650179) (lf 1130512367248523272) (lf 5570650179) (lf 5570650179)) (node (lf 130857387704486) (lf 7231844334202947633172) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 112711552966797) (lf 702645108646051864) (lf 112711552966797) (lf 112711552966797)) (node (lf 1892519) (lf 1080983764853276730) (lf 1892519) (lf 1892519)) (node (lf 110514207752328) (lf 1130525562327777302) (lf 110514207752328) (lf 110514207752328)) (node (lf 679987) (lf 909815092638990368) (lf 679987) (lf 679987))) (node (node (lf 86321931657349) (lf 8855419023669752184856) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745452199) (lf 8043735289215570313288) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 1130512369530224682) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 122059079008326) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 1026906485403975708) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819161239) (lf 9150666041026793046100) (lf 12819161239) (lf 12819161239)) (node (lf 14832738461) (lf 828739306377019400) (lf 14832738461) (lf 14832738461)) (lf 3342703))) (node (node (node (lf 9463472261) (lf 1117002666804314123) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 8486484157588052852788) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 1103478675124649996) (lf 55530505183301) (lf 55530505183301)) (node (lf 60480320979018) (lf 7305631311597431685142) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1433735) (lf 7822230218754297856024) (lf 1433735) (lf 1433735)) (node (lf 101166882275464) (lf 131948912394298) (lf 101166882275464) (lf 101166882275464)) (node (lf 113263389532354) (lf 1130534358689366042) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007221) (lf 1071957877524906022) (lf 2007221) (lf 2007221))) (node (node (lf 10256524826167014998022) (lf 1116976278525526040) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 91882494649641645491191824) (lf 9150611991234194735176) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1630359) (lf 138000521297968) (lf 1630359) (lf 1630359)) (lf 3277077)) (node (node (lf 88521223397517) (lf 900814488306401324) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288703129) (lf 1117012562409242714) (lf 106115288703129) (lf 106115288703129)) (node (lf 794718) (lf 91268592222216) (lf 794718) (lf 794718)) (lf 774704900767711243))) (node (node (node (lf 1368199) (lf 1035947767908483083) (lf 1368199) (lf 1368199)) (node (lf 1351717) (lf 9150620987438333214772) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 1103473178103300116) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826572574799) (lf 828750302701420570) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805715081) (lf 1035911484024504344) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 8486457142587358347328) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 1103475378200330276) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105581) (lf 101166881767472) (lf 2105581) (lf 2105581))) (node (node (lf 17593863929864) (lf 981870486714007580) (lf 17593863929864) (lf 17593863929864)) (node (lf 8855301943827497320592) (lf 9150593979034708475980) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101239449) (lf 1130525565012131902) (lf 15101239449) (lf 15101239449)) (lf 3162407)) (node (node (lf 2080595991) (lf 8412670155297269645356) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705567) (lf 1117015861346893920) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789603) (lf 111059801817096) (lf 15369789603) (lf 15369789603)) (lf 94565113888779))) (node (node (node (lf 352267) (lf 1117018060974129252) (lf 352267) (lf 352267)) (node (lf 15369412773) (lf 954873077803057210) (lf 15369412773) (lf 15369412773)) (node (lf 13893181639) (lf 137998642249748) (lf 13893181639) (lf 13893181639)) (node (lf 7584202856) (lf 828755800662294560) (lf 7584202856) (lf 7584202856))) (node (node (lf 12013756563) (lf 8486403077401597247512) (lf 12013756563) (lf 12013756563)) (node (lf 1062946280693858444) (lf 1026926276613275712) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 138001058676774) (lf 16040845519) (lf 16040845519)) (node (lf 17249018049) (lf 1071965575314260038) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805780617) (lf 8412670146501176623132) (lf 10805780617) (lf 10805780617)) (node (lf 99517816152213) (lf 1008922871877861460) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245001371) (lf 1130534361642156102) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 94566456573996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 1117024657037197418) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820014244) (lf 828755799320117260) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 98965107228724))))) (node (node (node (node (node (lf 286725) (lf 119855827861562) (lf 286725) (lf 286725)) (node (lf 35736342732825) (lf 981883680853540916) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197695649) (lf 1130484879457419272) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808365639) (lf 101164465848332) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 80999653353768227677749252) (lf 1080990361923141643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229436549) (lf 109959619084346) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503843527) (lf 1130494776001740822) (lf 15503843527) (lf 15503843527)) (node (lf 140753663541484) (lf 882806692772347936) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 29139004497941) (lf 7822338305145354944536) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 1080969471202246720) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 16443031590) (lf 5704933395) (lf 5704933395)) (node (lf 3187075) (lf 15973417070) (lf 3187075) (lf 3187075))) (node (node (lf 32437539397651) (lf 8265123215508996046876) (lf 32437539397651) (lf 32437539397651)) (node (lf 1098977826827436180) (lf 1026937270387376212) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224362949183415074970) (lf 16846143582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293511))) (node (node (node (lf 1597603) (lf 105560230330379) (lf 1597603) (lf 1597603)) (node (lf 123705863938201) (lf 9150485879449511854132) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235326147) (lf 137997836943368) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 7453250299084138692628) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828892453707908) (lf 8486204919017992585240) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416589991) (lf 123152416636986) (lf 12416589991) (lf 12416589991)) (node (lf 58829979639883) (lf 1130494776270176282) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007219) (lf 828759099465662500) (lf 2007219) (lf 2007219))) (node (node (lf 117110136316053) (lf 9150593950447406153752) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 954873080621727816) (lf 16040583343) (lf 16040583343)) (node (lf 14295916741) (lf 1130534359763107882) (lf 14295916741) (lf 14295916741)) (node (lf 3244301) (lf 14899019870) (lf 3244301) (lf 3244301))) (node (node (lf 119857371898002) (lf 1080949679992946716) (lf 119857371898002) (lf 119857371898002)) (node (lf 104465551376534) (lf 9150593986731289870426) (lf 104465551376534) (lf 104465551376534)) (node (lf 12913153249393756454942) (lf 828744803935240200) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 810731504870522904))) (node (node (node (lf 11074117765) (lf 112158642372619) (lf 11074117765) (lf 11074117765)) (node (lf 3422904355) (lf 8486511179185817124916) (lf 3422904355) (lf 3422904355)) (node (lf 117111478853827) (lf 1130514566540247052) (lf 117111478853827) (lf 117111478853827)) (node (lf 16175177933) (lf 828759098526138390) (lf 16175177933) (lf 16175177933))) (node (node (lf 927837191354318982) (lf 810731502924365848) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 136347898544186) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 138001058627616) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121139304) (lf 909828291207708714) (lf 8121139304) (lf 8121139304))) (node (node (lf 10268893331) (lf 9150359765465805717532) (lf 10268893331) (lf 10268893331)) (node (lf 16174686383) (lf 1035937873914544200) (lf 16174686383) (lf 16174686383)) (node (lf 1745097) (lf 2056376) (lf 1745097) (lf 1745097)) (lf 3293463)) (node (node (lf 121506840682637) (lf 7822284272944942678060) (lf 121506840682637) (lf 121506840682637)) (node (lf 34638576050203) (lf 8486529217773582450784) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821471) (lf 765686710423339016) (lf 17248821471) (lf 17248821471)) (lf 900805696441352220))) (node (node (node (lf 9740205138888510980100) (lf 119855223881739) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10773132750418740527108) (lf 9150666023434607001652) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412634141899923931268) (lf 138001058529300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 110621361578709332299202606) (lf 93468823470106) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1543675923) (lf 7379562404179991855128) (lf 1543675923) (lf 1543675923)) (node (lf 24741830492172) (lf 8486484164185122619456) (lf 24741830492172) (lf 24741830492172)) (node (lf 5302214727) (lf 1130512369127571492) (lf 5302214727) (lf 5302214727)) (node (lf 1153058959936815324) (lf 882809992917844030) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 88520954929289) (lf 864776897476165660) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959840787) (lf 1035940071595622476) (lf 3959840787) (lf 3959840787)) (node (lf 16711950489) (lf 16845930564) (lf 16711950489) (lf 16711950489)) (lf 3162411)) (node (node (lf 6375858207) (lf 9150593961442522431532) (lf 6375858207) (lf 6375858207)) (node (lf 12953575599) (lf 1117018059967381604) (lf 12953575599) (lf 12953575599)) (node (lf 57731139018789) (lf 1071931485487693832) (lf 57731139018789) (lf 57731139018789)) (lf 864790088797028363)))) (node (node (node (node (lf 548883) (lf 7114014731) (lf 548883) (lf 548883)) (node (lf 35736342700049) (lf 7379562419573154644020) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231119008) (lf 1130493675550572552) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 61029808136231) (lf 1071933684510949388) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95117487743109) (lf 126452897923174) (lf 95117487743109) (lf 95117487743109)) (node (lf 10847144907794593103878) (lf 981901273039798330) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 1130507970141470742) (lf 40136939708425) (lf 40136939708425)) (node (lf 140753663541424) (lf 101165808025632) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 83417800140907063963435012) (lf 9150503878454858579992) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 1080969472141819968) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 137999850209318) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 1071961172301643838) (lf 3252619) (lf 3252619))) (node (node (lf 50031738707987) (lf 981870489130188828) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416606359) (lf 1035944469642133588) (lf 12416606359) (lf 12416606359)) (node (lf 14832853197) (lf 16846274670) (lf 14832853197) (lf 14832853197)) (lf 3277139))) (node (node (node (lf 1409359877) (lf 105561572507659) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454617) (lf 8265096207105371308084) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161633475) (lf 1130488178260787212) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 1071957876316946452) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647215) (lf 774702702684110872) (lf 647215) (lf 647215)) (node (lf 11879620745) (lf 125351439925306) (lf 11879620745) (lf 11879620745)) (node (lf 99740291233317385855918090) (lf 1130507970409906202) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859795) (lf 107763145932836) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283269) (lf 8855464059666025971736) (lf 117110136283269) (lf 117110136283269)) (node (lf 62126769446959) (lf 8412724213885960978504) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295802005) (lf 1103489672657010736) (lf 14295802005) (lf 14295802005)) (lf 3211535)) (node (node (lf 15944730714125) (lf 1080949680932519964) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 9150612001129799385178) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 828747002958528520) (lf 123710025195727) (lf 123710025195727)) (lf 1008889888475185176))) (node (node (node (lf 13221798021) (lf 1035944469373550603) (lf 13221798021) (lf 13221798021)) (node (lf 15235063971) (lf 1008905281033994292) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 137998105378828) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906480301) (lf 101165136936982) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 864774695634288664) (lf 3288473613) (lf 3288473613)) (node (lf 90068884532267569981440010) (lf 8486403099391829803072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167939596) (lf 1130514567882424352) (lf 5167939596) (lf 5167939596)) (node (lf 17249018041) (lf 1071957877793341482) (lf 17249018041) (lf 17249018041))) (node (node (lf 1237139) (lf 8264952078723155656732) (lf 1237139) (lf 1237139)) (node (lf 16174686381) (lf 9150666034429723279432) (lf 16174686381) (lf 16174686381)) (node (lf 2040033) (lf 134706147819630) (lf 2040033) (lf 2040033)) (lf 3277083)) (node (node (lf 990878240020267148) (lf 8412616112101741101100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 34088820228122) (lf 1026943868799320160) (lf 34088820228122) (lf 34088820228122)) (node (lf 1153045214564941984) (lf 12349145096) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1035913683047514123))) (node (node (node (lf 13490004101) (lf 123152416636939) (lf 13490004101) (lf 13490004101)) (node (lf 99517413499043) (lf 954868679756480570) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 1103490770289606676) (lf 1630279) (lf 1630279)) (node (lf 131957436235950) (lf 12349292570) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5570256915) (lf 8486367048604578218008) (lf 5570256915) (lf 5570256915)) (node (lf 97318390243469) (lf 8412724209487914467392) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1130525563267301412) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 1071961177267748926) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88520954912905) (lf 7527172387765978988572) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466531) (lf 1117004865827848268) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 1130514570432561222) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 14966595743) (lf 1026915281496997932) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 1117018060370149476) (lf 35738356162593) (lf 35738356162593)) (node (lf 57181383196708) (lf 7010456379322219577356) (lf 57181383196708) (lf 57181383196708)) (lf 1008905281637974068)))) (node (node (node (node (lf 1204357) (lf 136347495383051) (lf 1204357) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 8412580087702768582708) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 138001058430984) (lf 4765294659) (lf 4765294659)) (node (lf 127008828350631) (lf 84672327663636) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 131950456062064) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368227) (lf 1026940568519524410) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 1130514567211335702) (lf 110514274869385) (lf 110514274869385)) (node (lf 974899) (lf 108862389141536) (lf 974899) (lf 974899))) (node (node (lf 99516339626131) (lf 9150539907251877609496) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 8265060189303468556360) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 138001058709546) (lf 1728659) (lf 1728659)) (node (lf 3350935) (lf 122058944790596) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 1008892086894460956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819259559) (lf 1080980466318524500) (lf 12819259559) (lf 12819259559)) (node (lf 15101304989) (lf 138004682096744) (lf 15101304989) (lf 15101304989)) (lf 3244399))) (node (node (node (lf 2483134469) (lf 109960223342664) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624773784) (lf 9150539922645040398388) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 46734412128323) (lf 1130494775330652172) (lf 46734412128323) (lf 46734412128323)) (node (lf 66528037642313) (lf 828747003898052630) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433745) (lf 7084360455804573614104) (lf 1433745) (lf 1433745)) (node (lf 101166882275492) (lf 1080990361923141690) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410282221763) (lf 16845586458) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040053) (lf 891813892429758502) (lf 2040053) (lf 2040053))) (node (node (lf 7822230218758660702340) (lf 9150620972045170425880) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446929) (lf 8486529204579442917448) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728663) (lf 16443113520) (lf 1728663) (lf 1728663)) (lf 3326223)) (node (node (lf 15944663597068) (lf 8412526040109193527340) (lf 15944663597068) (lf 15944663597068)) (node (lf 2039993) (lf 9150621008329054142554) (lf 2039993) (lf 2039993)) (node (lf 14967070879) (lf 87970057289736) (lf 14967070879) (lf 14967070879)) (lf 1035911484024225803))) (node (node (node (lf 581639) (lf 116556688949259) (lf 581639) (lf 581639)) (node (lf 12013887651) (lf 1026919679543509044) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 1130491477332590612) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129856929871) (lf 8191246163922941165590) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9731940489) (lf 981868287690752024) (lf 9731940489) (lf 9731940489)) (node (lf 11678343330) (lf 9150503900445091135552) (lf 11678343330) (lf 11678343330)) (node (lf 130305886822541) (lf 137999447556128) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056429) (lf 891813893100847152) (lf 2056429) (lf 2056429))) (node (node (lf 13745439023113) (lf 9150395794262824747036) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174817457) (lf 8265123241897275113548) (lf 16174817457) (lf 16174817457)) (node (lf 2039961) (lf 1130514569895690302) (lf 2039961) (lf 2039961)) (lf 3244321)) (node (node (lf 2214846487) (lf 9150503889449974857772) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956079) (lf 1117015860944126048) (lf 69823350956079) (lf 69823350956079)) (node (lf 7181492323) (lf 107761266884616) (lf 7181492323) (lf 7181492323)) (lf 94561892663307))) (node (node (node (lf 7379382255801213173892) (lf 1035953265466703883) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611185285) (lf 1080969471201902650) (lf 11611185285) (lf 11611185285)) (node (lf 12027736546106338197510) (lf 16845537300) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407076245678) (lf 10335617050) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161191059) (lf 7527172385566955733016) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693907620) (lf 1026926275271098432) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 1130496976098770982) (lf 16040714443) (lf 16040714443)) (node (lf 69826371108926) (lf 1071964475802632260) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 10268876937) (lf 9150503880653881835548) (lf 10268876937) (lf 10268876937)) (node (lf 3557179412) (lf 9150566961834990714964) (lf 3557179412) (lf 3557179412)) (node (lf 51683154018330) (lf 134703462809670) (lf 51683154018330) (lf 51683154018330)) (lf 3309873)) (node (node (lf 12819095703) (lf 1035922480751755308) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 9150666050922397696102) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820260004) (lf 828750301761896460) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1116991671687872519)))) (node (node (node (node (lf 1335431) (lf 981890277923356679) (lf 1335431) (lf 1335431)) (node (lf 123705863954589) (lf 8043681235024925491252) (lf 123705863954589) (lf 123705863954589)) (node (lf 6644392003) (lf 1130514566271811592) (lf 6644392003) (lf 6644392003)) (node (lf 127008761233574) (lf 7305631310497920057364) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 774704907479523460) (lf 7084252369413516525592) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503515811) (lf 1117012562409111610) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 137998776467478) (lf 1663051) (lf 1663051)) (node (lf 64877763379250) (lf 122056528871456) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 99516339658901) (lf 9150566928849641881624) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 8265096218100487585864) (lf 12819226795) (lf 12819226795)) (node (lf 5704925252) (lf 1130514568553513002) (lf 5704925252) (lf 5704925252)) (node (lf 3260681) (lf 13288407110) (lf 3260681) (lf 3260681))) (node (node (lf 86871888846994) (lf 1035913683316555804) (lf 86871888846994) (lf 86871888846994)) (node (lf 104465954128038) (lf 1080980467258097748) (lf 104465954128038) (lf 104465954128038)) (node (lf 1826911) (lf 76974940848136) (lf 1826911) (lf 1826911)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 109960223506504) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 8855419039062914973748) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 1130500272888872972) (lf 55531042054213) (lf 55531042054213)) (node (lf 60480320978986) (lf 87970996813846) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695879) (lf 8043591147639215128600) (lf 1695879) (lf 1695879)) (node (lf 101166882259080) (lf 136347495776314) (lf 101166882259080) (lf 101166882259080)) (node (lf 119860593524939) (lf 1130493677161185312) (lf 119860593524939) (lf 119860593524939)) (node (lf 8523817079) (lf 108862791794726) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256524826167014998022) (lf 83571340296216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11216124835161333678096) (lf 1026930674659786824) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14161600663) (lf 1130534360165761072) (lf 14161600663) (lf 14161600663)) (lf 3162391)) (node (node (lf 86322065875085) (lf 981879282807029804) (lf 86322065875085) (lf 86322065875085)) (node (lf 136902151184565) (lf 119855224012890) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510329888) (lf 747672311913824264) (lf 6510329888) (lf 6510329888)) (lf 810733703893778460))) (node (node (node (lf 1630343) (lf 119853881704455) (lf 1630343) (lf 1630343)) (node (lf 55528357404707) (lf 1035926878798266420) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907840311429) (lf 1130494775867523092) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826438324327) (lf 7453205266386399789082) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879456905) (lf 83569997725720) (lf 11879456905) (lf 11879456905)) (node (lf 24741897609229) (lf 8855392024062220468288) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464460) (lf 1130496975964553252) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2105565) (lf 1071957878195994672) (lf 2105565) (lf 2105565))) (node (node (lf 88520954929301) (lf 1116978477548388380) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466419) (lf 1008918475173527628) (lf 1466419) (lf 1466419)) (node (lf 16711852233) (lf 1130534361105285182) (lf 16711852233) (lf 16711852233)) (lf 3211559)) (node (node (lf 4228112411) (lf 9150539918246993887276) (lf 4228112411) (lf 4228112411)) (node (lf 11732417495893935505438) (lf 1035953265735155812) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007363) (lf 909801898499457032) (lf 15504007363) (lf 15504007363)) (lf 1116987273641295879))) (node (node (node (lf 614411) (lf 125352782102535) (lf 614411) (lf 614411)) (node (lf 15369281669) (lf 1008916274136809530) (lf 15369281669) (lf 15369281669)) (node (lf 127007486189767) (lf 1130534358286712852) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129789796400) (lf 93469226123296) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 7748434236364146507923) (lf 900803495471939608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 1035933474525855808) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 1130507971215212582) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248952545) (lf 13557497930) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416458905) (lf 8486457122796149047324) (lf 12416458905) (lf 12416458905)) (node (lf 101716973625493) (lf 8855446078252865290324) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410684874907) (lf 16845979722) (lf 120410684874907) (lf 120410684874907)) (lf 3162439)) (node (node (lf 1318945) (lf 9150666019036560490540) (lf 1318945) (lf 1318945)) (node (lf 141300197744817) (lf 131949851967594) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 7453250294686092181516) (lf 1892455) (lf 1892455)) (lf 98964502642699))))) (node (node (node (node (node (lf 548869) (lf 119852807700491) (lf 548869) (lf 548869)) (node (lf 53328528777241) (lf 1008905279020417076) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197630113) (lf 1130485978969063432) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808365607) (lf 1071957875780075532) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81000833945388945089052676) (lf 1117019160485757030) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8412526040113556504708) (lf 981896874993221690) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 1130496975025029142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153054011731837104) (lf 909828290536620064) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 46731190542357) (lf 8412634115505134338072) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 1116998268758081600) (lf 3154468903) (lf 3154468903)) (node (lf 12470404363979179180050) (lf 16845684774) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3195139) (lf 130854232637544) (lf 3195139) (lf 3195139))) (node (node (lf 50029725442067) (lf 8486484144393913319452) (lf 50029725442067) (lf 50029725442067)) (node (lf 1098979476296204436) (lf 8855464092651374805076) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956382669815962) (lf 2007144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342663))) (node (node (node (lf 873787397950718084) (lf 1080969471201902603) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677893777) (lf 900818889976905780) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 1130534357481406472) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 7453277320681902964756) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253969) (lf 8855139800492854706200) (lf 253969) (lf 253969)) (node (lf 11879637129) (lf 1080987063388209210) (lf 11879637129) (lf 11879637129)) (node (lf 58829979607107) (lf 1130496975293464602) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 12349374500) (lf 2056419) (lf 2056419))) (node (node (lf 99516339626117) (lf 1008889887871205400) (lf 99516339626117) (lf 99516339626117)) (node (lf 8781505959783715651750) (lf 8265123239698251857992) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916693) (lf 134702523875376) (lf 14295916693) (lf 14295916693)) (node (lf 3260685) (lf 15972810856) (lf 3260685) (lf 3260685))) (node (node (lf 1286173) (lf 1116978477548781596) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 1008926171754922074) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 82472499068936) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 83566776221707))) (node (node (node (lf 13221601413) (lf 1008922873824018516) (lf 13221601413) (lf 13221601413)) (node (lf 6644129827) (lf 1008905279691817012) (lf 6644129827) (lf 6644129827)) (node (lf 125907571876035) (lf 16442818572) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175177901) (lf 855785094336987158) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 8855247886883911794712) (lf 1187857) (lf 1187857)) (node (lf 90067113590792198824411146) (lf 7527172407557188288576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167988804) (lf 1130507970812559392) (lf 5167988804) (lf 5167988804)) (node (lf 8121139304) (lf 12349423658) (lf 8121139304) (lf 8121139304))) (node (node (lf 10268893331) (lf 7084360458003596869660) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607919) (lf 1080973869248757832) (lf 132504104607919) (lf 132504104607919)) (node (lf 2040021) (lf 138003608961118) (lf 2040021) (lf 2040021)) (lf 3326231)) (node (node (lf 720662262378037388) (lf 8043645201829859950636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 32439015923739) (lf 1026943867457142880) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321377) (lf 828759097586614280) (lf 15101321377) (lf 15101321377)) (lf 954848891969896476))) (node (node (node (lf 9740205143287027277830) (lf 1026943869403299936) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11611185315) (lf 1080962875072053300) (lf 11611185315) (lf 11611185315)) (node (lf 8412670170696942895236) (lf 1130507970007253012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507192058063) (lf 828759098794573850) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1812111379) (lf 7527136356769936703512) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292645) (lf 8855419045659984740416) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1130514568150859812) (lf 6375989323) (lf 6375989323)) (node (lf 69826975227999) (lf 909831590682116158) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 101715094462601) (lf 8855301932278463594524) (lf 101715094462601) (lf 101715094462601)) (node (lf 1482931) (lf 8855473095452583051340) (lf 1482931) (lf 1482931)) (node (lf 16711753881) (lf 1130525565414785092) (lf 16711753881) (lf 16711753881)) (lf 3195179)) (node (node (lf 10805829787) (lf 1008900882987483180) (lf 10805829787) (lf 10805829787)) (node (lf 12953575583) (lf 125352782151780) (lf 12953575583) (lf 12953575583)) (node (lf 57181383442500) (lf 81373255860236) (lf 57181383442500) (lf 57181383442500)) (lf 954862086109429812)))) (node (node (node (node (lf 548899) (lf 131948912001035) (lf 548899) (lf 548899)) (node (lf 53328528744465) (lf 7822284277342989189172) (lf 53328528744465) (lf 53328528744465)) (node (lf 1153027620231053472) (lf 1130494775062216712) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 4353927054535982596166) (lf 828744804740546580) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 95118293082253) (lf 126452293746699) (lf 95118293082253) (lf 95118293082253)) (node (lf 1324114368157466630) (lf 1008922871206674490) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729259986953) (lf 1130511268676403222) (lf 57729259986953) (lf 57729259986953)) (node (lf 140753663525040) (lf 7453340377673756033056) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 83418980732527781374738436) (lf 8412670144302153367576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 1116998269160849472) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1130534359494672422) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 108864805060676) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 8412724189696705167388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819308711) (lf 8855473099850629562452) (lf 12819308711) (lf 12819308711)) (node (lf 14832853149) (lf 138003608305758) (lf 14832853149) (lf 14832853149)) (lf 3277151))) (node (node (node (lf 2483101701) (lf 1008916274136809479) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454609) (lf 8412670159695316156468) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 1130491476795719692) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642341) (lf 108861583835156) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723245044590002182) (lf 8043555118842196099096) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416491657) (lf 1117018059967332410) (lf 12416491657) (lf 12416491657)) (node (lf 99740291233317385788735498) (lf 1130511268944838682) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 108862657576996) (lf 1859763) (lf 1859763))) (node (node (lf 6641530511650192507012) (lf 9150611964845915668504) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605713) (lf 8486511190180933402696) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002017000365523092) (lf 1103490772168654896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244303)) (node (node (lf 18143888187405) (lf 1116978477951549468) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581241) (lf 1026940570264436826) (lf 1581241) (lf 1581241)) (node (lf 15101321423) (lf 6125039683181291503624) (lf 15101321423) (lf 15101321423)) (lf 1026904286984699928))) (node (node (node (lf 73735) (lf 116555346771979) (lf 73735) (lf 73735)) (node (lf 11476983971) (lf 8486529193584326639668) (lf 11476983971) (lf 11476983971)) (node (lf 117111747322053) (lf 1130534357749841932) (lf 117111747322053) (lf 117111747322053)) (node (lf 1957999) (lf 1071957876451164182) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 900803493190123544) (lf 2214731785) (lf 2214731785)) (node (lf 95669055742114) (lf 900825485704495168) (lf 95669055742114) (lf 95669055742114)) (node (lf 130305886871749) (lf 16442982432) (lf 130305886871749) (lf 130305886871749)) (node (lf 140754200461496) (lf 11409358890) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1302679) (lf 8412526031313100505116) (lf 1302679) (lf 1302679)) (node (lf 132504104607917) (lf 1080973870188331080) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843353) (lf 138004682702958) (lf 1843353) (lf 1843353)) (lf 3293467)) (node (node (lf 990879889489035404) (lf 8486403088396713525292) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 32438948806682) (lf 8855473106447699329120) (lf 32438948806682) (lf 32438948806682)) (node (lf 1859683) (lf 101164197412872) (lf 1859683) (lf 1859683)) (lf 1080949679992307723))) (node (node (node (lf 10268844169) (lf 1080987063388209163) (lf 10268844169) (lf 10268844169)) (node (lf 125905692565667) (lf 981890277923356730) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027628456416746422278) (lf 1130512368053829652) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1080995317645164718) (lf 101165405372442) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10134659219) (lf 8855301930079440338968) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577741) (lf 8855446067257749012544) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 134701181108260) (lf 7449862223) (lf 7449862223)) (node (lf 69826908110942) (lf 891820490707484740) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 101715631349909) (lf 9150485866255372320796) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466515) (lf 9150666036628746534988) (lf 1466515) (lf 1466515)) (node (lf 50033349713947) (lf 16443293766) (lf 50033349713947) (lf 50033349713947)) (lf 3211569)) (node (node (lf 10671579287) (lf 1035922479409578028) (lf 10671579287) (lf 10671579287)) (node (lf 4362584112) (lf 1080990361923174502) (lf 4362584112) (lf 4362584112)) (node (lf 130307497681093) (lf 7453178237092054122508) (lf 130307497681093) (lf 130307497681093)) (lf 1026919677798285323)))) (node (node (node (node (lf 1335429) (lf 8456192011) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 864790091615698996) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 1130507969201946632) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 6125039689778361270292) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479093893) (lf 131949851967499) (lf 112710479093893) (lf 112710479093893)) (node (lf 15503515811) (lf 1035947767908483130) (lf 15503515811) (lf 15503515811)) (node (lf 13490512009) (lf 16442900502) (lf 13490512009) (lf 13490512009)) (node (lf 811091) (lf 891800694129475616) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 8265123213309972791320) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 9150503904843137646664) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 1130507971483648042) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 13154189380) (lf 3178761) (lf 3178761))) (node (node (lf 87421711769747) (lf 8855464061865049227292) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819259543) (lf 1117009263874359380) (lf 12819259543) (lf 12819259543)) (node (lf 14832804045) (lf 5682227753418909384712) (lf 14832804045) (lf 14832804045)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 1117002666804314119) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671624741008) (lf 8265123228703135580212) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 55531042021443) (lf 1103475376589717516) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076604459) (lf 6125039690877872898070) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 7379508360984463310872) (lf 1695889) (lf 1695889)) (node (lf 96768164659336) (lf 1117019159478976570) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410416439491) (lf 1130525562596212762) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007269) (lf 12349390886) (lf 2007269) (lf 2007269))) (node (node (lf 7822230220957885309060) (lf 1035911485635477528) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11215908654132681342992) (lf 1026930673317609544) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1827015) (lf 16845766704) (lf 1827015) (lf 1827015)) (lf 3178773)) (node (node (lf 17594132365324) (lf 9150395803058917769260) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711622809) (lf 1035947769519194202) (lf 16711622809) (lf 16711622809)) (node (lf 1008928926708908190) (lf 720650714149552136) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1116976279532273688))) (node (node (node (lf 1122439) (lf 1008926169741606923) (lf 1122439) (lf 1122439)) (node (lf 15235113123) (lf 1035926877456089140) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 1103472078591655956) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826572574823) (lf 122055857782806) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715085) (lf 1008889885857628184) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 8265096213702441074752) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 1130534359092019232) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056413) (lf 909828291610361904) (lf 2056413) (lf 2056413))) (node (node (lf 18143619768329) (lf 810733703289798684) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686353) (lf 9150566957436944203852) (lf 16174686353) (lf 16174686353)) (node (lf 15101239497) (lf 16443228222) (lf 15101239497) (lf 15101239497)) (lf 3277089)) (node (node (lf 4228128799) (lf 918828890439909420) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956063) (lf 123153758896224) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504023779) (lf 882780300735184904) (lf 15504023779) (lf 15504023779)) (lf 900814488306286599))) (node (node (node (lf 106507) (lf 125351439925259) (lf 106507) (lf 106507)) (node (lf 15369347237) (lf 1116998268757737530) (lf 15369347237) (lf 15369347237)) (node (lf 13490512067) (lf 1130525562193559572) (lf 13490512067) (lf 13490512067)) (node (lf 1974385) (lf 130852219371546) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 7822320290746845429784) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693907596) (lf 8855464081656258527296) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 1103478676869480486) (lf 14966972615) (lf 14966972615)) (node (lf 17249018097) (lf 13289062470) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416393365) (lf 918820094346887196) (lf 12416393365) (lf 12416393365)) (node (lf 29140413874196) (lf 8412724220483030745172) (lf 29140413874196) (lf 29140413874196)) (node (lf 50033282596890) (lf 138001997692998) (lf 50033282596890) (lf 50033282596890)) (lf 3277119)) (node (node (lf 14966579351) (lf 1080958476085968940) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389089) (lf 1080990362862747750) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099004218327990436) (lf 87970325725196) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1116991672695062580)))) (node (node (node (node (lf 1597575) (lf 981890277923356683) (lf 1597575) (lf 1597575)) (node (lf 106113677910169) (lf 8265042163909842763828) (lf 106113677910169) (lf 106113677910169)) (node (lf 13356277955) (lf 16442785800) (lf 13356277955) (lf 13356277955)) (node (lf 130857387475110) (lf 87970862596116) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 918820095555379332) (lf 7379400274593406222360) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879637157) (lf 119855223881786) (lf 11879637157) (lf 11879637157)) (node (lf 58829174317131) (lf 1130534358420930582) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056437) (lf 10738270240) (lf 2056437) (lf 2056437))) (node (node (lf 117108525703317) (lf 981868290106933272) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 8486457146985404858440) (lf 16040452267) (lf 16040452267)) (node (lf 5704925204) (lf 16845717546) (lf 5704925204) (lf 5704925204)) (node (lf 3293449) (lf 130855172161606) (lf 3293449) (lf 3293449))) (node (node (lf 981871590655615122) (lf 8855473069064303984668) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954128022) (lf 1117009264277127252) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332690034767) (lf 828743704423596040) (lf 53332690034767) (lf 53332690034767)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 1026932871938015243) (lf 11074084997) (lf 11074084997)) (node (lf 2885984291) (lf 9150566944242804670516) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 1130507969470382092) (lf 55531042086981) (lf 55531042086981)) (node (lf 60480320782378) (lf 720658410730946582) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1433759) (lf 8264952076524132401176) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 8456585274) (lf 1400875) (lf 1400875)) (node (lf 119860459299010) (lf 1130494776672829472) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121147495) (lf 11140923430) (lf 8121147495) (lf 8121147495))) (node (node (lf 1252013892092182534) (lf 9150666008041444212760) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11879702701) (lf 1035937872572366920) (lf 11879702701) (lf 11879702701)) (node (lf 14966907031) (lf 138001461477438) (lf 14966907031) (lf 14966907031)) (lf 3211543)) (node (node (lf 121506572230797) (lf 94565114003500) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622837) (lf 9150666044325327929434) (lf 16711622837) (lf 16711622837)) (node (lf 6510329888) (lf 6494019600652427411464) (lf 6510329888) (lf 6510329888)) (lf 85765799510027))) (node (node (node (lf 1122313) (lf 119853881704459) (lf 1122313) (lf 1122313)) (node (lf 55528894275619) (lf 1080962874132480052) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 1130496974890811412) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324303) (lf 87971265249306) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879587985) (lf 1080947480969297944) (lf 11879587985) (lf 11879587985)) (node (lf 26941055082509) (lf 9150539929242110165056) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 1103478676735262756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007277) (lf 108863462883376) (lf 2007277) (lf 2007277))) (node (node (lf 84122774184073) (lf 7822284264148849655836) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959857203) (lf 8486529206778466173004) (lf 3959857203) (lf 3959857203)) (node (lf 14295834777) (lf 1103490773510832196) (lf 14295834777) (lf 14295834777)) (lf 3227943)) (node (node (lf 6375596059) (lf 8265123224305089069100) (lf 6375596059) (lf 6375596059)) (node (lf 96114251527134608856825886) (lf 8855473108646722584676) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007331) (lf 122054918258696) (lf 15504007331) (lf 15504007331)) (lf 94566456066055))) (node (node (node (lf 1155085) (lf 125352782102539) (lf 1155085) (lf 1155085)) (node (lf 99517413499013) (lf 1026930672914726970) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 1130488178931875862) (lf 15503794375) (lf 15503794375)) (node (lf 7584202800) (lf 828759099197227040) (lf 7584202800) (lf 7584202800))) (node (node (lf 1220629) (lf 8855337958876459368472) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 8855473088855513284672) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1130511269750145062) (lf 1728595) (lf 1728595)) (node (lf 17248952513) (lf 1071967774337515594) (lf 17248952513) (lf 17248952513))) (node (node (lf 12416393353) (lf 8855392004271011168284) (lf 12416393353) (lf 12416393353)) (node (lf 1098979476296319140) (lf 9150593983432754987092) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029675210) (lf 1130525565817438282) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211591)) (node (node (lf 53328528793629) (lf 1080958477025542188) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197744801) (lf 136347898544234) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029942616135) (lf 828759097855049740) (lf 61029942616135) (lf 61029942616135)) (lf 105557411708939))))) (node (node (node (node (node (lf 286727) (lf 125351036928011) (lf 286727) (lf 286727)) (node (lf 53328528777233) (lf 98963160514612) (lf 53328528777233) (lf 53328528777233)) (node (lf 869299194036617376) (lf 1130488177992351752) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 65428391780423) (lf 7453340366678639755276) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000834017446539126980612) (lf 1117019159478976523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1368103) (lf 1117004865827602490) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1130500273559961622) (lf 1646665) (lf 1646665)) (node (lf 132507124990128) (lf 12349341728) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 46732801155093) (lf 8486421091800106762264) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 105561572851776) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 1130525563401519142) (lf 1745107) (lf 1745107)) (node (lf 3219847) (lf 108864402407486) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 8855419025868775440412) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819308723) (lf 9150611997831264501844) (lf 12819308723) (lf 12819308723)) (node (lf 15101305051) (lf 2056296) (lf 15101305051) (lf 15101305051)) (lf 3195211))) (node (node (node (lf 1089541) (lf 1116998269764829248) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 8265060178308352278580) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161600707) (lf 1130484879725854732) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 12349243412) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647185) (lf 9150287705672744402968) (lf 647185) (lf 647185)) (node (lf 12416508041) (lf 1117015860944044090) (lf 12416508041) (lf 12416508041)) (node (lf 99739700883462732043010058) (lf 1130500273828397082) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 101166076461092) (lf 2056403) (lf 2056403))) (node (node (lf 117108525670533) (lf 8486529178191163850776) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450033) (lf 8486484168583169130568) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 138001058758704) (lf 14832804037) (lf 14832804037)) (lf 3293453)) (node (node (lf 18143888236565) (lf 85770363551772) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515701) (lf 8486529214475047567450) (lf 1515701) (lf 1515701)) (node (lf 12913288357382577569822) (lf 675614717875765256) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 900803497418096664))) (node (node (node (lf 11074183301) (lf 1026937269984591883) (lf 11074183301) (lf 11074183301)) (node (lf 11476967587) (lf 8855446060660679245876) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 16845471756) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676941) (lf 882806692101259286) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140957193) (lf 9150395792063801491480) (lf 1140957193) (lf 1140957193)) (node (lf 90068884478223274941366282) (lf 7822320312737077985344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167988748) (lf 1130511269347491872) (lf 5167988748) (lf 5167988748)) (node (lf 991350) (lf 999900283755282474) (lf 991350) (lf 991350))) (node (node (lf 10671562903) (lf 7527082315773431414812) (lf 10671562903) (lf 10671562903)) (node (lf 12953460909) (lf 1117002666804592712) (lf 12953460909) (lf 12953460909)) (node (lf 1745049) (lf 16443179112) (lf 1745049) (lf 1745049)) (lf 3195163)) (node (node (lf 990879889489084564) (lf 864785693569187884) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34088820293674) (lf 8855464099248444571744) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101304993) (lf 882806691161735176) (lf 15101304993) (lf 15101304993)) (lf 981870486713761803))) (node (node (node (lf 9731907717) (lf 1035951068658057312) (lf 9731907717) (lf 9731907717)) (node (lf 12148056227) (lf 1116991672091082804) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172895966150788) (lf 1103489670777962516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192058031) (lf 96767358402586) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812127763) (lf 7822284261949826400280) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292621) (lf 9150566950839874437184) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 16443015204) (lf 7449731147) (lf 7449731147)) (node (lf 69826975227967) (lf 12752191550) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10268893321) (lf 9150449837458353291292) (lf 10268893321) (lf 10268893321)) (node (lf 12148170915) (lf 9150621000632472748108) (lf 12148170915) (lf 12148170915)) (node (lf 1117015867118911640) (lf 134703328591940) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3244331)) (node (node (lf 10805829783) (lf 1026915280154820652) (lf 10805829783) (lf 10805829783)) (node (lf 105565935485086) (lf 9150666049822886068324) (lf 105565935485086) (lf 105565935485086)) (node (lf 57181383442468) (lf 828744804203675660) (lf 57181383442468) (lf 57181383442468)) (lf 954862082686615563)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495383047) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 8043645206227906461748) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027619828400288) (lf 1130496974085505032) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 4353927054535982596134) (lf 82473304375316) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 112710479126669) (lf 131948912394247) (lf 112710479126669) (lf 112710479126669)) (node (lf 1324114368627269638) (lf 1117009263874179130) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57729259970569) (lf 1103490770423824406) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 107762877497376) (lf 974947) (lf 974947))) (node (node (lf 86321931657363) (lf 8486457120597125791768) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 7822338331533634011208) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 1103478677137915946) (lf 1794259) (lf 1794259)) (node (lf 3293443) (lf 8191246189211708604484) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 8855446047466539712540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819308695) (lf 9150621005030519259220) (lf 12819308695) (lf 12819308695)) (node (lf 15101305045) (lf 1130534363252768862) (lf 15101305045) (lf 15101305045)) (lf 3293535))) (node (node (node (lf 4630585349) (lf 1008916276754251848) (lf 4630585349) (lf 4630585349)) (node (lf 7084274890716363292816) (lf 8486457135990288580660) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8338874188302428700867) (lf 1103472078054785036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 111060607123476) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187975) (lf 774702705905336344) (lf 1187975) (lf 1187975)) (node (lf 12416589961) (lf 125352782102586) (lf 12416589961) (lf 12416589961)) (node (lf 113813212455107) (lf 1130512368456482842) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 8191246171619522560036) (lf 1728691) (lf 1728691))) (node (node (lf 7822122132367603810436) (lf 1026904286380720152) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446957) (lf 9150593976835685220424) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827027) (lf 1130512369932877872) (lf 1827027) (lf 1827027)) (lf 3260687)) (node (node (lf 17594132414484) (lf 7379508371979579588652) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953526425) (lf 1035947768177016922) (lf 12953526425) (lf 12953526425)) (node (lf 15101321375) (lf 828750301493461000) (lf 15101321375) (lf 15101321375)) (lf 1035911484024225799))) (node (node (node (lf 188423) (lf 1080980466318344203) (lf 188423) (lf 188423)) (node (lf 12013854883) (lf 8855464075059188760628) (lf 12013854883) (lf 12013854883)) (node (lf 125907840344261) (lf 1130485979774369812) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129856929895) (lf 107762206408726) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 918817891968040984) (lf 3288473609) (lf 3288473609)) (node (lf 11678351531) (lf 9150485886046581620800) (lf 11678351531) (lf 11678351531)) (node (lf 112713566560397) (lf 16845635616) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056411) (lf 1071950177185366058) (lf 2056411) (lf 2056411))) (node (node (lf 1253401) (lf 8486313007608072929308) (lf 1253401) (lf 1253401)) (node (lf 132503030833297) (lf 1117002667207360584) (lf 132503030833297) (lf 132503030833297)) (node (lf 2040009) (lf 1130511271360757822) (lf 2040009) (lf 2040009)) (lf 3178785)) (node (node (lf 1302559) (lf 9150485875051465343020) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 9150621011627589025888) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 1071957875511640072) (lf 6913040483) (lf 6913040483)) (lf 85770362912779))) (node (node (node (lf 13490069641) (lf 1117015861950873696) (lf 13490069641) (lf 13490069641)) (node (lf 125906229436579) (lf 1026926274868150330) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217785703672605851654) (lf 1130514567077117972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957436039342) (lf 7453340374375221149722) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10403094675) (lf 9150449835259330035736) (lf 10403094675) (lf 10403094675)) (node (lf 130303739076749) (lf 9150593972437638709312) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 137999715991588) (lf 13893198023) (lf 13893198023)) (node (lf 69826908110910) (lf 13154844740) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 10805780629) (lf 900805695837372444) (lf 10805780629) (lf 10805780629)) (node (lf 1482805) (lf 1117004866230616140) (lf 1482805) (lf 1482805)) (node (lf 51683154083914) (lf 16845946950) (lf 51683154083914) (lf 51683154083914)) (lf 3244337)) (node (node (lf 12819095707) (lf 8855473077860397006892) (lf 12819095707) (lf 12819095707)) (node (lf 4362584096) (lf 1117019159479009382) (lf 4362584096) (lf 4362584096)) (node (lf 125909316706469) (lf 84671790792716) (lf 125909316706469) (lf 125909316706469)) (lf 98963160465419)))) (node (node (node (node (lf 1597573) (lf 900825487650652224) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 9150449850652492824628) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 1130511267736879112) (lf 5033746499) (lf 5033746499)) (node (lf 130857387704518) (lf 828750302298767380) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 112711552835717) (lf 6641530511643681980440) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433767) (lf 119853881704506) (lf 1433767) (lf 1433767)) (node (lf 13490495625) (lf 16845553686) (lf 13490495625) (lf 13490495625)) (node (lf 811059) (lf 111061412429856) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 8412697165899917639704) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 918844283602698312) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1130511270018580522) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 111063962566726) (lf 3211529) (lf 3211529))) (node (node (lf 120407194837147) (lf 9150611967044938924060) (lf 120407194837147) (lf 120407194837147)) (node (lf 12013854871) (lf 116556689129556) (lf 12013854871) (lf 12013854871)) (node (lf 14832803997) (lf 5903588682303826657288) (lf 14832803997) (lf 14832803997)) (lf 3309935))) (node (node (node (lf 4630814725) (lf 1117002667811340360) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671490523280) (lf 8412697181293080428596) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 46734412161093) (lf 1130496974353940492) (lf 46734412161093) (lf 46734412161093)) (node (lf 58830516477995) (lf 828750302432985110) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302663) (lf 7527082313574408159256) (lf 1302663) (lf 1302663)) (node (lf 101166211170440) (lf 126452293746746) (lf 101166211170440) (lf 101166211170440)) (node (lf 981897982156300482) (lf 137999044902938) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007253) (lf 101166210678822) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 1080947480969691160) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 8855464086054305038408) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1826967) (lf 1130525564072607792) (lf 1826967) (lf 1826967)) (lf 3195157)) (node (node (lf 88521223397525) (lf 864785690750566444) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526453) (lf 1080983764853407834) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 828752500516749320) (lf 1843297) (lf 1843297)) (lf 83571944439832))) (node (node (node (lf 1237127) (lf 1026940568519524363) (lf 1237127) (lf 1237127)) (node (lf 8338730055520019054755) (lf 8855473082258443518004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 1130493676355878932) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856897071) (lf 10067181590) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456909) (lf 1026904284635545624) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131685) (lf 8412670166292385923136) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 1130494776941264932) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105589) (lf 12349472816) (lf 2105589) (lf 2105589))) (node (node (lf 18143619751945) (lf 918820090991296540) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607889) (lf 981896877409255500) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950549) (lf 16845881406) (lf 16711950549) (lf 16711950549)) (lf 3178789)) (node (node (lf 6375612447) (lf 8265096202707324796972) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705583) (lf 9150666047623862812768) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789635) (lf 108860778528776) (lf 15369789635) (lf 15369789635)) (lf 1008900880973791243))) (node (node (node (lf 221195) (lf 1080989262411497483) (lf 221195) (lf 221195)) (node (lf 12148056197) (lf 105561572507706) (lf 12148056197) (lf 12148056197)) (node (lf 127007083520195) (lf 134700107366420) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856913457) (lf 1071941381092343834) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161207443) (lf 8412616101106624823320) (lf 14161207443) (lf 14161207443)) (node (lf 1062944631225090188) (lf 9150611986836148224064) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 1130500274633703462) (lf 16040714439) (lf 16040714439)) (node (lf 17249018081) (lf 999907981276201030) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715631349897) (lf 8043735265026314502172) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557064724) (lf 8486511196778003169364) (lf 3557064724) (lf 3557064724)) (node (lf 122610245066955) (lf 1103512763877933126) (lf 122610245066955) (lf 122610245066955)) (lf 3309887)) (node (node (lf 14966841503) (lf 1116987273641803820) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744825) (lf 1117019159881777254) (lf 141300197744825) (lf 141300197744825)) (node (lf 9003074083391570215076) (lf 828752500785184780) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1116991671687872523)))) (node (node (node (node (lf 1335443) (lf 1008911876090232843) (lf 1335443) (lf 1335443)) (node (lf 123708011454623) (lf 8486403092794760036404) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624713411) (lf 16845438984) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 720657311219318804) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 918828891648401540) (lf 8043483061248158040088) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416508069) (lf 1026943867054456890) (lf 12416508069) (lf 12416508069)) (node (lf 58829040083011) (lf 1130491477735243802) (lf 58829040083011) (lf 58829040083011)) (node (lf 2007267) (lf 130852622024736) (lf 2007267) (lf 2007267))) (node (node (lf 99516071190661) (lf 8412724187497681911832) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226791) (lf 8855392028460266979400) (lf 12819226791) (lf 12819226791)) (node (lf 46734747664404) (lf 1130525563669954602) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178765) (lf 122059347443786) (lf 3178765) (lf 3178765))) (node (node (lf 119857371906203) (lf 9150620974244193681436) (lf 119857371906203) (lf 119857371906203)) (node (lf 101167016493206) (lf 8412724223781565628506) (lf 101167016493206) (lf 101167016493206)) (node (lf 69825498701915) (lf 81372987424776) (lf 69825498701915) (lf 69825498701915)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 112157300195339) (lf 13221568645) (lf 13221568645)) (node (lf 2886000675) (lf 981883683269722164) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021381) (lf 1130511268005314572) (lf 55531042021381) (lf 55531042021381)) (node (lf 58830449360938) (lf 828752501456273430) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1695903) (lf 8412526029114077249560) (lf 1695903) (lf 1695903)) (node (lf 32438747504683) (lf 1117024657037197370) (lf 32438747504683) (lf 32438747504683)) (node (lf 119860593516738) (lf 1130496975696117792) (lf 119860593516738) (lf 119860593516738)) (node (lf 8523800679) (lf 130853024677926) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252017190694215686) (lf 1116976278928293912) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 132503030849709) (lf 8855473093253559795784) (lf 132503030849709) (lf 132503030849709)) (node (lf 122059885166742) (lf 138001998348358) (lf 122059885166742) (lf 122059885166742)) (lf 3227927)) (node (node (lf 88521223348365) (lf 1116987273641410604) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526425) (lf 1080983765792981082) (lf 12953526425) (lf 12953526425)) (node (lf 794656) (lf 828755799051681800) (lf 794656) (lf 794656)) (lf 864776894657298439))) (node (node (node (lf 9739988966106397196292) (lf 1080983764853276683) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528894341157) (lf 1116991671688314932) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172896167502018) (lf 1103478675661520916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 69826438324271) (lf 828755800259641370) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 792721505079361672) (lf 1116976278525132824) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 26391299309604) (lf 954868682575216704) (lf 26391299309604) (lf 26391299309604)) (node (lf 1062970472097415308) (lf 1130500274499485732) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007261) (lf 11812012080) (lf 2007261) (lf 2007261))) (node (node (lf 101715094462613) (lf 8043645193033766928412) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187619) (lf 9150611993433217990732) (lf 3557187619) (lf 3557187619)) (node (lf 16711852185) (lf 1130514570298343492) (lf 16711852185) (lf 16711852185)) (lf 3260711)) (node (node (lf 4228112407) (lf 9150566939844758159404) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719620923834398) (lf 9150621013826612281444) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1035953273856082082) (lf 9127657480) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 94566456066059))) (node (node (node (lf 42333143965709) (lf 126450951569419) (lf 42333143965709) (lf 42333143965709)) (node (lf 125906229502117) (lf 1080973869248479290) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893165251) (lf 1130491477466808342) (lf 13893165251) (lf 13893165251)) (node (lf 7584153648) (lf 792721502327144480) (lf 7584153648) (lf 7584153648))) (node (node (lf 29139004465171) (lf 9150485864056349065240) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719399) (lf 9150620994035402981440) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1130512369261789222) (lf 6107603027) (lf 6107603027)) (node (lf 17248821441) (lf 14899675230) (lf 17248821441) (lf 17248821441))) (node (node (lf 6789122479188201341064) (lf 9150539909450900865052) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1098979476296319124) (lf 1008922873220038740) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675162) (lf 138002266128458) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227975)) (node (node (lf 53328528793625) (lf 1116987274044571692) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288670369) (lf 1117024657439916144) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 909828289194442764) (lf 61029942616103) (lf 61029942616103)) (lf 109960223064122))))))
set_option maxRecDepth 524288 in
private def p32532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x312282bc1891b16347431a90558da61b44367856b20a32eec32a8685176d40e63448bbe96c7010c04d41899fde062442d8d1c911f02b4396870b0eba0a3a42dc31b059e0b4c1329038831307cc0c4853d1f56362c69a83031fde216c5b186352082328c4478d06a08301e4028823f20520b1c812c75b0f3e1d92447cd8b1fde06245b186350d9e1a942b58619175d216e03c853d0d9e3d6c7d58303111e19dc198885b196234046be81dd00a240a42768fac90b71b3c31a8d8320820144812885aa083139c6c1807920821c2c3ae90291a15413e114840ea0831cb405681dd1965223e29e8fab06062d8c27386350cc21e4c385875d111e341c0289028911f1b4c36886850d9e223c5db9029204b15ac6514b638d9e17ae7ad8d7a831307cc7d58d8b1a6a3fbc36986d10d4a187c82085eb03121a143bd418986061b3c81b833105822ebc03c90331a0a35bc659902909d606243ae477ba04a2fb22f5c1f31f5632cc3699041057a4144179825904ea413c03c877b1fde40cc352861f1b1634d436886890bd635ec4fe8b62a06319445da4b6383e63eac18186cf133a2fb45d88ab317ea023481780990cba3fe425d80c1206117ae3678635167a2ac45d78bed17b6061c33b85eb133610e404c8b62a0a7340460d9029019e3d5a828cfef0d4a187c6c586d30da21a24825504f9fb641047f786a50c3e34d46c586d30da21a2482582d9188d412e4f689f30ca227ba820cfef2096410468e504d808a027a820c31b059e41047ed504b8ef607cc02b86d11a3a0c6c16782d307ce3f6c00a838f01a601cc0b1840ea093032c16e8336a08f00e404d5037956e1944558499d8d9e2ec45598187133940be02b86d5205e01cc0b1815d038d40be36a80390076072a3bdd0371fb63ea48178d1c8e2300a4388806305161c5400687030ef611ba817c4871fde362c8178d34a08b139c2758d6a83131c2c0c490428e271e1405687130e651c463ac87610e061c4438a87831ffd410e39680aca0830c6c16782e9071e0ac281dc0ad0e521cb4381870b0e2a1dfc7ffcfff00c540de7f78d8b1a6a40dc81d503f815a11bc396903d8f361dfa818c1f31f560f9c1f4833b0ed61c0c3948759015a0a3c818503b871e0acc689831b05d20b3a81cc38f056540de243902ea06b1d843c88782a05f40bc819c05100a633fa817c303205d40c60c48ca2a05f34146b7902909d61d84388878308e140b6145902b84720b4a814c23f051540863059020a04f06fc117502585822aca811c6a9073d408620b8472a03f0eb4159501d803e0b4a80dc31b05a540667ee8cc0a02f17fc69c50158d9e139c2758d311eb634ba809c635082e15ac25650118b8a16d24fec6771b0d27be4f789f50cb627f2807cf5b1ae1403602f800102710ce619c80aca017020c19a90098e421e7c3b65007a00602b2802c79b0e7d2bf65858b030cb62bf2801c73f0f361cb219cc73106721dce3888772a003400465a81e118f940060ec81dd19313ffe002846e800f0c0c36783351f461dac003804f00a61c0c6428c910ec63d6c1638ffd8c6a324a7fdc07700f232927fcc0cf183d3fde65281d919093fd60df8f9a9fe71e7439d4c57834a069c04d804118ad3f1e0278fc69fe3013c01680cd02aa3e7e02f80ad1f3e1c527f7c38d1a853fb60688cce9fd70e346894fe98cee34823a5c7950e953f9e12682d29fcb02b4396870b0eba3e9a7f1c315068e0f9a7f0c2ff00a23ed67da80ac9fbf076409c431f863e0e7a7eec1b91f993d5619a8f5505113f6e3698fd985ea0be418d8fd49faf0be47eac24705a53f4e3ce877a9fa31e7c3954fcf83d20c541fc83e69f6b3ed43984f958da23e527e6c6cf033d3f2e381871500bd3f260f483f507cd3f1e0738fc5815a1cb47e1c70b1f831cfc09d4fbf83de3e327dec7410f2a1d7a7ddc13900be3ee639d879d0e293ede3a1823f1f6b0a247d9c7110ec13ec62e886389f5f3d6c29f4fad8ec202b438887309f571b3c7d24fa986360b3a7d3c23f05113e9607a81a29f470cd47d0c0ad0ed63e7e3ce87289f3b06940d381a918f631347cdc04101353e6636784e909ca3e5e6bc8f5b1b013e5605980db081e0f9a7c9c6bb0ddd3e4614c86189f1f1afc3774f8d8d9e068a7c5c6bb0d893e261918673017e0f9a7c3c6d30da23e161a9868c9f0718cc361424f849e09443584f678b323d9a7c0c351081d3dfe10285ba9efb05241cf408f811e137a7bdc6bd0c561b0a7bcc187035d3dde35c836506fd3dd61b580249ee71acc37a86cc9ee309240124f6f841e0fba7b6c0f90d610d161ab834501853dae00f80210bbd3da618e82cc9ecf089404781c89ecb0c641664f638b2a191c22b84d49ec3004c01084609ebf0c6c1664f5d86f203c40964f5b89de109425f4f598d720edc1be4f57866e3d563ac8f538f3a1daa7a8c0b5017e08c27a7c05501b205ac0394f4d82763d2e3c08f498f2a1d027a3c0bb00490926124824b0d613d1627884be9e8713e40614f418b22136a79fc0d900aa05e424b8072846f164426f4233846e02c41194f3d81ba0d6279dcc1b0ad63082141c6b904f217e2137c28304de009279cc6a70d423cde2cc86e29e6b12842b74f33894218f2798c5910dc53cbe14c839e9e5b12842ba450d8a1614340124f2b8d8e1a4c1b84f29865e19fa793c32f05bd) (ReplayFast.packedGroup 6 0x301a7abc6d10da613e43b7478981ce0cb2253cfa91eae409c193818906461aa436886d3073e07cc1f383e9094e13dc3b7c68d0cdd129e7d58ffb1a4240cc3b780c5014e032c68e905309e613e47fc8d05188e32cc6c18d7b1ade3e9c01c809f082e15ac3b084c10f221e2425350538d4a414630d86729a430bf417f8cf28edf40cc19a876f0f361d746908fa719f134868198cf31a320a3c3008d20a09713e42da5027864e06241918fed1f0f0a647c3866a9fdb0a647c44f579f520c9c7ab818906463f241c78707017e073c0f781f70ce619bc7fd867505321b3c3528c8319e632f4683861b009e0bf40688f5b1f421394680466189d213943304fe181de3efa7cdc0b11f3531467f08c51184e069c6154c51835a06a46284fe198a6327c0d58c2c9eaf409c81183231f923ea47f6832305fe0a1c02886a50e0e02fc0fb86730cde19d40f7861b1ff611ac7ab8fa11aea139468f4f5786460bfc028823f1fc21384339866f0bf619d47ab9028a04f408c19181cf0e0d408e19381889fef418c63e81d118fd27be4f79055186d35d63678d1b1eb634626afc23f0c160a42685c79b0eb933be6428c5d181e2fb60a9813893df0b7416c8cda90b71d4c38cc79b0e311e4e3678c1b1eb630623bdc05120a11c2e0aa82128e071b3c27384eb0cc334047ad8cfe865b013c83341899fde34140c48fef0d520e7c0288661065a06246c58d3506063fbc36986d10d4a0ec438182ad0d0a18643858c93183635fc33b85ff126205546658fc90636346c3bd90528e170ab412c86cf1eb6181c385904b04e227f45598a570e230d741b8470b8d9e3d6c30387931ff20c0c3858677206e0b04690470b876201445fa888312621dec32e8c0f1a323214690906502a6123465f8c5d0e2207a47e483f5186e02cc81347038cc20cb40c48d351fde362c36986d10d4a1a1430c870319ca33bc3c986770bfe0bcc66d877b20951c0e352869d0da617cc15a83b10e161c0c3c982f310b619dc3278d2105ae412a42dc9ef05ae0b7468c8c371a42182c069803917ba027c2f184cf1a2d1e4e367831b05a6008c25f80bf0e0f0eb41f347038476014418186d30c0635fc383828b209619dc3ac82f30e060c6c3b58609066e0344665470b80aa1b3c7ad8d7f0e0e19dc2ff89ef17ba3f6c2f180d30072357c24980728e0f0b5416b8fa91a3519860c48d8b1a6a3fbc330905f190519867f78d35065a362c36786a50e163d6c30f86610da61b44342885a8cc33fbc35286cf1b1634d41968d0b03121984027870b1eb6187c03c8303047e3e9c3ad87070eca0b1c36986d10d0a41c482e832f1aea182c5f6470b8da61b443528d010d0a186482e8d7e8cc3362c82b86611a36340418d82d30c120f9c11c8ccb039e07dc0f780d11afa32c427680771fc119860278d8b06061b3c3528f5b0c3e408c060831b097e33cc68c802109d6182c7df8afb10fe0a3c7fb875d0e161cb43c980ad06661982811c6cf1eb61a9c81183e6a0af1b3c6498c8506360b4c1f38023017e12fa685c1891fde342a811c1f70a7d342e1d6902298971b3c5b2cf5b1add216e3678d011a163d6c33b8cff0bfa2fb2198c0d1019e3022196cd351fde362c42d905716ca18d462580d1065a0fd4835432d9896216c5b2823f1b1618d4028807b1a6a0c0c36986d11f4e1d6c3838765058e0cb419886851605312e6c58b650c6a418482b885b09ce01ec69a83031fde41a40e781d303b241bc16c906b07ea1b4c36886a50d0a1864838832f17da17fc6258fdd196d41c657d8afd0caa2c1a837c23f00a20b1c836c7650e0e1d6c7d3506b8da61b4435286850c3241746695069847e3f82832c05103a602b4396870b0eba1ca4381871502aa017c0018d210bfe0a2a5b2cb6520c9419e056872d0e161cfc0a050659f5234725b2d06120ae216c0288d8b09ce01ec0c48d3506061b4c16a8fdb16ca0bcc1568d21181e19dc0678fa1039e074c7fb8fdd197d2d967ed906110b6362c273807b031234d47f786d30da21b3c352831b05a6182400f82391f7e418c7f080d1193e1a1430c8cd30cee17fc5d8899d17da128404c8b64a0c7074c0ec8c9ea0c3216c6c584e700f6062469a8fef20c2321418d82d30c12007c11c8c7f1f7e034463e81d11fc1418631a905f8da61b4435286850c32326c82ec6770bfe2fb282bcfef0312408a82ac2d718613d3e01d8f4e90b73fbc42d8cf8a0a300ac02f485b9b163fbc69a83cf10b632f41fa86d30da21a9434286191a1619dc1f78afc90b7362c7f78d350312216c67986351906013c273807b06061b4c36880d103a61a1468586771f420b5c66b82ad076230340aa893690b7320c02784e700f60c0c18d82cf05a60b5400f8fbf194607643048cbd01a23e8433b8d0a8c131aa47e4839e83133fbc42d81888c0734043058d6a831306247f786030c12414468047218f3e1c827d0cfa1066d41467f78d8b0d9e3d6c67f85fd1a1518266c581890c061b3c2ff86091eb635fa304cd8b0c0f182c2ff8d748c0b1b3c6518cb10c163d6c657460383e63eac0c48fef1b16180c65185ff196d180e6c58d1d03123fbc1e786050c6a4154683853d19fe181c301863520a118166c58d1d0c6a06241e786090c0a415c828d0510ada1bc434d83c51579414636986d10d9e414282dcd6f0a7a360a82ccc410a7a)) (q (ReplayFast.packedGroup 6 0x1e443b082890012000c7dd500d809a1c743a1900ca11f13b47cc42879f5607bc3548287074542366658f5b199104fe3a081cf009a055409f4fcb9f961ca2845c6cf09ca13a46498f5b1921422627280ac9fab063483b90050e913f4600780ad1fa21c123b4c7910ed1337e66f8fd51a21421e18b8672a10b421465c42e5848e0b92842c3c31a45420e25f8d3087b7076c03b83daa103091c17a47858ef21e123bbc2e7059d0f6e1ed818d0eee1e443a6507f862e1a0a52ac0cd018e32f452a8c32a0fb03940718ca31f56320a172c2e505a12fee0a98bfaa0f7216c1094ab18d4a2ac283cc3c303191c6638c8722a0ef039c09c507587860b12839c1ef20df0c541f34b5d974e12845ae506d80f20b12835c15f015941a633290558da21b4c3414fe783ca07327c3c3d107d93d4e18882d29a4f013406681d3042604e48028752984f1b3c0cf86d51f1a03bc0e6807d1f56309c6278bfb82ae31fa393c7690f221c9a5b1c0d705d62d8a57dcfcf194d0c66126831905a52bce2458cac82bf1e54397415b8da2057c0ad840a955713fc28e49bd8e6202b2457cfab19511cd61ae83728217042c39a88af137a32ca4fcc4bf1aa527d636886d30edd26f64de8d5693db0b4c68a49bd9f561aa436983a3073a0a5c7f3829f075a0bcc4de47638ec63d4c19a49c786ba0f324dec9bd13f20f444e349e7875a102249bc6a9074522be39a8d2719651cd608586a90e6a29744f388af1f5607bc38383e7073e0d1c1a9829913ea19ac82a89ec92530fcc65448af8216279c39a8a5d0d3a1b44457834707e60d4c7d489f5194a24a414c86cd196e27b431389f69253328c18290410bf641ca457c10b0e6a3f3c64f8a5d0d3a1aa435286d307ce07cc63e8aab073e0ec415482af0766301c65b85f302aa24a44578939069618b449b4aab94ba0f9c0fb8cb503e631f40e78fcf193e0a741528fed1fce32846038d8b194a3fec27683091fe1279e39a8a5d0d3a1aa435286d313f20d2c1a38bfb07ce07bc0f98af315f60e7a39ac7350d3a1aa435286d320d632ac4f3834b15560f445fd8af307362bee14e8299196e17cc5f8862117c92bce34e86a50da60aa41d98cb70be62ff43168be4955741ac4f38347067a0d2c3548af305320e6c5558cb695e719ac8388cb893cf41ac65587350d3a1aa435286d313f20f444e38353075a27d41cd829d053232dc2f989ed0c42279a555c6a50d3a0aa436985f315560a8c4e38af306960cf4581862115622bea555c34707820d4c4fa89e70c5a27da39ac6a9137a0d2c1a3833d15721cd48348aaa9563186430d84f70cdd2aae34e86a50da632a415483b3196e17cc55d862d15551cd61f381ef1f0d042e354810b157a1cd48368a5d20de3eac0f7870707ce0e7c1a9829915722ac4839c66b20a941be836873502163e1e6548fcf193e0ec4157838f1f0e236a836c73502161a7435286d320d632a41548ca10be62aac12f83a7140d41ae35490699f560e747d586a910130a8c1d1473582161a7435486a50da61cd44048fab20ae41a41d183a7053e281c66f85f304be2aaa834d05720d20eb453850698da21b4c197868d157120266548ca702161cd46558abd05aa1b3c368906b016602f4060880919420b5c16e8ca518560b4418e80151972026c3758cb50b6a41a455c832f14e208a420650698da21b4c344480982161cd416a829f06c6328c6558ca70602202c4049069194941ae180810b1016202416a82cf194a0b5c650829f194641a611f906d05951cd616a8fa914ba349c6528ca907623f241c7873511b6327c7c3cc7d02aa301a693ca5d03de3e1c3838d269a7b34f414f82a319c20b5c69450679896354a832cd5309ce356a1b1c24705a10afe16882cf003e02f47c6410b821632cc7d583cf0d520d8c1e882bf20ae417e14f83a2a0af3eac354839c857f3eac354839d1f560afc1b14a5583ca3f7215fc69d0d521a9436983a3075a0ecc14c8b050be62bec35d82bf15e50d8e34e86a90d4a1b4c1ce83a307660a7c14c8bfd0be62fc435e8be5057f188c362410b8d3a1aa41e483cb06c60d7415f810b14c20e9c1bf8a551fc23eac1ce4a558d5232ac52e905707ce07cc7f7839e8e6f3fd4207410b8e6e042c52a8c0719521cd615782ad194e0b5c650410b85aa32ac60a8fab1916417c61e80d3208e41840dc8c65198a05447d58c8b01a6411c0dc8cc503a64184632804f02721cec3a0879d0f2a1cd43af810b1f4e00d467d82a119c1417e16d82d919c20aac69447378d9e417c6558fab1916419466281e503463f740778c3d18ca031c0a98736a0cb3eac64580cd02aa1cda7d5c1ed1f551cde831804d05aa017c38a87170f3a1e7c3ac87371f4e33ec0858c3d05b60b64670829d1a51042e367906118ca042c0d2819f034202c4009809aa0c31b3c83050638d9e00a40158c3d18ca418607781bb0341417e026807914ba295482b83e7039e07cc0fb81e918fa32d464f80cd02aa04e43a087950e5e02b482ec4e909ca312c6585057875a32a252aca5d03de3e1c52a83e694bb0c8c18a818894ab07bc7d58fe10d3a1aa469a835306820fcc1bf839f053229743358a5520ab19546c54f8783de3eac354832703120c8c38383e71f0e0e7a7fac0d51fe9309e0aa815318a63f746135027994a18d46584f95816203647ca4f3b9e76) (ReplayFast.packedGroup 6 0x4fc65a8077039e02fc02686cf015a1cac396879f0f361d943bf82cb0c6a35f47ad84bf1ae2104420f860b13db321c6b246e5827e32d403b81cf017e02f405b804d0d9e0b4c0118239048e12fc6758d7d005a139c20d80ad0bf6182c3948d710f3a401a330d02b050e079c0f981cf009a1b3c36884ed0cc210343728c2b00ee02b4396879b0efe424c4f68cbd19f6340467b86eb214127b67da86d103e6079c20680bd0d9e08e411d89ed05a6337c3758cbf1a3642861f5856b15d13ed627681cf1f3f013403b8fb498571b4414381f303ce1034276813f039e02f46518cab193e329c65286eb07d60b4c41582391f3d1b96368828703e6079c330840d09da04fc0e780790dca328c6558c9f194e08fc1f58f9e8cc313b4815813f039e02fc02686cf0cc2042c6518c2b1ff6329481380ad0c6a3d6c25f872d0c0a32bc208841f0f3632b43bf8c86985704fc0e780bf017a02dc02682d30eee008c11c8c2b00ea00a4056841b0e5217ec305879d195e401e38a90068cc313b4815828703ce07cc0e7804d00ee02b4396872f0f361e543bf878d0dca424c3308cc5213e332a330c4ed2056073c0268077015a1cb43cd877f0dca424c39787950f1a1ca43ce871f050e07cc05e90a30dd642842b58d1b059e1ddc16a86611885428e03b80bd1a2a0b3c3bb82d50cc230f2850c1cf0b4d427e375856b0b4d424e05f80bd009a1b3c24d84bf0046104420f82d31a2e33cc84f8d748dcb13b481581cf009a01dc056872f0f2a1dd4395879f0f0e0a1c0f986cf0d4a1b947ad861f2125427e3058c86a1270a1c0f984ed039e013403b80ad0e561e7c3c3872f0f2a1dd43728d570dd60f0c55b8c4b211b182c68246e580ee13b40e786cf211a354c2b58635152e2eec25683c508331b9420c508d8dd60f0c1f04fad8d9e3eb4662507d8c6a2a5a815c28703ce42727d6cccb078618d42b58a9688373eb41454287850e325a20cc41908361a6a806c1f503ee24da7eac6cf09ce13ac8464f9f861a013406780ad0e521cb43ce879b0ed61d7419d828b0cea193c2fd90708e870b4c65f4287850e04dc09f80bd1faa1d0c6558609193d335e0f581f719891d0e7ea8cd71f3e1d0a803c485090e018a3a1c9ed01ce073c02690070e860a22803c0bf017a0bfc182830d1a5234546ad9007059d3e7e66b8287026e02fc05e86091f3e0bfc182830d198232fc66a8fa9200f0d2c33747438ec21e443a181409fab04dc35483cf07453f0e16a82c49f3f039c0e7804d02821d043ca875f2055335e1438137017a1aa465e86090745295602690068e77039c03b8fd480c304fc65580e702aa03340e7804d00c21c543ce873b027527b605e8239047e27b2032c04d00c90f7e7e18748850f05540668137027e073c0268a5507be328c03b90770e761d043ce87950e2a1cbc14380ad1f3e335c803c02d00bd3e7e06680b1009a017c013802918662d8c04d8cf705d23482330c02920f90a1e3548661050d0f7e0aa80cd027e073c84d83df194e401c65082e51f3e3292803c155019a04fc0e780bf017a013411d8fbb201a0c343c88cb90ec2424a1efc1cf21360f7c0aa80cd009a41dc39d879d0e2a401c61d802900bd426e0aa80cd05fe3eea803c04d02aa073c83b87410f2a1d7c39d879d0e2a033405f80bd200e3eec02f830d000600b48319093851a422e2fd8672a0fb06a404150639a460b94678500782aa073c0668f9f860a3eea5fdc6731a75295668286d503f604fc0e483df809a05540e783df20ee1cec3ce87150e821e543af8155019a073c05f80bd009a3eec02f82ff060a0c34001802d19be0a343bb85fb0ce6348a1efc155019a04fc0e780bd1f760bfc1828ca70eee3292143cd0703ee0e8a09fc1cf017e02f436781ef03e2079414383df17f6295467d8d07197a424c7cf8cf3057e0b4c16a801f0046068425f81a51a0201ec80383eb19ee04fc3bb879518661c94041500782aa424c52a82131a4e1d5483e879518b61c94830808318652fee0f88fab017e02f418c909b1f5e2fec27684e91f323f0633986151add3ebe36786a700f201ec7d78d1a97f70c641ef81e503e207bc7d581cf009a2fec68a8cbf019a055483180ad0e5a401c3cd80011f81418e18c80bf017a1a9c18790a31a45401e1ef81e5063232fc0aa80cd1f952fee1ef81e503de3eac0e7804d0d9e427c8038bfb02aa330c66290a118a60c1c01480ef015a068439481a50f3a1c7c04182d92115401e84f83df03de073c02690a50002418c09c8307200d429e18382fd1a5142960f881ef1f56073c05f80bd009a1a9c84f8fcb015a0c1c1848d5b214719cc30a853e9f9701347e550a1985a4184629509f83ca42760668ccea13707c46c15099817e02f427184e71ae2363c84bc6150ce5425631a8d7c9f3f0a1c849866107be079465e815503de33ec52a81cf009a01e41838f9ea12700a40158c3320c2316a330c6cf0cc142461878d22a1170a8c6604fff87d60cea66dc3191a260a7c66d4d4d9fe2336a64dccf1053e3532643c48b08dd0f7e7d581f11932422c0f78c8b050e320c18c8c85060e079463f80cd039e013403c80ad0e5e1e543ba872d0f361dfc394879d0e2a326c64e86eb07be0fac64482a3190d326e05f80bd009a19cc30a85fb1922326c2468ffea05702f47d38289205632fa7ddc04d201a))) (q (q (ReplayFast.packedGroup 6 0x1461583cf13f204fc7fd81cf017e1b3c66a8cbf19a2326c7d68cc71957107c25f4ca9853a0a1a618cc31091a315e1518d48986304fc14383191ff627e40e7804d000a30ac056872b0f3e1d1c394879d0e2a001c058829d00c60004014802d031a32ec62b8c30993701345fd424384862af2643c287063204fc4c5c10b204e32e2256c6350959018609f8287063232940e7804d00c111c61438319197e04fc65281cf009a1b5461b81c9035211c436786eb0ad6262a615c30721212fee53b80ac961711ac579c6a70a7d29de394879d0e2a0134538c02f0916018a4fcc00513db13ac6c5473b82aa1cea002c46b000e0a1c18c813f039e02fc026805d0daa1a7436786a50da6001427484e31b0634746598d871af607ac0fb81f5091a12ec25f8ccf1aae325c20f83c302aa12642f88d6309be1cec53e81a50bc62d8c6744005800a361a238cd1f00c307d48078c84800b02fc0e78287063204fc7fd80bd0ce617ec002848d1a3a0c1c1224005850e04fc0028cab071a32a2002cd87000a355c143838d03d2330a002c48d017e02f433985fb039e0134238859b03ee401c0aa80e7000a3d342374005800a0182238c48d017e02f433985fb039e355c0f989ed01ce11c24f6c1fb050e04fc0fc856d871a3222238c04d02aa11c2003c287000e15b47f78d2888e304ec7a584708adb001c05f80bd0da21b4c2b690150ede34ea2b6c2870632001c6888307027e329c1e18ffb039e02fc05e804d0d9e02b4395879f0eca27b46978f5b1a62425c69d8635157a2a5c121c2cb0dce15b412144a5860e0f0c005800d0326129416549ed827e0a1c18c8ffb000e344418381cf009a02b4396879b0efe02fc3678d39091a27b42378411082e420a4f6c0bf017a17ec2fe8bfa800f02fc05e86d10da61dbc0034339891a0916026903a800f0ce409f828706323fec7f7866113f2091414383191fde198419c813f1ff6073c02686d115e629cc05680070e5a327c65f840d0f360f0c53b8a710efe18d44f64a7389ce2c2a003c1eb06720a1c7f783190cc20914579813f1ff6073c02680ad0e521e743b580070dd6347c6a2829f14e633aa003c13f050e0c647fd8fef0cc2073c02680ad0e5e1e543ba81e7048a0f740038c85078631f2003c13f050e0c647fd8fef0cc2073c02680ad0e5e1e543ba824507ba1ca43ce876b0e2a079c19c8af30da6001c6898cdb053e00b4179833500be27bc0a98ff518b9001e09f828706323fec0e783c302160b040034af3827e0a1c18c8ffb039e013466a8d2303d6363c7cc80ad0e521e743b58c9b14e70b5c19a4245850e0c647f78661067204fc7fd81cf017e01343678a73048a32e466a908503ce07ac64e8d8f01ce3e64056872b0e5a1e7c3cd87470efe064c2b58d811eb612fc6bc8411083e11b42458d68848b013409f828706723fbc18c866114e63fec0e780bf0d9e091468e8635161602b4396879b0efe27b46158cb11eb612fc6578411083e2bcc23649ed961602fc02686cf0dd6196c4f681eb19963d6c25f8cc90822107c237848b198d27b605f804d0d9e35f47ad84bf1ae2104420f89ec96171b3c7ea84ed161530ae1e1813f050e0c647fd81cf009a02b439787950eea0f82122cffb0216091468e4b038f123212122c1cf0d9e0f0c55e86e70dd6091458187650f3e1cac0568fd5161713ac0f58c86960f3d6c6be4b038da21b4c164832f0d0a2ae2122c6cf152e139c2b680ad0e561e7c3b282cb04870914121869a94e70c647fd89f999ae33146558d5903ce322c07381cf19be0cb2329c2870632345409f8ffb017e0134367802d047a003c16384110c6a27e219cc2871fde0ce41f58d56867330ac14380bf017a19bc7f786d103f6103419c8a73063219846c5813f050e0c647fd81cf009a3e8c3298659160d29ce6ab832f017e02f43378287063204fc5398a71210a0a648384a73865e02fc05e866f050e0c645398a770ca2348c16b8c9a94e702fc05e866f027e0a1c18c908505823fa219cc6d103f60a1c05f80bd185619bc7f7840d063204fc36783391a7a2c2c5728a7316060b046918ca51a2a1bac0c581871a3e07d46428d2782aa349a69ec31907d634f468a4339850e0c6405f80bd185619bc7f786610da207ec206813f039e01348158ffb06722c2c5398b030cba42146ad502b87d6356c81584e709d6419a815c13f050e0c647fd81cf009a3e82615c6d10da630ac342500f82aa41da806d0451af2138c6c050079ab207d46454fb58e5202b2615c287017e02f414c8672936f0fac1e189b68cc3429c1808d14850f34148068d83185602fc05e86610ce617ec14381e7027e073c02686cf1f6a327c066905d200e0b4c0118239097e106c03d8cb0a00f3fec652823f08353ed614381e71f6a333a3a1c0bd047208fc3a14fb580ee30ac05f80bd0cc219cc2fd81cf009a1b3c35280cd0c3611ac7ad8fb5047208fc1698d7509ca223a7dac41b1acb13946bd4cdf8d9e13942748d531eb63542615c0bf017a1984337828703e6337c18582ff060a34546158d2899bf02fc05e86610cde0a1c0f98cfb060e0c046798cf718570d2c1674661850e07cc33086e58dca0c341878cfa8dcb34341858d5a8cc3362c815828703e6403409f86cf0cc2341c6ac8cb50dca347c1e18c2b09ce13ac643d00f1af930ae3728d1f047e) (ReplayFast.packedGroup 6 0x4fc14383191ff6073c0268cc919220b24073815507bd29ce18c8d19212e0f72165c2cb060e0c246a890971ab50b2e18c8d151a32425c615418b815605a40fa81f7000a04fc14383191ff6073c05f80bd009a1b3c056872b0f3e1d1c3b282c91eb6425c030818b031a002407382cb1ffa32720c5c16900c21cb43cd873f03ee166c0e7818b0786323466240618e5a1e6c39f82870632018465f42c9992234646a880e720f102ae0b481f50592194c055818594e63352055c287063200141ee80ab030a061c0d28007027e3fec0e781a70352362c2738c4b192631bc6218b631f36339416a823d058a1d9c3cd873f02750f766ba84e71a450b260b481f503ee0a1c18c83dd05921e5e6158d3c859305a40fb81f507ba061c0d28005000e04fc14383191ff6073c058804d0d9e02b4395872d0f3e1e6c3a387650f0e1cfc238869d1eb61e5c66a8cd71996129431a84a90592130404082d5014230b23cbc185030e06940fa8007027e0a1c18c8ffb039e069c0d4813b189e30a45b18c808d3b069466481a7035231b46208b631f36337c6714471827e0a1c18c8ffb039e0134056872d0f361cfc00280071a2a35d465f8c851a4611c45b18d4c87bb06940028007027e0a1c18c8ffb039e02fc05e90971992324468c8d5103520c1c6208b631fe2338a0b4c005027e0a1c18c8ffb039e01340c18a7702d20f746c58309015a1cb43cd873f0d3a32648078cd08d3b0a1c18c8005030604fc0b483dd1b160c2453b8ffb039e1b3c2b587971eb6332c34e8c928f2f001409f828706323fec0e78cc919221a760aa8fc687bb0a1c09f81f9071a001405f80bd212e34fa0b4c287000a29dc18c8183027e3fec0e7804d0d9e07cc2b683c3060e02b40b4872b0f3e1d1c3b28653031a000400482c505960b541ee8d711b1e3d6c84a43dd827e0a1c18c8ffb039e013405687310f221e5c39787950eea1ca43ce8715000a001c05880bd0d3a1a94369856b13f21bac1ee83e906b20a7462b867500c617cc3318625155d29de05f80bd0d9e3f048478d7121322c1a0b4c1a5050e0c64002818303e615b418383c3027e3fec0e7804d0d9e02b4395872f0f3e1e543b287750ca605a46b88d8f19a23d6c0d381a91afa31d462486351f360b5416441698ada0c1c1e186cf0ad627e437583dd02d233247ad8fac82d3069c10188e102d2058463149f98d9e3e5a329c005050e02fc05e8fc08adb1b3c6a88d591eb615ac6a941839aea15ac68f4005827e0a1c18c8ffb039e013400289f9030632e46528c3f061202b20c1caf3000a0a1c18c86cf0ada060c3298a9714ee07dc68a8d5b195a2c2e31a8d5294ef32ec58546538ada060c65d8af3039e01343298a7703ee335c39d8c8a94ef15b465d89f9000a04fc14383191ff6073c0268d8b14ee02b41848d3901ce321253bc56d14ed194e2b68cbb13f200140c2865303ee34e464d456d997630c20c1c18319762bcc4fc8005027e0a1c18c8ffb039e0134670856d015a3514585456d99762bcc09f828706323fec0e7872b0f3e1d1c0c780e70ada322a670ccbb15e627e4002813f050e0c647fd81cf009a062c67080ad1a7235160fb8d3d9a2a0c246ad4d39850e0c640e780bf009a1b3c6c58309197e321468f856b0276346c3a084bf0f2a104420f878108da122c68b4ce195e6073c396879b0e7e29dc2cd81f719ae323609d900694ef1cb43cd873f19760a1c09f81cf009a07e41c68cc3201e32ec05f86cf193215ac64984bf14ee107c6464cbb95e627e4002813f050e0c647fd81cf009a04dc0f990071a2a356c18480ad0e561e7c3c38cad2026354a656c13f050e0c647fd89f9039e013457980051ab6345418480ad017e1b3c25f8a77083e353a0c1c46b0d4e060c65681e703d614fa656c65303ee194c0f98b0a9937194c0f98287071a27e409f83191ff6073c02680ad0e5a1e6c39f8cc3191304ec6444653834a2bcc4fc8005000e04fc14383191ff6073c0268d151ab6331418481a7035202b46328c3d0e562d8c7cd879f19c20b5438287650ca5169e37585a687c31bac1f04c6983ce30c60f58b0a95e70a1c2358005027e0c647fd89f9039e013461580ad187e30c40f381eb15e5314605687290f3a1c540314c3f800a04fc05f86cf190e12fc53b841f195930c614383191a3a30fc09f828706323fec4fc81cf009a001461580ad0e561e7c3b28747000e0f0c0c68009058a0b546184c3f827e0a1c18c8ffb13f2073c0268005185602b4395879f0eca1d1c05881a5197630fc6288ca90786326c0c9800901ca0b1463482d519b7011404d4ca9997e069c62e4c3f9976069409f828706323fec4fc81cf009a001461580ad0e561e7c3b28747000e02c469783c31952064c66d8009187e0b1416a809b188d34be1438cc78632347265dc287063204fc7fd8005185627e40e7804d015a1cac3cf8765030e001c396879b1952336c0c281a50e7e331c0fa8cbb1a5e31fc5f68c529a5f069c09d8c4e997704fc14383191ff6073c640813b185a32fc6978cba990332146148c811a5f3e6c66fc23d1f8504ee02681550275336e0d48cbf197608f416d82c4998f001c09f8ca9034a0f3c0fc8cc7034e06a46398007050e1a7435480ed02c230fc09682a306f930fe1438319000a30ac4fc813f1ff6073c0248041193630fa663c2870632)) (q (ReplayFast.packedGroup 6 0x14f458149b7809a40824d5c0890016362a4cec53d07451cee396879b0eba348c18c8d0d079e1b94026906304760a22005ccc70e761dd400585351ade266e2718d7a8eeb0c041858cf680171cec27c81db00ee0134056872d0f361dfc3ae800b133634643ba831d2115266e27c81db00ee14f458187778da21b4c18e876e8eeb013467f8d19063a40b2005c4f9009a35ec20b84730bf6002c339473b89f21cce35283170ce61a7629a861a811302246c143dd86221dda0adc15b0cee3632122c79b0efe40820c2c60b08e5056e18780ad0e5a1e6c3ae8fa105aa0b4411c82888113056c0448185048a0f74329cfef1aad0f761e186cf1eb6362c37583dd0d9e3d6c6b7841b8bfa361a1eec6a507b90916122841b0adb03340678d571a6a12ae7e78cce8837056c847807703ba02246c58309009a02b4396879b0eba1b3c0c28f5b1ade0c240268d5f1a0909160ad818501120f0c1228d8a87c3107c06b84de848b1bac55e86cf1eb61a9430f8ab70c9e415456040898d9e06147ad86a70112091418c8d15073214fa122c15b0112362c0c2908f03ba01dc3678d1d07c2030417d831b062212fc2b68cfb1a52107c30580cf048a353a1f0cd1d02b6362c0c2800508360f843728303061a0f9c67b83f319f10f8636782d3004612f426082cf05aa3d6c352861f211e077403b804d0da21b4c05687290f3a1c7c20c8c47099e1ddc04c868907c2060c4ce86071a09060e3288655206e061c4cd4089830a056c84781dd00ee0134367808901820bec25f841f09560c6418981831a2e3444017848b019e3142255c1850d9e022406084bf00460bec68e831105a212ac0678d348957056c36781851eb61a9430f84bf083e12ec84781dd00ee013405687290f3a1c5423886eb07c31b5436886d309be1a2404c83e1030e2af455b864f158111c60268d7914e235a2044c41b198e022220dc0cf018e347469a8777188d02260ad83cf0dca1b3c0c28f5b0d4a187c84781dd00ee013436886d3015a1ca43ce871f1b161bac68e82cf05a60b5401184bd098202240c38abd156e193c56086890eee311c20cc029010d022626082d5009a02b4394879d0e3e1a9430f86d10da60224623877701321a241f0c9ab134e193c4d043df8bfe35fa1eec617156d0f160268fa682b7056c6c14339819e031c61d42cb819e13a4300833882b7056c18b82fb018215ac0ee8077009a1b3c6bd8f5b097e107c69a8d6f1ac6033c2748bfa848b122c12242c98da61a320adc0050daa1b3c369818509e612ec25f801d02b50a1e16c89b682b7030c20f815b09bd06162b58d7a82b7035c4fa413f8732186a055c31d05a6008c36784f3097d018633985fb0835002e18e8d1c800f0c741694005827e32cc14380bf017a1b3c00281e903d6001c625800b1f8234bc0308d591afa363c1e1907c80c334bc0058007189600140f486cf00c22a5c54e80ab0dd62c2a055c287017a02fc0038fc11b15018600281e9095634ba005c007189635ec002856b03d6360a003cc69000b4274143813f017e02f43678005000e32bc7ad9097190d001e002813f050e0c647fd81cf017e02f402680ab000e079c0f481eb059629dc056872b0e5e1e7c3ca87470eca1e1c3c68061212e1b3c0308f5b02b6002c23880e703260f0c1e28d591aa618d425684191775002e64e800b1ab5056e68a8d751a3e427c6914061992234646a8800b81ce0f0c0c940078156001409f828706323fec0e780bf017a0134367800b03ee07d41658653000e0b247ad806102b61d1c3cf872b015a1cec83283c3153a2a5c1ef865d19a9056e0c7819101ce0f0c6454061817a02fc143800503ee0b2c09f83191ff6073c02683dd00c202b2003c653001607dc05580050d9e06940ad8007030a3d6c83283c3153a2a5c32e8d8a830b312c8064007834a056c32980bd017e0a1c002800b03ee0b2c0fa80ab000e04fc18c8ffb039e02c402686cf015a1cac3cf87470eca1e1c0c283e11eb611c4073819309570f0c6ab44719916324c25284ac87c335441e1869c82b7194c05e80bf050e001400581f7059607d418c83dd08e1002e14383190016194c05e80bf000a0b2c6c583091fd5002e3298287000e001453b80ab027e0c647fd81cf009a02b40ad838d03e6362c09f828706323fec0e7804d015a1cac3cf878701561b3c1f084ab1eb61ccc00580e7095a324a399ccc3027e0a1c18c8ffb039e0134056872d0f361cfc64444ab800a34fa1f0c2870632344a0adc72f0f2a1e34395879f0f0e1d943a38ffb039e1b3c0fc815b0322063c0058d1d078635446ad8f5b095a354a0adc1cf01621b3c0d2815b030a0f846a88cc51eb6069c0d48d5318ca30f431a80410956130404e43e18d9e0f0c34e8a9d152e3d6c3759094830b33546ad8f9d07860b540c980090589056e3678d15197e32a468f8d230dd61694104820515d2056c48e41698e6602b2055c005000e04fc14383191ff6073c05f80bd009a1b3c05581e903d615b4165818314ee02b4395872f0f3e1e543b287750ca605a47ad8185078627e41f08d7c93f30f0c121c6350485062e64c856b192506166c7856b13f105a61518d3e8157001414381cf017e02f4367816903ee07d405582cb031629cc1648f5b212e41941e1873b07be061239dcc9d09ce324a1efc04d0e750b260fa81f7000a) (ReplayFast.packedGroup 6 0x3a6690830519ed01860028061062603a427084a51f82423c6c584e7069d129627084e309d20d3e3678d831af6266c2da40e980c203a40ed8bfb158103a60308313063201dc02680e9094a3f3c1cc834f1f82362c31b8d1c869f01dc0268d1d069e18de18480ad0e5a1e6c39f804d199e403c64b44a581d201841898319001612947e08d570c6e34742b6c4711b15129625282631a3a0d3c6ab856d08e31b3c1e186eb15390d3e6c5826389ee35ba074c0611fde01841898319001601dc002804d0d9e03a43998797015a1cac396879f0f361e1c3bf8d5704c6360c2da899b198e35ec20b834f08e1098e03b804d00c20c6418980e90e661e5c1314733809a19cc68e85fb1aae2c2c6c38307091a40fa074c061063201dc02680e90dd21e5c056872b0f3e1e1c030800b00ee331c6c184f1001a0d3c6bd46e989f2360a074c0610632002c02680e90f2e355c03b804d04c702b400586cf04c60f0c54e86eb1b1503a603b86cf09e635ec6ab80e91a3918de18c800b000a1b3c2b685b514ee266c4ce83c3152e18d4538456d8d9e35c468f8d8f1eb60f0c83e8d7c895b110424c434f882e12b2131c72f0f2a1e3400585a70e7503a61e18307152e2a7405686370dd21cac3cf874701d2064a030c061062a00145594185800a0c541f383f31f9e330a075c3051f4d01866ab800b000a1aa403084e101d61ccc4f6818481d7138436780eb211e363c27584e7160e15b2075c4e10d9e0c947ad8d651b05018603080eb03b601dc02687330dca02b4396879b0efe362c55e859b0f1226aa075c00b0d9e1a9406084f509f213c400684a51a0a35ec30f860b175e2a545da863507a219444db8ae317620d34167406183b601dc02680eb00c21b94056872f0f2a1e346c58d8303b6002c2d34061800a0c9418b866f00b60d3c6828d1d061608fc03040eb83b6002c03b804d0d9e030462086e5015a1ca43ce871f0e2a1d5c6c18d8b0dd62a741e18d1d07ba0b9416982cf005233a400a801f04720b5452a82630106053c1b78103034a04b463940e981d603a434d4c4183b601dc02684f309ee35ec6828d6f082e0c2c056872d0f361dfc2398c3f8c02361a430c79f0f0d15b636786a51ae235e430f86eb176a2a745dd88610c9e0f0c5df8d1906220d3e167834f018512ae06e82308113011404e400b801615b425580890a6a35ba55cc537073d194e36886d306461dba255c00b0ca612aa4fcc6d10da627e2255c4ab00162ae40c48d56987b11ac8294ab988d62ae400586a51aae30c619190508957002c32984aa958306040e88ff707323312255c46b1572002c03b804d064a362c2758ac1157a1dfc3cd872d015a07445fd84ab19892fee7e78d56957b2af4585c411082e35ec579c6cf097d2b061868d04957b13ac026908d08e52ae6005808909f2355c0c480050182002c6ab8ab387ce0fcc6a1430f84862af432a8ab8848740dc559400b8112001400580c5019e34d412184a508360c3a4fad05b0745129627a8d6e8487022400580cd000a1b3c12185b50b8a333a20dc0590626030a121c08909e2090a1eecc4707ba3472192c6a513e9090e00580c7019e029c044804d001a35ec69a8c47082e0f7468e82430f3e1df4192841b08dd0c962468d8684871d94121400b864a312c25286cf0112001419284f10b6a002c36886d309d6362c539832113361dba539c6cf09e212fc20f8307009a34146b1802f0916018c38a879d0eb23e9a4cdc6cf097e107c00e84bb0da60c4c06180d7046d129619286cf011213c425f841f1eb61044005830700ee076c02680ad0e5a1e6c3bf84a50f1214dc64844a5809a11b42458d62864b0224192899b14e20224192899b09c2139c1878a7706423f02192c00b060e076c0448077009a02b4395879f0eca0c94252824314e314d46b544a5864a02242528a7714e20c845398f5694ef14d46bc4a7386263f02538c08900160c1c03b81db009a02b4396879b0eba3e9c30149aba0b6325a3c4c1db00ee1e22030c04d00c1129627a84f91af10c96005830700ee076c02680ad0e561e7c3b283251af6090e1e1830700ee090a192c0890da21b4c4d58325094a360427c89f986421dba252c9f90642362a192c9ab00160c1c03b81db009a02b4396879b0eba0c9468090290c0235fa192c00b060e01dc0ed804d015a1cb43cd877f0e561e7c3b287470e521e743b582bd079e022400286cf094a003423885b5064a11cc2fd86690cea34d42e28fff199d26ae4d583131af627e6005830700ee076c02680ad0e5a1e6c3bf872b0f3e1d943a38089094a11c24d5c46b01121a944d58d8109f227d618b90509357002c183807703b60134056872d0f361dfc395879f0eca1d1c04484a508e20c5c6c54471809a003423985fb0ce6362a006c4f91b15002e0ed808900ee002c0068d1d015627b4625400d8d9e13c425f841f08223d6c1e7804d1a3a0c6405586e5015a1ca4396879d0f361c543bf84711ade013423684730916182c67e400b8112002c006853520190036663800c933b14d468c400d9356003418780888c0714d467f430f879e1aa40c2c99d1add0036187807703b60134056872d0f361d743bf846b030a3404301828b001a11ca0c2c0771a0a105c02680ad0e5a1e6c3bf8184936f0c3c03b81db009a02b4396879b0efe346c67989b71a32)))) (q (q (q (ReplayFast.packedGroup 6 0x84c09c8c7e8523018400580050d520c541f383f3115e0e7a030cd5700c21b3c7ad80050d4e11c47d581a30042061625f84f10a7d0186005810b0522018418c86031f561d6414880610632180c3678005034603bc0c283391f5630ac165804d067635ac6498c6f1a3600ac0a980791f9602b484785351af90cee14880610632180c3678005034603bc0c283391f5630ac026807b067602b480684e509ce14d46c7433b8016042c18c834f009a1ca43ce8715067618d41ee8c5c86771ca43ce8715009a0f7463d406185221b940c282cb0ed6002c65c8603194e32c46578ca300f6139c19d81df00c214f463e433b819e002c085804d015a1cb43cd875d111e0a24327823913550b2e14881850016042c16583190c063eac19c87591856180c3678005034603bc0708fab08d64034005810b009a0cec03d80ad0e5a1e6c39f834f078a18d43c343c5809a2fb462e434f8eae327219dc04d1a36324c1a78c6e85971dac2384291830a1cec4fc873b030a0a443b58775001632c46578ca30a6a002c3bb8ca500f6329c067804d00c232d482e8fe485231cec0c289f90e760b2c7d5833b030a0ce43678005034603bc3ba8c3d063a0a446808c9318de054c7dd433b8016001436781df03aa01848088c7e8673001406680cf20320ce2148c4e300f61dd43678005034603bc0708fab009a02b4394872d0f3a1e6c38a873f0eba0a441e28c8317da316a148c6cf000a068c0778fab18ba32141488cf285971cec0c2800b196227e40c2800b194e1aa416583138a6e0e8a165c00b194601ec1808061196a0b2c65b429182a61dea0c2cd570bd6001436a86cf0da60614148831906260cec30184bb097e0f8420d4291830a002c00286cf0c0a0a447ad84bf195e00840d142918c0a17ac37281850016042c002804d0d9e24dc7d581a30676038407783111006266c31a8d01192631bc11f8153027a1d043ca875f07be0a424cdcfab1a3632140ef899a9007013464e8d231a1a077c7db880293371b3c00281a301de03847d5800b0216013403d84e70c6a3174642815302721d043ca872f015a03340638cbf1fba30da49bc00b000a32bc301805b06220b3c1a480c28c0b17ac37281850016001402686cf126e126c25f8023004210447c68cb91946181427584730f061e443b08f53001601348148ca4926f17ac37286a9126e11ac806800b009a32e46518cb10c06182c20b82e508e632843c1823b0f221d84145433b8daa1b3c19d46038016262a0c2c1850c0611c2398cc851a4e32fa238c00b19650616005899b00c203042f580050d9e1b943988cb31f56068c00f80e101de0b4c5b284710309266e060800b02160014367800d09e232cc6bd81a30c6a007c1698d1c8e6311ac00586a70e6124de7d583a2869f01e40a98fc4830b1384005810b009a061403c80ad0e5a1e6c39f88030c6a0d3c6494803809a32743c3cbed18f5061627080c1009a01740c2807b015a400c677476b9f5624da3acc1df193a324c3abc635190917ae18b800b000a1b5436785eb0e77002c35384f909ee1cc66598fab0a7d180e7d586a905460e722f5ccb306773f340d1801901de0cec06144718016001406680c7199e311c7ee8cb287bb00ac0a9805e869f2fb4637433b81ae03740e642639fa61c520c2c00b000a1b3c6588d1b203a068a030c1df03c632647d58cb4801701840678d35001601840668184801700140058061019e031c13186cf0d4a34d46ab8d8b07ba0f0c2388a97153a360c31a865b1af62a547ad84f1069e187a131c061018e033c062800b000a1b3c69a8d5707ba0c5c1e188030186098c1518d4284c713dc13186cf0d4a341461f861b1529018603085eb0312018419d85eb09c2194a2f5c6030bd51ba61f58a6c8c07180c19d84e100c21b3c3548d5713f21ba46b78f5b1af613944fa46e980c20cec27089f909c613a46bd8a731b05180e30185ea8cc30ec41cd45eb86761b3c6c584eb09ce17ac6b74637a02a34ea301c33b00c234742d3c4e10eed0cee03085a70312169c3c3860305fa0cec03b8d050732325c07381d906590cee3c3860305fa00142d3832307ce0fa403b804d1f4e1d843ac87910f3a1cc43b580ad0676077433a86e90cdd180e2d383230f0e00141f383e9009a347418c8fa905a6341416a823905fe3d522d3cd570b4e180c030800b07861b3c54e8a970da21b4c34486371b15169e2d383190cc2344a399c677177d19862d38319133a1e1c0308661063201dc1c88b028c07267403b804d0f0e01842d383190cc202b4395879f0eca1d1c6638d5700c2002c03b83c30326064400480e5034a0b1416a82d905ae31cc6238ce913f2011c05a809a8b4f355c399899d00ee01344cd86e5015a1cbc3ca878d00161cec68686030b4d1cee399899d00ee01344cd86e5015a1ca43ce876b0f0e018400586cf0da21b4c447873b0eae2eec32790388eaf1b3c32d86550eae2a5a39dc73b1af11cce4cd806100161cca4d5c2d105aa3e822d3c5a71a0d1cce352846b0c3e1b3c36886d31a0a1a246c5860b0e662ec24cdc99d00ee0134030899b214e02b4396879b0eba3e9c682499d83b6355a4cdcd051a3a355c185831d05a6076c11c8f9e8f2f18645da478780c234d23abc3d106751cee29c878919391cce8188bae8c6f194454c44a58d9e2efc5db865b1761) (ReplayFast.packedGroup 6 0x3eac1654061801a0c543548243073e07cc1f38061068e3ea2030c287001a0c543548243073e07cc1f38fcf0daa1a9414581c902b6042c030853d01d2187c6c583530d9e0bec1878187134e060c4d1406182160c540f983e7062a1b3c35283530556018430c8d8b058a15ac17dcbbb094a0b2632a8bae858b341c68f8c4919d6363418282db0bfe4102145c6a9073e0f7400681f31fc5056e00686a904860e7c7e786d50d9e1a9436981c902b614f4074861f1b16262c31a8cf3197e30dc68c81a90c16261425084db12e1056e659800d062a1aa4121839f03e60f9c36786a505160d4c03086191b161294328815a851715ac6c142878322090e1578290801b00341219056848b01d406582dd0066020a121c00d1f561aa41488217854e0e8a0fcc02108cd06460028c12801b003414882a71a85062e0f380c282bf050c07d400d996600346ab40ad863a19ca006cd0505f607e400686d10da61a240568d8b1a6a057c35486a50c3227f41d1853d0c0e090a0afc6a50c3227f457e40ad8da2279a006c1f905f600346c08d7d0dd636046988d010d4a1b443698190801b062c00681f905f6085c056815f1a0e1a9436886d30d0a18646c686770bfe2bf4121c24307a22fd20afc6a50da21b4c0af42178eea076c00286a9184a34346c780d900a2423c2b583c502ee0ab41d18cf103ce08ec11a82890b6e1d843c8878f0b45064634286191afe19dc2ff8bf483171b4417d89e682bf1a1430c86cf0ad61bac2528bbb02b7193c5da40ad9a7634dc2b586eb1a7633dc36786a5202e1e5a006cd7b001a1aa42b686d105f610340fc80050316056c6088cf7198218dc69d8d3700a2057a006cd7b0da20bec20681f9050e34d40ad8217199e1dd468280d107d6076c03b86cf001a139c056803901a6064402880c1059e0b547d140ad83b601dc068805109ce02b4396879b0efe00143c48c050a7a408460c400d800a1b3c612803901a600340c842178b361dd40ed80770daa1b3c0e48165018216d42db8217197a33547ea8c2d00a2032c05687890e5a31fc3cd853d0efe4084664421783b601dc1f580d1048a30cc0d487bf042d09160ed807700a2085c0d48c4d09ce1e240568c290e5a091482c42178d9e085a0adc6d105f610340fc86cf05160b141f5815b1a1a1c0c683856b1036057a162c6d10d9e1b4c66a8cd10ad61bac342873319a5056e16280d100a2139c368840d02be139c02881db00ee056a162c0d100a21dd40ed80771b1e423c05683c50e5a1e6c3ae82ad051208ec678428b800a1b3c6128c091e7630841f586eb15d1082e028828a82cb1b4c7eb82ce82bf1dd40ed80770d9e1aa42b586eb078a2ba41d18165123a083c10585a5015a057c3c6428783161aa4189418b85f607e4368840d1a3a0a1c1f0877503160d3c68341f985f61b4c162831d059e0b4c00d824705f207e406a82c90da60bec162831d0da202fc3b742c9818608e627b86a50da21b4c346832483f30b1418e82cf05aa0bec3ba81db00ee07e46808d31199601441f580d10b4e3e8a0fcc2fb058a0c743528239017e19cc34e814d03f108e6369831d059e0b4c12382f90472006c16a877503b601dc00285a707be13e406180d3059230421efc77503b601dc69a82c901a6030c27b90331a0a01dc0ed877507be1cb43cd875d0da21b4c14585fb0d1a19aa164c005181a3024198805107d63e8a162c2c5017e02f4164866e8adb07d41d142c98da20bec16442c5858a35ea0c8c1910b69128e35f86ec832301540c84217842e258c4af8755094641aa238c72f01590a1e36a86d305ea072423883c30ada17ac2b58cd1050e31222f5c6cf14da26ec1f582d9185915b63678cc1187634dc0d4856b12b111c63678d11186e32fc68f81a907d615ac4af43e1800a1b3c6078c1118123cec1e186e8858b341417d82910d9e0b141f084f920210f861f0803901b21b5436983c5055a0bcc04f8f3f09a90f8636786d305ea34741e183e11a6a360c16c856b13750f8636982f50d9e30ec624856b137627bc15683c58d520e6a162c2fb052201543ba86cf078a034c01c818b09f216d40c8c54d0a9201ca0c5c0d300a2076c03b8d1d078608fc1ef872b0f3e1d1c3b282c505aa411c1ee81a503220634073818a87bf34d46678d8301a242221eec03901a61b543699047013e40bc24b84d4878b1b4417d840d0daa1aa436984db03920c4c36982f50daa1b3c36885cb1a3a0f0c6c1856b12b22a145488a6d137602041048c2c869f15ac2b642fb85f60a4219dc34101850ce61a180c285f71aa417d43258c3619aa17dc2af07350a460028c1e80c32ac43354005800a3fbc030400588e20a4403080050311002e3ca8738800b01840028fab05220c8c1f3860907d2002c27c865280171b3c00281a301c23f340d28fab00160bec69381e119a10bee63f81d7193103a627c8324801701847f780610d5203a40058fab06720b2e83983f3073d002e06780cd00c2002c57d8c9e81d3018400286cf0d520b2c17d83e707d20cec7d58fcd034618241cf81a5003e03841f982d301d21cc219dc061000a0bec1f3800b19460bfc4948ca685970a4403081890596138403082910ca50b2e030847114ba1b3c00281a301c2007c7e681a51f56018402683e70c120b4c1f48c270e6201e405687290e5a1e743cd874f0e7e)) (q (ReplayFast.packedGroup 6 0x1792678c5930b9533be1d48f7699d7143c2be887f0a7d33a621c86310bc933962f3868f0d89338e6648ce18d2a18e266fcd8b064619aa66bc3c1194d33560e481c70082027a669c5d50be130862f985f100963082668c0810995306e60d8372999719447d84cc98b3e15ba663c64f0ba618e2662c64b01320bd2661c44508aa00920fcc01303f1330602280a2997f0c9c33d4cbb9de6373c2458ef8996f11f430d4cb580e20aea659cec91c060b6476c4cad85ba37e2654c6ab0a7d329e37c8652994308ac2074c9d887a179264dc6410dc532662cc84da992f1b8417a4c938ba2179a648c4a10c71323627f81070a39322e2ea86b09913174c643c2c10c75320e155840e99031ae43714c7d8b3e15c263dc50f0b0531d6110840a98e71b6c0e44c6f835a069c6f74c6d8cb63e3a634c2c1078d139e27384170c1611ca632c4b9097e162c1134c5d81ba30ca62dc03d00e5315e318862d167d3146313862b0c462cda627c655169531362e885e898970cbc1f64c4985ae41b2393c2d90e4d311e02381328e4f020c393906c988313fc79a4c3f8e32020a61ec0cf00bd30ee07c81a2986707a40614b6580960092581c23d05b641b20bcc0d902f201ca446c5db0d61221e27585fd08dd220e804833690ff13bc61948738d1e1bb2434c0d7013d21662cc80990399212e2e785e68f970d1c207413581de066a098c135002604c23d9c6510ddd158e03a88590f9601dc0d881b31606221c2b18869040a21fa2b1c8590f962c0c44385570ac6212c08287b290b321cc42c8b03110e2d942a5886890ff154c3d948738b1a1b3c446807b00f221fc4398c01110521ce58188870d661bd443986e2986710942424c2d8dea1b8a615c07500f230a612f82e2984f1a5c2f444698c821a3222fc45f002e11a2612c62f0cfd308e02284cf1843107c2304c1f8b3e16ea60dc6970bc93066284852c982f0f441e54c1580ea01e41704c1384fe0e0a608c09909bd303e22b852c981b052429f4c0b8dfa0d4c3424c0984f20e12603c6fb0dc5108635585f30be2012c2108460980b115c2fb4c0382920e72600c6510c792fee37f822908152fb61ad8372977f094c12a86b0977717640124b65911a01dc03d85738b3e15ca585c07700f626da583c69907992c0e4468afd8d761b1a57dc6fd06a6103a560c31b07cd2af62c586b505952ace37e86e29563147434886c6953b083c2df4a978d1e1792548c1270a591d062ec8740950b14242be42278a1e15fa10dc2270436030a170c32f05c129de08481b294e709e41be4a71879e0fba4fec07b00ea131a4fcc07b00f227b24fac347081127be03b8075041206c2439c07b00f21904439887f13db174431f49b789fe15d24d5c0d50185268e2c58582933b12ec25f841f046d098e131804c933700e404e498b8b62143c2be498583da03d40cd49718c9613724b1c0b5016619ba49bc5330af91d1e35882490e8d24a628785870b5215f20dbc0ef03ca06dc0cd48af805a0132447cf1f09d23c5a308c6110d61216e2ef86b09037165c37148038852109c35847bf884611823cfc4050dc505b60f4816c8f3b13fc2b7479b80b6030a3ccc36506f91e5e02b81f30185062e02b818a8f2b031c014805e8f271654371479183ee1e223c7c04b08c11e3621184648f170e54358478986463d0a3c3c85b04291dfe1ae83c68ef704e47a487048ef31d5452a477785de1b8a1fbc3f70dc51dd620e84608edf008c231476b864619c23b2c01f05091d8e0898267004905b60df816d045d1d8612482848ebf107424247598eb21c8a3aec41d08c904ee02f87151fe604ea3acd0050271108e21184210d611d5e02f8fb90dc91d5638a8ff302711d3e065803305ba1cb23a3c2850e83175c012473f89fe1cee21b851a8e731d7c0a0cf4902811cce68582888e6340d4237472f81ce050217dc2fd05f51cb603a900a8e57074c7f8472980f241d2387c59b1f5d08e606082388277074c09d441983a6426a031c07508310136026806280bf013402f418d80ee0632144c0510511021e03a8086858f01e4163418f80ee063a0c9c077032511be029846e810701d404144a980f612a2236c05308d911ce0298472851b0144146428f80a20a3a0a0c04f028104f6027813c8273013c09c408580ea0212381c79b0e051c363ce8fb48e131de43cc45058f2a1412383c7950ea91ba63cf86e88a0b1e2c282400f8e1e003a382c70d001d1c0e384800e8dd31c1400742c5819a013416240eb80a203aa372c0e7009e3f7a366ca5d0e0d1a9e0238f5c8be71ad42f943818d720e021c1c6b9070515fe367857e8b031b3c2c045838d9e160a2bec6cf0af9121602d848480e7015403945f18d6a17c22fcc6b50bf117d635a85f48bef1ad42fb452d8d6e14b21bfc6b906fd0e1635c838486fb1ae41be46538d661b322c2c6cf0b09018624d80608c6f00143c94607807e3cfa302c0051841180e0028c1a8bd7001460c45a7800a305a2d2c0051821168e0028c0e8a7b001460644a5800a302a1f0c00518110f7e0028c0487bb001460143c5800a30021a7c005180d0c960028c14861f001461142fb8ec60b1a165c6470dc50b1683d805e8517033c3bd42878c960bca121c09f0b32071a0c1c30101a20fac19a415b8c961352085c5c90dc503a62da850f0b05018600686a900c2) (ReplayFast.packedGroup 6 0x14b209dc0311b0d04e60dc809c8063121c0188867021605d402a84cd02f6054c3918d6f0b8a151409c8db30a4e121c6ac805900aa36e430088850c66220469d85411aad04e60a984870b8a038c02a85fb02761b2c09c8db31bb2138c20b854100aa34dc1fa84731ba21e040ef8140827701542e4813b1b651b2e0a984870b8a149c3918d590dc517163918d5900aa0074008846508c235fc365874d0b891b2e36585670b9317246d9472380aa36041f045c580b201546b785c50c0236e22e2c849020a1f22266c17502a205ee01885c48277100c69b41398176007426684b88063042c0ba8867027600c40bd814f01c6016402a8dd91b7236cc271841703a604e43a2878508e618046ef40318e46121c00e80110062151c23040318e4604ec433817b029e05d407180550982133c3998db303a600c2399c13b00aa366a018c1ad0eb200c2350c6a10a7d1c8e6c3813b821605d4433817b029e04ec2468e9c8277038c09d45c59a221eb2085c05b1dea05d43c3810b1b3d0a2e11d82ff05161ccc391428b85ba020a085c10b00b601646de815301c635941fa8d370b8a3aec76e8f19051607843aa4d659b7a016c02c8ebb1dba3c1c17f80cf1ac936f602d80571ca135c62cb8d709abb0cbc1f8410b9b7a35740854dbd87fe121c02d8dbd1ba73c342478f1a9b7b02e4057801d002234ec1ac864b0c92118a085c3ff1a6e171c1ff805b00aa17ac0858d369abb121c02d8d591ab9367e6cf805b1d2536a60e982c49b3f1e1c0ba805700b63944071815702770334015813a9b2f162c26d4d5d9aba123c6b94031806203240424d95898602122e0c6ab0a5905d62e081751b0f016c02a8dd700aa361c6b58dd49b0f12246b7c0551bbd356e02d80590c35354e17f83051b7917066a9848f0b82356a043c2dd010d354e2e0817500b63c326a6c64119a51706246848b1e2a05d624388671ade05d42958019002204cc1bd801d08ca354c2e0859b1a9935be6b78d869b1f10043714d8780b6361c7164d8d84760a226c3c8670b82166c243801d003200442958d5302ea1194099837b1a9b17cc654c05b00ae32a2433c0551a9a219c6e54d83841216fa6c0c0bb017200745798d7d9f9200326bcc25f06ed35960ef8fba90cb015443285a49ab3007400886b70d6a11926a9c52b1afd354600c80110d721adc09948658176016402a801d15e6170e03086028b8335442e080551af221946ef848700aa007400884891ba60a446ee8dcb0a5611846bf85c302ea35926a8c5c10f0f016c02a8dd68b8321946bc85b90b821504245843100b6015c00c80111aa23c6472881750b8a04cc0978e9306f60694066815503a61e1c75645c19af2016c2e081751dea219e2468f008b8321942dc8d791ab2170c002848700b6007400885c11b06354a2e0cd7910ca16e46ac85c50b8635f42e088670a8200142438019002204cc09786b906f606943718d7f019a015c7278eab03a61e1a6bfc01d0022119432384609afb0014243801d00223a3c743852b08ca11840ba8d7c9ab30014243801d002235646bf8f131b02360e29584651afa11826c0c17502de3a226bfc5c91d3535f63238d649ab3219c02d8057003200440668d591e1e3bdc729852b02ea074c099812f06f606943c38eae9ab3123479147878f0e2952433c005090e015c00e80190022053c433852b08ca118409786b50c8e3cdc2e485c31d36055472a486780ae3c4c72785c502aa3a3a432c5b91a2221bc4328f7b10cd21962dc8d791ab23444437805510ca377a6acc48700b600740088d591aa214ac3a684649af71a4c1b94d7980b635bc7164d758b2a35c6283852c90cb18ac4324d6f9ade123471848658c62219c3a688649adf01546cf4d6b8912374a3d6c7b51ef61b243d886310f5935a62ea85f29acb00640088133025e358e35c8f369ab335642438d111a72356c6afc48b1e29356e02d8f1a9ab3121c247848d1a22016c69c8f0c9aaf2acc69bc0b7015e34da6a9ceed091a3bc26a8cef51a9f122c7774d4d80b63bd26a2c0e30275303e2838595181d34fe35d86ec9a7b15e42da4c118c96304269dc01d0022190c32084629a7305d429585669a6f05ec11a4d3589fe146a698c6af0a7d34be6978d97035636a2697c1ad034e3652694c6410be1346602b80551a31349e32486e29a47041c2904d218d7e19543764d199a2e34646ce805700aa34760a88da29a33015c68b80551b5d345e68b815502ae383268bce1702a638da3e4cf370f9134566d281511b3d34461d98d0d817202dc02c80570742329c1f34d0b82aa055c7074d079d1e123c74e47bb891a395a3d6c74d0f591e863dd87a09a0b16343714d0180b2015c1b2839e8e9b016c02c87298baa186a393c58d03991c9611d818d861a082a004c03901a601ca001c4f7090900061e182d90006063400080090e4d000e3a6874b0ed21c9439480030105064e2b581928e4f0bf4393472f83b21cba67fc0d50372026a345c511085a1ac2233c0490a56119a343c6870db21a2a516c1bb026912c62c584b1131525e60fd83ee929b041428e47e589e610b425c47a98f521f14450810712f11f16081810912191ea645f894d020a28b23d0c7a10f5204243d147bb8fca1eec08387c48fcb041408187e499fb02040da4cfb8a0e1ac267cc6ff0dc533de21d8cf38ba2))) (q (q (ReplayFast.packedGroup 6 0x428e1d78c02a14319046b4509f8c8217e284ec20f07e11cfe5138a1d0e7e28d284dc10711fd42660e381cb01aa027a84bc4ff1e59425601f82b499171ad4645509389421312848c27b0bf1423e22485f6a11b1af452d508b973a2e546368b8e8f4f00c43d350898ba6193c31d508780aa016c24c5085838e072c06a8234a1070c44166507f885e009280ac4a103b9047608e9014a0fb0a642ea8618a0f705d47814eaf8c8e3aba83cc69706e11a3e32886390d1e1bba83bc0811c1d3ff61978ffca0eb09642fa5071865e19f2836c5d50be941ae2a28bfca0cf107c25e506588ae418e32385f0a0bb167c378505b8ce61a1a82cc5d90be1415e12f9030a0ab177435850538082035c04d503186ea40c42f450518092118a823c5d904d217ca822cd7b0d8d410636386bd17a140fe35d86bd16d140ee2ec826d0be540e62188c4c84af0a542ee8256a06f2bf457c503395fa292a818c43101fa14b2817c547125940b63f2861ca057012c023852ca053190472a4fc98c823f22813c6fd1f09133632284cca0432b7c80ecafd15b9406657e8b7e9fbb0c9c7ee501788721792047c599011d405611081cc984f309c1b8501389fe10f428d44a38cb6128a808c1071561403e12f8c92a01b1a7c30b500b9ff63e72803c43d1855400e1aa868c977717e42f9845b17753ffe1a984089fd71bf47f54ffd84120fc27fdd07f0d193fde843868c9fe302f41174feb86a61c3a7f4c3550d0d3f9612f8cf69fc71bd44404eab9d560dd27efc43b0a413f760fd83f086730d5419c4fd78412080c45e4fd58d823f5250cca1915fa285a7eaca5315fa29426abcd570bd13f4e35e86c6899310f44f684c905b61e1a7e6c5d30cb618e27e5cfb10c9a1a0a7e4c6f50d053f1e57e89989f8b13cc0614fc3808602727e0cb9715fa2e524c0c98115fa25fa7ddcafd15bd3ee61a582f29f6f0a6430d4fb586963e627d3c1091f4d3ebe21685de9d5b3ab452f466b857619ac17c4fad80fa0be2615cc2b0a3d3e9e21e85209f3f042455844ef884a13bc25c4f9d89e619ca7ccc27505e520be018882e9f2f0824101891e9ef708142df483f804a04b441f48e991d225827b2c6310d912a462ca845915213d761d683a09eaf00c441b48178062205a419c03110653d5600f802105a6030425f4ef7817a02fc77b4f5386363d360f783e69e9703f439a4f498302271a7a1c021002e04ca79fc6b30dee1b8a79dc51100493c8e19383f09e3f03f41b94f1986960be278bc2290dfe33c278ac2990c393c4e218851a9e1f10c43044f0d82121cd272ac42d1ca9095612a82470be53bde1698023097d3bb61e786ee9d5f113c6694a6595fa2992756cafd14c13aae34c851c9cab107c2f84e5389e619ba727cd7b0d8938c634584be9c2f113c6584e0f841206d2706c5cf0c421792657c4ff0a3d2e4e1a38cae97172e4c32a8b8a967f194432d8b3e9bf3194432d8b8c9bdf0d2c3444ddd8a261ac2664c4ff19913756289814b0a7d226e0848107113536f65e9859f177130b63598c2c9b731b6c3464da58df6172a6cfc34d0d19366e05e82349b0f193c5c84d81879e1dfa6bfc3d115592d161a382f88e9b1d345a24d6f821214726b5c2810bed359622784989ab31a5c1b94d578d2a146a69ec9a902122e6269dc6551f1d34de0f280c2899b0d342664cfb82120dca67bc10906ed33be1d783a099c7082465cc3d107dd32c613a85f8995f09d417c48e9840a23a2652c2d319470c7434347c380621f0a62ec1090a41315e3178cf6912f083c44b4c5184122c2261ec51d18571a641b94c11863a19ba604c9850a7d2ace05d8ab280030c04000476384ee1d8a396c0cb0e590bee03c82fa810f00cc0434b3d891a35aa0eec65119c5064e0ee819296671adc67d4aa98c46315a43bc31518b9219637d868c8e1f190c346416d81aa05b209bc1370e1d06360f8818c8c13166460845eb8c42212a2b1c3b71811018e0638062815701dc367807b19623d6c6578079194a0c6465180ab19721a942b141d98d9e0684010819f017e12fc0f7800c8177006c05c82d3003202dc7c68ffb00ae01541ef834f01ce016c2f5801d0d9e02ec25f860309c6219402c853d05fe0764006860906630cc4196411b823633ba43ac0430509210e18882ce908312ec25c8509107f107c296483d855e1a1a3f6c07700f2271a2b1c60b0c3e158a3ecc7ed13fa01ec03c87d90c82191c3f8c83f1082300442147d98fb220f4321887710ea01ec03c8c0110f91f6661587d90c961fc23ecc9f90fb11fc64fc883e8fdf18b436447ed95521fc432087ef13f21fb2554c07b00f21fbc60087fa93371b64440c3b30ca5219e356861a90930dc434c851a8f931abc1cf47bb89f21eb60fb85b48f1318b43138aa88f0f10f462647859256242421e89108f0318bc314863317bd1d6606b82eb06b11d563a68b430c9e2d223a6c6550ca22cf23a2cb8f087a2d9a399c6210c5e18b45a04723967231445994473805211ca365c05501a61e22144c23b06160a22335c0d3133519a6284857e8b9307c409a45c58bba0092266c6fd0d1109361268f6488e7031c61f805e83bf2efc169418d89e234f20bdc02b187905d633480c10cd504ee305818c821716640e6403180ae00c402a8da5021600c402b87ba8063042c09d848b091a00c478a41418b2a) (ReplayFast.packedGroup 6 0x1a1a610c0d3013d30362eb844b0be128061148afa8003032c00048338b1a46823dfc5f90be6175c230474787a22802291c7bf0e8e353422585d5229e1904823852322ce356c01245238e8e20cc33290290cce35343df852b0a46190461091a30896453c82385d50b2e1ad484c8f4d001a3db48c4483398421a1a3a3d1450c82411c35a86410f7e165c61091a310661a34368914f0a1a30342fc85f10a5a1ab408a8746906700c44194c0d98421efc32085972346453c2958547194a07348c880b31819453e320905988ba4242610c64106a60d0c82c8c21228b15043df50598bf217c414e82a9233130863df852b184120ce40b883310761ffc8ae88309fcf1ab41ce4c2188ba0d541a985970a8e303604f9099039a079411a47bf8c82303443286410f7e42446a68c0d194a17e48d1868d0db630847f3919301664642652d181013d308632087bf181a1a3435a842120b242442fc85f10bae1a948d186ad07624494610810f004930861d891250db642643a38143032a0e7c1ce829707cd303632087bf0be21ab42fc835306860a7415491448f7f19043df86fb0d1a1efc32086b5181a17bc155829d1842170c6034c0d8f7e190435a85f30d4a301a3dfc775181a46043208775181a32948d18421209a1efc13d8fe70762118400e914f0d0e1e4427c913b052e19ca7f3d1931b3646423dfc6410eea1a3436886b5234617cc35687bf007e012415d82b5039a0ec414b9190981b32941aa904d18191dd63208d690baa0a6430d827b0ee930361a183530c8210847f3827b053a0aa4230841d0ace303489d91a583ee0f9a7f3c34306aa0d4c32086b50be61a9435687bf002200fc0248fe7076205241ce913302fd3f9e7f3913503993f9e0618fe70395468e37e868ca34344b42c1898b03e2030a652c6410db61a3432086db08420d0c8d0827b0bde0a74230841d0c3632948a751a18686190436d84211ad217cc2eb8ca5233e000c606519f8db646763208682a3372b040f481ef039146663569144a32f02cc6cd519583ca068a8c9c1cd039203bc6235191a26a416a8c7c049026546368b38024994b1a0c27c867285cb0b94652518b8a2210ba8c4c1a3016e009219fc2f705f20cfc1694d9d8582271a68ec2c11e65345e2d48226894f345c6d78d1d1b390f162d284a70789461e52d862b1449461615e81810795460e225850b0a593b0616b877e9d4319042f94cad9d8232b47505181a2aa1a1a8bec6cf22f945fe1e883c8a2fb4534855508d83324232814d029097145ee8aa8684a2f3012c2f844a79f52129c16c85a2a2ef0b0416f517583de068a8b9c0bb039207347df80ef1fc201240069171883e00928b7c4bd0bae107c2fb488f89ca223a8b6ca5f13693efe011801f0d9e068c7df80bf07b72bcc0064307860e0f0c1ed516b864619ca8add15b13fd459e2c685170332459c8b4d0a90b05459e2c6912d0afe12e40cc8f46a2cb065c2bf5163a29a1ac28b0cadd07a22a3a07bc39f01ee1ac28afc0b301620f9a8aec3d118d9297e50482c114bd456e5fe82c1158514be2978248a2b317cc356837ca2af044c012436786ce0da4012514d86d64532892c059017244927bacdd51eea2cca299c5330d61455605980b50ce5454e287912ca2a316bc6d2514f88c21074606514d86da00928a5c6851f1200328a4c6ed0de61afc55a83d115fd44c68989084a28b0e6c8a2839ea28f0f44378514583e60f9a5adcb5b09422e928a1c641063a095612a82d2a283144c1b686b0980f164c603456d8f7615b42da513f8de63e3c5d9859f179d44f604c8c98a27705241d04c0d981a159a89cc3d1078d44de07880f30d6144d605a80bf046944ce0f483e6a26307ac0e3512f8b3225c2896c58d0af944ae1da839aa2530f4469d51278d7a2c02892c057016e0f9c1d0508d8a2e15fa7c5c14d0a7d3d063628f8b211912be7a0899d095e3d12891c5d119d1295e311862d14ad448615c8c5b0565447e3128bf2a23b0edc57d49d595fa275288dd0fb06f9444e21e9112a23327ec12f8a62a22f18bc87651158b363692889c43b16294446310864f21d9443e2e9863a87b703941ed510d8dfa0d1420750f5844243d2885c4810c2d442635885c58bb6171214ac5dd0529441e03882b6a20b18c45985103888e14b2880c3ad1fff1bf47ff50ff84be435287ec59b0b7543561bb837101fa1a5c86a852ca1f7099c13b8024a1f30a642ed84770c3543de12c8f58a1eb0efc57d50f38c86137a878c59f123543be15e90cea1db324c33d82d7219d2c4e21e843b162543ae2a78a1ca1d3166c37850e78302071a3b2c0470ec921ce439863aa1cb128426450bd8dea42f278ac47d1e2924662a98918a1c7200c34585110846176c21750e1820e30f286fc3cf1895437612c837ca1b7041c1bb50d98a9e2b1a86bc32f2139435621885e8a1a719448674f1f9e3e071a6bdcd7b0de143463178678a19f174431d50cd84be0dc2865c20f14e1432621d8d34a18f1a341558498a18b10f467950c3841e22b2445c6bd1115430628886b0a17f083c2dd50bd877a194a85dd099008a072a85cccc30be142de14f861aa16b0cbc33d50b38dc2071a858c4a11f9942be083837285370a6c30c50ad8db2103a855c50f0d6142a627884b8947f28f457e8a3ea14f10c469a4295852a186a852c3b11ef9)) (q (ReplayFast.packedGroup 6 0x13ae4bd84eb0e2517d63a085f4a12310b425e4ffb8c861bec7984f198c8a09cc78c4d9f9ff6411c3a08cc32121116637e86451b3d050622c8140a4c31b6c26f43a990de011c1d2411f86ca0ea408f8380a4bf0d941d48c02a1bb0d941d390dd0bcd442e2ed910aa4bb0d941d48f7c90cb0d2c3228864a4b709c48ec52598c960be292bc021002e04b2518c105020e252a4a8ca31020a041c4a84a3192fa040c5184fc580b20c847e252558db21022929ce491c4e054c6e55251a28614fa927c1f1034530a61ae825f1b3a0b0461481ab06e9493632786290cf1297652e83e6a49710c412c8c4c8487090c0e24c338c9644f2554c32318651cce36d81cc8e471c8c554873316954926267904c910f123444346138c261ac2923c58f0a59491615284068417082c7de872e96cb108c5b2442b89e210aa921c09b09bd49061be8f77008e04ba89fc6ef0d7644fa8fcc50723f135fe6bf8af68e1703343854a1795ba259c0848a16a47f45341ce51658b1a459291ec59909a948ee30a832109ee19ca4bdc413110d1d163a28bde929f228c4bd8107129d03e607c819aa473083c65c4c918ba6324291bc2091ef148d614c82b8a46716640e4523184b24762917cab101fa489a916c08105820b82915c58d18f548a604081090369489e1d38f76a44b040c8224b938c922e4a911c34b0509488616090ce9e6f192c79b4a73874e0d945394dd3891a374a90fc2a70c3548762958464a4370a6430d92198d5a0e6a2c2c50f0b092eee3238bbaa42f0a641a5864505660ad41d8800905f148563228c2c8b83165422b85c10d9535ae324845d1ad51c6617b80d701390d862ec826d0d9503fe1b080ff06e5018e38c8062a41b4834519521381b2316a908c6d70dba1a32907ca57149a189c527520d887a28a2905c0cf1a65106e20d8618848308ec1208370a41326440848b7ca40f1ad435986b724014816313892aa407231c12f892c92ff25fc0838952a4032e1c5cc8621171d47fe34f8fb6a3fb1ad435b91fd0c4e18b45c051fd8d6a1adc5c2862317190d0e1a18297057147ee499810714b147e629f8543000547de1db8ffea3eb0f044fa51f38a6a18728f8c3271089206e35b881a981330242c2457785823c9a215c42b0aee12fa8f7d137004917262e4857c8edf00543b74a55819e29528f6c041014547ae13a91e98c9217ca8f3c0d90461057e0af8024a3cb0d7c1b94c218d6e1b3c2c486e2807300e461051e387b6107c00651598c9245628f0c4f923a1477e32385f8a3bb03bc079857ea3b7165c29651d9874e1e628ebc4b3085d475614a91b500490136063804ca3a70dec20751d1864619ba3b8c7070ee1138e00f812c866b0b6417e833488df105c271846ea39f020445851cd8336472e009802108c5264e0d48033010925a632485f083cf03640f38234924b00ec09948f181b208d2454c8a915e223c41028968915322a44c98203124922a610782091151472620f90a89817190460551c78db20bca8e2c0090561470e32282f28cb319642d086ec8f2f0eb41cd839f05720f8c1a88796a38346d48a68f7c93ab27544e951bf8baa3ede23e8fb6a37b012c14251bb8cca18628dcc3bd04f20df48dbc6ad0ca61b642f951b58bb6120430d51b382523dda8d8c6ab0afe160c21690a8a35f1b3c2c68c2ca35b0d4c8d5c3ad23530a6415951a7857a1dfa10ec21d07ca101a81ac27910dd33be1d78221080d0e961d28f7690df0e943cc48458ba240d42f3470583ca066a236c415006e1c120c7c4e3082e11b2072c0e503a2063a1fec3fd0dc519a62c48668827713ac11d813a905f016402b8cee8fd70d741e447aba34e1eac2a1882e8f5721143f58d1110de20bc2a890110f55469e1d38d00a343054c0a88db4a25f016402b908d8d5a0e7a81dc35d0d3540d68678259057a0bca447c59b111d345e04c912e980b192465846cb8c8e30121fac1f70d95021e065808682db0fd40b647318b0e345a273c58d21191366324903a8517031c14544d789b21b8426b428f8c16139c81a828e8277182c398813aa33300f47b8519180923d84097515984ea35a28a8c03b00e53fee2f8904719853fde02484608fff040c1b9452389fe253210dcff70d0503d605e80bf0cdd02e632080b904f20e9c8ac40b98a46166432080b90df63294341864d043603d440b8f57006220ec3ff86bb1f3b0f44377421b8c821bec7fd86831a9a3e7426a40f58c82148c2cc80b90df61a341aa8ffb0d063db48238449004a03d42d684f71ba903d610d9151018502e62918f6d0b3219048238ca501ea115c60685f90be21aac356852d022a009402b80b701720f9c0c240f581ea159a8c4c87f09a9417e0a5839e830b417c1ce415fa29a377207ac0f5028b3d5c0188afd107503d62918f6d0c82411c0a285f10d561ab42eb91890c8205142f885d70d5a1aac82385231eda0094087815f0c8217c42cc80f50bae1aac320818509a94626012810f0332057a8aec143073d05163208523028a17bc2248bbb021e1ab4355815f0c82148c0a285ef08922eec3568ca501ea0ec41cf9145873a0a5c7a641859eb606128a1c6af073940a61a186670d0d05162918f6d0c82411c2248025021e329435a8513028a0ec48a6839d1bba03ec52e8f4c9edb190422d9090994b190481345238c82148c1a58fb52286) (q (ReplayFast.packedGroup 6 0x7126fbc2d71bed4a7e3238d689bdb01d403d8dec9bf701e403a807b1bf51436286852ca18310f4265415fa182057a94ecbc917d62f9c5f181dd17554a6e36786b1252f145c94b52998446164c0e352978a2a009293ac6ab24e908de3258236860b166c2dc42c7927a2afc584916517fd08fe11f8305058d3ea61268fa907351e4e35b8792a3df015401d91eea52b097c3885293821e0712948c9fb13fe34ec4f8528f92a2229408488c4a51b2fdc5ff862117d54a2e4f889fb0c4227a2393c72703894a2601580cd02ae017a393c72703d93c4679d8f10a4ef1bec2c8868d09b6035c66d4cc38c9249dc26c8cc295e707c42788f8d00422bca66dc4db19b61352943d25710814a160c085830cd213c442052838aa622f2824c1f1033d4026043900920914a062428f8aa4ff0d2c234527d8cee0fb293dc32307cd49de93b85f0a4f3052c07d52778e820a042fc50b989b242e218fd14d063d25fe132827300490c7e18f923e918f231c57e88c8820b49dc4bf8105020628ca93bc913114e0424463527581f61712939c6ad0c3138fe7258e3f0bc6391a0d6c4370a4216fc0d684caa4e30d74857526f9c3e468471e526b8d5a0db485c48ed924223b410488a498a32f5c62889a8a40f096438851fd834e32e28ccc275213d261629b8985044d459e277853ea0ab0f443f54def8d461aa435781de8243066c2c141118222048401249938d7e37ba0b4c59702d10cd606583348e17074c38540c98192264a0edc01f20a900060ed80009c2f192c70b45c98dfa1722881c59522050f167ed83c49f4b47f490341e7869a470a026c0290099058e0b181e6982313cc60840e5834e039210ec3af04392a162c48a8483fb06fc0fe41ed83da3e928a4c6a502ea186c27b86cf1eb6474400650ab80aa4662172c24705c941fe69f91489067143c41940f786da03da19fc645067d15b627c856c851f0c3414750558026459a7dac6cf21553dc63248fb49d5b0dac82a4427883a109c296413981aa04e2530c0471ee1133e022841f099e118a441c3fb0dc5020e06588830105230e09381150b89195e4618eac86570cac32b867a948b193483e4a158c52447a503c6451035230e503907f148a49ac50a85531186083c65c8a60a4db0d44112840ea4d7335c7564c9b8d6a326a934c247000d499e37e8c208ae3061c2b8526589f219ba931c4ff155615c4873c0fd21cd49161d68bfaa43b17543655165840632e2891c2991eb9447e32a8678a21b088c6784d278d6a349a83fc54b1d591dd63ba8d4c8e63060439850798df641ae2c885caa08310c46684ff188ae35327ccc649068e3e627c2c109035d212e12f884a9e773cec5f9865b17f13cee328865517dd3c465fb8bff0c9e2ff26f7c5d30cb6183a6d4c5b322c935462ee82d2815b191413a90a1015a3ed2697c44f1a51269e29589a699d3012490e4cab81ba08d263ac0490a563d84099479986ba0dd21d5c3ab0f3130c614e868497ab173c64e4681a0f2179a275c65b221d014e02984ea803b1a0436b801d0f222f541d68f8096b718bc3168b4e8d0307dc5ad81c917aa07340779175003a1e447f084f912c60c8c37e910d0dc60e1c339868121552ace093852b20fd00765ad8bd5039a344402d8055003a2d6c19184f90cde30c46a88ab30c82190c2338499028930c602d805909f20ebc8978c3097ab0c8c8d24b6989f245aa340c5c512c600ec34080de96b716342c987ba96af05546d44b178d5a0db41b58cc31a512576081810712b92a2692b85df1ed600540964a2f8dea37ba4f2c44f23bd06862788caa8337066c0d081f10af9269e0248f4308c9266603e82d9195925ee00a801f025d253e0598ff08f1b01243c6490f86f6311a460c94f121e041408488c0921f243c0818a2e92eb0354050495589be162c25f84d692770ebc63a42638916098a444c1c90082071a43dc0470086072a131c263031d1f761498f7c8f030b04844470981e63cea331d2451eb917263228c208b3b172463d45639d2e130c6fa41fd81aa0676020809c82d316242ca816903fa16740ce84a10a8a2f020cec59502d216743c085270a5216242c785450a8e150c49f8b4f0cc606747a884bb1c5e3c44081843914ce158c5f5419d97b224fc1028b4f0e12067425d470997b224fc1028e96833b02fc05a8f5b097a008400b8e1d1d1e3a4c0ce809d00e6122c697466397b2360c586459d8a8a2dba184c3ab1eed07f683581698f02163c0b48bd50a8e3dec49d41698f02149c2ca86e102d20c242a18b170d9218c40fe8b608613162425083090b1e16242ca8f7b16b505a63c081690b3a150c2a389008b3b150c9128529244e28920b4c1690b2a149c2ce8f6516c116762ca858916ae1b840fe86c30d2215d40c38a8883fb18ac2f885d516d105a62c481fd02d216fc10283098a8e24720fec58f098a131c21c8081179627942c79159208105a629386db0dc2360c4aa863302d218c42e685f115f23e145f4416992aa18ac3198ce9098e01d4040807f0b7e18fc0fe85b90c72167418486630e1205a43ee888922b221ea4aac4c712aa1a4436149558b7e06a47964781934e1e042a1896e8f031e042a289ac8f0316544ba8781224626623c0c5270dc217e412c827912aa151479589ac8e471c8c3c087130c6218ac5ee47138f022f9c2f08781223d) (ReplayFast.packedGroup 6 0x71608a8010828718cc0a183b1038a2bf4529892f21c2150c5c441438c660c540e2814306e9071636081c516b62b2491c88f686eb11f490d4315853244ec31980f50d823d5c14c90f900e248d415b915f062a3f3c83983590eb24a4c4bf41a98a862e020a1c3cf206e3dbc4d940f59f8e03d470f8e1481eb0a641ba80f5178e2bd41048143132a293c91285471255050e1b283a714e20e6a07ac3750d8218cc07a8e3d038a2d6c6718ac881eb0dd414c90f901ea2a7c57587c514820d941d3925b073e27847d48143035208cc48f82031cf11f161ae83730f8a040c1d8891e8f8b0d74388837304b2040c71c40f586ea1f141d380f48f8b0dd44ec80f507621f146c18a128f8b1cd42a187c493b3360c53740f585323edc78a921901ea49ea1bacb850d8218cc7ab83ad053243e42ae837515fa2aba1bac3751faa1cd408189b395fa24ba1bac3ad053201c41ba9235056e195c193834704b245dc4d9414380e2047c0a1455d86ca0e9471a80ed073d0dd61ae829900e248d415b8347068209641ba81091eba48641e7855d0efe27641608b829ebb186430d847b0cdd050e7ae814300493d761498267056d047e13b811e9eaf2bf45ad4e3d965618cc5e34e39a20e247a71ac7a710dd387e3138e1b95fa2f825c2cafd17d126564ca8b851f3e293a70acfd317b936c628888509b5b08b47c04d9f8ca219e26adccfb164131f627f818718f934de3228fb89a3302649194d118582434a5a2c347238a2d12650c6ff19413436328810a96b72cec5ad8b4c9a034a1c8544cc3977e0b42654c50710a10c86059832100e60ad2640c547046508be05a80bf045d130e7008efb09863bba018c0310395306653883a2977721647ee8dde962f0adc58b82b296cb0adc159803f162f036c03941c5838a2a02559c129244d143600482ed05690cee1a8833a802300442864aa9802234da54bc011253529860089296945f004493a415f8022057a4d5c01114c125fe008897e8223004408848c38022330a18fc011063d224e00890b89117004493548858022230a19cc011067121e60088ab28beb00442fa487780222c5a384c0110e11171600885c490a30044884483f8022470241dc01116c920de0088aa89067004491f48318022458a3a0c0110e810cee008833a905f00448ea48178022367a408c01123191fe600888328feb00448b847c3802245f23dac0111ee90d9e00883668f5700448a647a7802243ea3d1c01117751e86008883e8f33004443b4791802226aa3b1c0110ec51de60088790868b00441a2426f802209ba061c0110185009600880248d8b10f447944d383020af44e344138bc6146a1e0c3471bbd071653e862d14fd0516325809905ed042e8f8867a81772a5c36240b78c8a28ba057c3cf0791016e21e8e0c80b32c848898b3880af004488d4055887a2b1a018d1950399006e0678778803300440929156802300c400883c11a1a004600887a10062016c00d80190f3204ca00dc0310826205c1a380b7015e006400880550036027c0e281cc8037015c02a801b028a00c420988170176166408584d31b1d015e02d80551a32320202ac031102e016402b83ff105d006e00886b9102e00c41a3801b0d6a0a1402c80550f460fcc15b47a38062016402b8f5c828b421c0a247a18a860512209c03108261e661db8d008827004400c805b025a00c420987b51eae0eb405b80af1a32152411844138f32016c3d385430f32016c20987a28f331e6457e87f88f331e642a192250f851e6602d84138f424112091c4130275016e02d8031077e016402a82b7024609e43fa82590f5603f43cc88108f5700c41df805500ae1eac0bf412380b6205c0188347077e016402a82b70022006c43c82850246154441b412380620efc02b80550f5605fc07e81231fbe21423d5c03103f608ac2df87aa905f0fe41d048298456102a02dc551106200c402d8059105e44bc41483cf0c36166c41d881706a600c241dc83b0d76222a41dc6f110763e0c449481780b2015440b82b890630efc0184817875a00c23dbc6ff209d1ec62c48c18806300c492c88310f6e3f4c3d84031806215243d58a9d102d20c6018854324b21edc0188885255a1ed440b80b7015e016c02c8055195234446ad82351062054c6d88dad0c0246826adc549006122162a78884995300c42a78ca90062496440b87b51a23083c6884ca9806232a4688c5490f5532a605b9259015e16dc11a912500b200640088d1119523852688d259016e02bc2db8235224a016c00c80111a2232a470d4d11816e496405785b7046a449400c80110c02387c654c3a7026520c602d805900ae38d471c86011c7900c63db8031106234440188fd3106d1ede3db92ab0f6e496440b854f1ab615243da8ca90f56166c85f47b7902e4964018805b00b218743268d5b1952166c69f883b0f6e152485f87aa9253126c49452ad87664492955cd111ead49661d891249bbf026492c4c818f6a1b1c35d87b69053016c02c80570f9214fa413c6fb0c8a320240bc829102e153c57e88269abf2cbc3178bd6978b377c6af8f1a86370c6c6f741ab82463dda0d4cbc505822a7a0d3c1a7035606a470e41a79bca069c6fa52a986320bca953cabf0c5e2a02065ce0101963b5a952c6d7081d4a8e5d5859f179107162c681c4a54302046f241c58346)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175c2ec812a815b1924449406d80da1524056854100d903d660686b50be21aac35285c4815b019c03686fb24fe01b403386c1017202b432080f5050629ba056cd4d0eea112405640fb8aba0032056d0a10c821bec3468b631a9a012c2ea86110d6a29943e1899d24ed01b6036854300da019c3208817015a03ea1a2c07107620aea056c34b0d0e02b427b84f91ba9065600c922681f7019c03683450c82205c41f8ca5156229c44d08877074e144c0a580210026076c23c84911baa1b1c07e80fb032a16d482580b5226a467404f87328d8f1b1c57e86930d7a0dcc52d44798296427c0c282ad05521264343847922d52ac643b8641102e052c1cf839d0042004c18f851322662ac41f3915f234a3e2c91d809f18e6467241fc06d00ce190440b814b14e232944d08877107e17e42188afd0d8e1a4435e851b172120fe0c28afd079e22a441f4ab1873a0c7c7a64a718aa201b24d0c06d237e019a4aac2cd0622328a41fc6c707de449a26bc08901ae46020a3c3af07ca051c1d0449389ee1262227c49305421ca21a2c44f0c823abc4f28f6d196234bc2eb84d7070248f440b8feb10ee0d144aa8d651baa0ab441f49559eb614d427344d78c82135c4aa84df09e6467a1c0c09b16c646021a2cd2f0bae1a9435586b5029614e48558d6480db019c36080b900da329457e834513423f4c5a14283a08e0e9c1b28279050617cc1c085d702563fda4d0c62b1342360c5e84a6f95fa461c537862b16463e7c4b74a6f97223e7c4d04a658c8234a43c785f294af3f0c17a47a38bf211243d1483f830a0c7c8d24345960218ac568406d8d82019c1a28d4d2142012c2ea86410d6a184441f806d0ace303428387c3096e20c436891e322be1a3403982990b8520fe6a6845700da159a1a2c6fd1a9a428402585d50c821ad4308883f0ace3034283883123c60f941a2868c907f42841d78d4d009620fc37e829d08d1294e7b5913681eb1bec07a8643201649da527cb5d17b529361b2924113c33dac8a040679fa6019a4ecc14b2481019e4ec80671c3527664ec854313c2188c0338afd126a2e44808922f14b527862a889d980ce188c31889b395fa2d0a4cac5870dc524be283853e90cf19a427886608f8b08642c6819719a91d8e2878da88e871ec48e686688cc314242c4859c8c23199424186168adb1adc36785090d6115762e183c48a77061c796446788ce1262095c12b0ec5087672481551b9507ce00c81cc81eb1bec321868280cf03d414c91b500da019c1d683530aba11641599235007a1eac142839b073e177414a83e507c60c4c7db84830186484c7ca92a50ec1019e07a821d03e6019c57e89d883e701b40f9406780ce087457e87c480cf03d4033806d043a2bf4497854120222652033cafd043a26cc07a806d125e083c14c80670c3a49cc29c8c1880cf2bf403343138d5614ec30d406781ea0874036829900ce15b418989b3219624ba2b6c2990a6a219a033c5fb053246d407a86650cce08744d9806d125e083c3089011132a15b40334611923e0f6c0a681e91e9a31fc65e8c9f0e861cbc7de828c80cf141c35b86670cca0a648da86111baa3e2c417816901860ce40338375056a17164d5852c8adb08744d980f500da24bc80889950a0e083c14c91b50d521ab41b6836b0f5605a435b8f2306ea14b44d591ef05690dd60259094843b03d414c847d23fe3edc78a821d052a219c352864d0cce19841ba859b0ada34fc061806f01ea0ce424c8543056a20ec0fc91bd0122037c0fd85490b3617142dd8af08adb16bc2d9856c8b8b03d4061833900de0ad424c85430a6e20ec8de83a303f202441e7897901bd0dd67db86ab0532087423e8dd51f1620bc19c806b056a012c24c406d853205241d890a5107e44ec036927300d2199c15b9133008e05fa0f9c29903e50876332847b0c3901b61d68353246a46ac01e82990b560dd410e806d0b8a0f8c8dd80c283e70d941d381f293b328943188a528cc30a641b283a7073e19841cd49b3a20a2f2a4cacb230c622e22497c92f0c6224024bec49b15091f16568863115f107ce1cd839f22be07cc83791208cc307cc209d02907cd0dd61d882990cc2486c1d0927309ee051c33380c3067201b491a41a995fa2fd207ac1a901ea1b0439186230c5a0dd42a18b8c86eb18b43118551126240449178a5683531b0407a8631035215247ab41a986ea03d431886c11eae0eb40d443758d8203d43188f5706ea03d431685510a86104c3e28b7b12fa3dec48847c58c5a4a3c5584413874e06a21bac37501ea18c43e2437586ea03d43168a6501ea18b414c847d10ce42942a1841312222dec54e8ada882703d4363869108263caa48fca5d07b503d65c280f50c661f163608f568f13152439140f58a9203d23b1c11700491d661d68351080d16ae1b6915c828716ac78b40f581ea050c5e38e3d0c4e2f0c14c837514823edc2a186ad16ea4294808891e86eb489c8ec8299236a1d8a0a1cb8501ea050c1b286b90c4e489c8ec80fd0ec604a41ba8b810a22147427f85b9174e166c367858d0d1615f21bac2992369050e3138e1b02860eb431986c11eae06a614c91b523fe3edc23e8f150d4a1ab42ee921923c247446ea8f4700d60adc41d84988287189c36081430e461e245268375124e1cd408381a886eb1b0418ac5510e45) (ReplayFast.packedGroup 6 0xde41cd829d08121b4430b8e11038206dc1388ff503f60a64126839d04f2099c35c85370a66089c2ef8423096a335c43782790c2e04a40d2827115e2019c946805b06f92bc60ba8af11e223c2c73b8ecf1c1600047704af18d861aec81f86bd13e62ed45f88be121ca2e423b5d0ed1c29185e35c886f04f20edc1bc861713b20e7c14c898d053a0e7415082710ed63fd41e289e08ed7263435c840f0e6f1b444f046178a86018225ac409096a180e368868a896b166492a8407037e13720b5c16b16d5016e2df8b7d16b22f2402d8bce87730ee44ff43bb96da2f9c5f98bd517310ee64d68b4d19fa2dba1d4c43d17310e163b184b50ff10df65de8c1f17ad0a3e36d8405039105ae5ca8bef00b62f8a030c16b0d521b4403083b71eb20dfc1558f4f23a505ae1db816a84fb077c178416b80c21ae40b5886f074a0ea41b282ab05423d3c20383bb24ba0e7c039814b14e602d402b87a70ed6200c34587231e4a3af4790828f1e3505ae88e80611e9e0ee40b5838480c30edc030827d17f60f8c1f28d4f018616b478b427d80c20edc8d9811b19ae159a067c5c11db63be46e78ef31dfa00be067802e84d72bd4135827d15e104ae5898b1a80c30edc65086a906fa09c41db8ca10d520df413c83b702561bfc65086a906fa0dfc39b8dad00c232841db812b0a96180c3678f5b0d4a0d04729830f0c2e1c8a650d035076e0d940958e1b1c3e0e7c65086b9053215045264e1f8dfe1024207822d19420e648904e1b82560edc2a0854d06ca21bc4ec829d073d34fe4f4862f13f504ae1db81910255180e354837f06fa011c36882711a7e0d4c1e291f680c3003430183c5053a018270acbdf18da2faa27dc4fb018504ae66b812a9c230e6c14e8406825729cc0958e110e460edc7804e118f4e21ba479c8f511ee1e1c479412b99ae0d4c37e83b7081e04ac0b783a482571bf41db840f178a3d442b38365166604ac82d4ded8a6a13bc5424de388762ea26f0c52b2321376e937815702aa38426d8cddd1b620092232c02108c90ee690983b89b4f165c2cc845e8e5746846d3430d861a1caa25ac4b501851d5649e862f12591cde5b187368b831d542e04dd99bb217fc3008ef89bb33acc2fe8eb887770eec37c840e87733d3c1c2416b87721bf40b58f769ba7031c0668df29b833b4c768848b1b892f1605980bd04612cfe05981de8eab1d5459f47a38f462f126d6c3c5081136a66f08dd90c6a37026b2cddb1b8618d46f14d4f8dfe36b23bac7751e0134fe7fa8f81013534be77a8d4f1b951e4e3238792885f1ab4217412b8d5a176c2ee812b06fd2d3649f8bd9040a26b259fcb3f1699320e16089da82d705ac6414cd59e02372c2478eee997b10ec3a6c51b0d2a17922e0c74d1691137e367858d1a4d0d863a087ab166500462e084570b2a191c8c184df008600441b0809b016a12fc7b1495d8a12257420f8582907f191441f4cb19bbe0514654c31103bd20fe1a58299107e0be2651d05523fa1cd264fc5c108ae0d84140801080ab10e402a4c7f8e8225a226bd15909ad31ce22b87b095d711e413781a892bb14248b48668904f1b3c2c3882691cf080c474489b913625744734a53824e04543a0498f8c121fd4619495194a604ba4a7d28f12a224423c8c94f0f21225e7eb889692cb115c8ef42838d960a0c2e048e992ca083c4c748a191423e5c4748aea8537177414d4c198df247d20edc02103b5303636a917288f3175c23c4c0b80ee37b2285c50b220526660b781c10a5204c243cc6d3097114962928878851700a4145498d86ca4902131c437098900be017826292c30c9c4cc4663875a198a2cec50f0b3911b603d846c91432584450820f1319225e44b894a90cf025c02484de89730be417b833d05a504d633084b9017e04d44334903887610e44814743817e1d0a5fac84305652fa6367850f10a11e9e1b283a705320e7c35c814b21c61e9a0d0c00d1eb6068429f4bd18296015a5e5c5cd0d5a43dc2f34bc7a43e12625c6c0670d9114562cb81c688ef176c23b84410a2a475a3e2c0b10f892e265f4862317e921a61758868970b11446024b8388fa20ba5c0d2a905692d763228a5703cd1246248853e96b745547f4438180860e0259ed04d03992c0657a827704ce2bc257cc59b22a52bd61be8385024a0d9a578c01906ce0dfa558c3bf196901b622b806c94e3190c93344d78c8a0d2c658827509ae0be2537c64508ae32c2532ca5705e5296e3268c0a9367035417a49a18b3625f24cec187079924d632587929127175483248778d6e32a241fc00905691e8e6e98b3d1bad1dd66e5848d1de903e628385890afa160c2b685b301f11b1e0988de48243161c09046c18df61c3a315c66509061872308c2a1055a0e7a23cc44920c50c8615d838d056909ee15b82bb052e3cf20d4c6470f45019e0338543064103d60c08d9c80db165c3238c0f23be045407a406780ce01b413d84790352189c5398afd14b517161d683470f6d15763248cf888f3019c036827b0352189c23c8afd126a40445c841a980da019c13d8fd3035111e62a8832180ce01b413d83210c4e18cc4d9432195fa2d343158bf484f71ad42ea829920fa3edc39491b52292120c8a0847904d20c84337426984f609a40124321862e41b41ba832088f30a64394848320fa0ec48e8913a8507)) (q (ReplayFast.packedGroup 6 0x15c2a991d9022605ac02b91b90d7209dc0978737110105ae2a2805682270c2402bc0550d72015c0e0836502364764133811302d6065423a856682d7015432191d906ca0e9c00c86fb04f21a0c7c4839a8227015c8ec826704b229cc92d8055171a00640b58195035612cc8a9859b1e2227cc089907f00b506ae78889f30226016c58d81aa82d700645c691d904b2496c53989f30646044e089816b05050c8e539878885072ab44f4857717c5070655980578032496c1d383650382015c53991d906fe0a0c92e925f0e120a5c7cd83e685070d941d3837f04ee015432180190d7225444ec83b90da20e747f68c3080af070402a83a724b6015a13cc29d0d81070600c8b8d0d7205d478881c1244e476412c827904ee14cc5c887230aa2362c4a841c1a4b60e9c1b28fa9171a3c440ba80550a8607043918d931d9e2ccc43785cd21b9070613c828283572ad455685eb157d049632386ad06ce116c2fb411f864e3eb2079c8f30569015635c8019074e03cc92d83650236489c8ec812504ce047c7f1854f02560154367858d1022143c7da868b0afa46c429b91450461015600c83a706ca03cc08d91d9244e049408f86b924b629cc55982670a9e04ac2a58fe308be096444086d102be2c042e684290f460152095c2a10c0601ca02ac7a700aa06ac2f48a9d025506ae2ed8719174d047e1d380f323b2099c12c9227024a03f45398ab306ca2e3400c86b90e8a2d6c0e0811f03561b3c408868b070a454c14b8ab883572abc55b412186462c4a08fd161211503ce07986cf074e0d9435c81211eee29cc4f081ab1efa0a4c14b811e83570d9435c897b149a1672090c0f30d9e0d9435c8661244d045e3a191cb024103ce0d585510a9e2e341d38a73244e03f408b801907720a5c8ec825904ee0a743a2812f01e62cd20d5c3a724b629cc91391ed166e06ac1d3925b244e47b4539811706ca1ae41dc83ab131a2764150829d13c20f141ce43b986ca27641cf41ab971a29cc08b805924622e2208bc5430a8a0e9c0d5801924b62e347bb80fd14e62adc2a08117169a0ee45628b8b0b9e12d43128b5897172ad44cf8f79176512d65a38b1521622ca202cc4b500b12e265c48ab68e8b14cc3a28b8a972f35fc5f54231857208c4837839a96b3405c5ac8973150e48dc5aa4b9182d6044a1d4c3a916d92e2e2f486950b9e147c5c747458e8a17ac5fc8b6d0f0e2e62437c86f17c5198609a868b0cc12e262f48c4d0b9e2fba5b0cd0b1a292d3647788b11216229c83b892293e72c2457b89f315fd2a5e3b784230bbd0e062dd8b58822f27244b38ad3152e33f202bcf77022e16548d98057088e43cc1c091d88c07457c1cd405786ca015a23ac643088211d491e8603218d293635c86d514992cde8ec870984ce006435c925f24ba052414b829d054244cc1e2817f13c2047e1b280190d72047c92f8149234a057c3848025085214fa2cecfb51f5e167259ac36513b20e748d2853f24761a1a58dc3d1227d2c4e7a691a50afd2bd62f388a095e3195485a476b808a1daa562c20f04062642256c4ad152e083c4c84ab797c62d7c5ef8beb21622eaa557caab0a4210f45aa4a9791de12b44b34a4f968e2c542508b2893e72c1488889c893d724e449e8651127d0ede1db88a68e57376c3958da093970aac34646c591ea1b1447b4995807e01ca479c03f200601ca437caad058227a23a1d06723921d0c42047a791e623ea3b5c031013e02c40d14755972a320c54746278c4e37e45c54719949e2f6c5f08bdd03ba2f0a217c6af085d1b0e310810a8d7b1b3c68246bb816602d43384359862e0d62318c01700462a5c25d46279736361c5cb4617973219445ce44fb8e320bca25ac4b509f62e1a2edcb3514fa272c3c08b368a672ab45f38af717d644a45ef44fb886e10ec5af44b5887210ec5a8405b80b64a32256c20504062bba1ddc62112790ede491820911dd0de61bc875486fb1b3c4ca43798c6618c44954271816609f202acac9158a01542f44231817a02c41ac416b992617ac5f7411397f2324c5f3401980321544030405b9712189c3168be0803300642a4806080330e9402d8061076e2bec7ff83e506a6044c11890270da604a41f183cf1fd6335c437827904ce09643d3816b00ce00641c286870c9a44fc0e0cbfd16de2e743c38bea82d721bc1bc806119ae016c7f583b71ffe0f9457d8353022608c409486b9204e1b4c3d3827907c60f3c13b826700320e140af86870c9a05ac89f8bc116de2fac8098b9c82d70edc02d8fff1fd621bc1e78f9304f209c45e58bad13d62abc5b08d1d17c9044e037923516b5016e030886f04ce09dc30b811300b60f8c1be827107ca0f3c0948cd706f209e41db816b0db61b542c681c1081e0a741cf83bb00ce4a34788913e82d70184437826704ee185c089805b07c60df41e78cd706f209e435c816b00ce4a3471a8709095a1a2c788913f0afa166c37944ad9e22337a0b5c06110de099c13b86170226016c1f1837d04e20f941e7812919ae0de413c83b7096a0eec1cf82a109f6177c23a84ad02d513ee35c815e87770f3c35c85370a7214cc7d7817522a645d40b58f6709f505ae2ed83bb1e224a443b5816a8bb71b0c34986bb0d7a27cc55b8c6917e112d60ba818905560c3a1bec47d1f6e0a6430e85db1e8e19ba02dc3b710de) (ReplayFast.packedGroup 6 0xb140ea81491c89029600d83e9075a053c0d2822114fe00dc149825907ca0e640bf810f023202941a38f5f19ae02a45ab8e4b1c7e390403385f481530fa41d6814f034a088453f803700360f94149839902fe029466b83471ebe046408782591b9a1d5c6df40a5814a37146d180d103a6084c3a98751200a1c8437282451b5628b46cc40a596ae0b1472180a903a21d3c7198a2d1bcd006e1f483ad029e06941108a7f006e09646d780a503c60f941cc817f1c6e043c08c87591cfa295400d871701ce1c8472c8245145a37ca3acc1e3052608841d68259068e3d7c66b8e8b1cf21d5e03385e30beb17d443741e384420eb414c825921ea102c36c86f90bf215445ad40a5852e0a6411090f5075a073c0f18e89014a1d6420586d90df217e40618b5b09ea1262052c14f014a017c38b872104420eb40f18e89039e06941cc817f1c6e043c3ab8e59145a068c2bc8df31b2a3a1253fce831b8e00b45ab82c51c8e07541cc8ee293e727cc4da4247848e3a82510d0f1127d23f647e8b8d169523f6510855311f928865108a7f06ba15148578b1e944300645104b41989e2d025e1c103040a3de20b2c16519891d1e5a78acf07a22a02140c747141509b6140826d0049202635688091fcd035606a8fc2976b2d045a7865b168d2eb617f8d8c96571b649304aed9656083c56448e9839a0724077892491cf23a410288e715d9015e0258056923f0a6430d841d0672247c1ba883092ab019c6724247848e25525d3c0030d051336328868f0de615ac82a41e78f0e096426681e70c9a43ba5cdc6a523d51b0e32786c297233d2463d4b898d6a2e2235dc8b10582237a0f1c1e103c638dc1cc8e808ce344d435d8d9b0ce12ade0e68ab70395119600984649717341c6d94b898c8e3cc25aece1d1b66054c71d418b8186062c0f4914296b71c8c7454b598db61ccc0e581e511e12d361b18bf4966f480c4584b358db6103a183cee91d9238a41838e6c9637163c2e54b17958241bc17a45b5853a0bd20e0c1c125391446288918b0a7e13c42da4b1388a214cc2f84a5394a62c4a0d3c1a71cba069c6378e129627192425c44ab8956102a580c7ab004a057c0ec886894cb0fe44d94a538c92176413685f6936726cc532431f84ea27943249159063e12e404b8741211e00923eec27513ca19241a38b01168a257415887dd14a52c0618c8f98958b2ffc5de8c51183d2ae6290863b17292ade0f28caa956725fc1784ab1857a42223b5c76b0c1121a61b6886894a701a45294a7394e622c2557c22b0dfe1bb42cd85ca94e7242c098810501424a844534a5d97fa456c8878bf694a711e40124a138f4e3f1207bc5d520fa0a6430d84f701ee268c19d40f78532175435a907d229203dc30d84f7235209a420e85f123a24952419c59f0b710c7e00980210296144c18f8832917f284c10788be8e53194c36c8cd31ad21b442ea86b305321ca407b841d04d10b2e2cc82ca8893112422d87aa949b26940848b94945f2e3c084899e93e7276c0848942895712ac20449e784be436a4ecc65121a1268e1f2814d0741263684d8a2292f70a6400c8903188e249415b495d86da417a4a8c14d03d64942486d2570a1512f634584bc920b278c458820512851f261cf83a10f920484939490386da03b4797483d94c6188452c447b80e2006414c883d246a1abc0a3833b08f60a548de849886b31aec1ac48f3977e13ea445c59509a910be240842e8fbb0dac3ee48698a2649e242dcd510632186a414c299236a2c5c3d5905f12fd0c7e18f8828907b0a642d590f912fe1aba414c3e7234a02fc9404811a0360c641cd47a7817a02fc339478d85e60c64158476b8132166442c876b039107161328273038a25fa031cdcd00c6380a047c08f00e51e2619d840c8ed703bc8c747619ca630ca3a2c73521ce1faa0c3c1870ae50b7e12f82de8d830c9c3604737853a18620cec19d09711c6614c85de8e130d4c55846c5877e0d1c65a46af8532441a330c905121a10dc47b462792061b12301c58912b914962788d008a1b045429242ef85de14322edc0190ec1014e24480528b3b0d345ae455586d6222a09ac5a90b95045e2c785090aaa04d408b838e8aef126c26343f387e60bc206dd0a123520a6483e82b701b60d6218ec5ab0e8109565c0825506fa0c7441e419d80820672299c6ab14a6476a25ac6ff13cd11d632d8c88877b1bfc1d788288773117422583608063165c0098127006104762cb811c874f165c1ff81c9039a04540d1438f826a1ec21bfcdb1004a1abc240853e86fb0c648f484d9203648621b3c6b50be61a943714323808a1efa141c347031109e606d82f8826b495c09a406380c61e5213bc38f0019067627d819d01660b4a133c6fb06f908fe21181aa81d703ac812823e8463246c250890a83832d7c5d584a117c506ae124885a832b21ec84c4043808621a20b5c6ad145d0046639801080ab2f244cb820915ed006602a83650d7200641d3829907360e7c0a68a5d21c62f42097c43b1aad044e3178cbc819f00c43b590ba80af011425c405580ae0ef47b9811300aa496c00c91b90756489c2cc8b0102360d9428880170a8a1ae42a7812b025e220411886d90da20a74345880309ba06ec4d18175019e05d407e8cbb0c4e3c046e0851d0a4219dc27f8de2825f1e3436886528227))) (q (q (ReplayFast.packedGroup 6 0xce62a4813500c60d9c32086fb139617cc84f85d7007e2c6c23041358df611a42d685af0671026e32b865b14cd018e2a580630a9202e2031c1352142190437d84af06d2018c7b6809a895f04d41b386fb20f21904850859109b613c410d413586ce41e432086fb0b8e04d425745c78c821bec5b1868c86cf1bec320868d06ce171c15482ab0322326a39dc0470259018e37d80628cc728a4533866314790d9e32086fb0b8e0d9a392c90b239e229a09ac587026913ce4df89ff07a227220b0c16109e51c2e29b893686d3035c8bd426f8a8e2432092c36904de0492363c1050d8d1c1e00488e88df33c24783848d1ba1157635a855c8dcb0f3c9224663a162195a311c8b3117a16fc10786230a9e231a311c20f1172159c45a85b90c4622ec2cf88c88c47225c1078623116e16e42cd83e90cc622fc32b8c571fc62312331c4e70351188e21b873b04c616e469a84fd0936166c89688ba88b7166404c845b028917d60118017050901a6907806885bf188c2fa82df13ae3f8c5bd8663110245645bf86d916ea34345bc46638bea3f8c5bd83b30c462ddc5bf86550931188e5bf866315aa188c1e88a8c8cc7335c2fa4623803228ac2fa862307660fb437783270d261afc1b88b7704b246a2311c5f505be275c32680b724fa2dea16fc2df0be9182e0f491e685bf0b7c66b8ad485bf2de42fa8fe3151a0b041f482d516f60cbc3058b7d00320ecc515871105be422412c8b7501b62dda305c32f00ce19fa2fad01916f916f675e8f250c163c6a2b4cebf0c023c7220dc9470e22255a18bc0b3062e106a25fc569097d16ae16e83030cee020a0aec019025904ce076803b02ba04ca297c17322a10eee1dd920512590eee31183ba89f335c42b344f58a8204c2279c0ed013d138e00c81308267006409944cd98f231dc37144b78c4242d207bc3ad01ed0b2e35a82ca89533f64204449982ea3c1222dc4d30395113675780b884cb0a6425885390c3a474490d425784ca095a215c425062e1d82212cddf24d233120d4c47904d206a2031cb9b04ea259470b8b8900c622042b3431d91ce23b2031c64904ea477c35a8b9b0dc6134417b82bd084a162c5c4849908b647ac93f84c105aa018c2a9842a80c7053c03383b1063a0a94031442b803209d44b2915923be10c48f585cd081602a4788844d08562ae224cc347084911be1e884cc889b2b145eb442ba112293432b44258dc6134417c44178f560e6a205c0990c9209d426c84b887eb3bdc7c6411f84120fc408f8e0e87cb1bac2de431589361312054c0a915690b16250868e851f164c121c24307dd051e388825907da1dfc19382bd238502be7a5897910b102a65fb80a90e2202bc57f83d10efe09641628327057a0b5c4f8814705e2051403e82f316ce19245ef828f21822e3a162c0af1f0e2bfa147c0af15fe0f440a385971972090e0fd874484273e1c19392071bbd078e348905c828f267c0578ca315fd046658980b8815f078c05789f10db62ad408c8147023629641ae822106e603f40e381811b3a2fba057c1e30db62ad408c8147023629641ae8221068e3c7c6778181015d078e0a3811912760f3c1d78221081e0d1c4f88119028e2ad408d8a5906ba31a45f741478152051c39a8ab483ab0eb43e5414797ee051c5e781d510662eca0eac0fd074a47ec5c787b1086207545b381e303eb01f426541e3828e03f41d291fb171e2f3c08c8597039a07ec2df41d581fa0e948fd8b8f0f6210c45388457089a2f7c3918cf317dd051e07e83a523f615045c741198032296455a835d133e0dcc5178103023104ee0ba8eca8233151c499410f9ab218ea054c01914b1029e27987e5096e34a401180172445029600c8656813f14ac8c74069907a2942032c01509c5006e032835100d20d1c00d809f014a029c05f835106821fe40d140a7877e0a942d540a5844205cc121409f854a051c19d40658a6a0efc3ba8065077e029404f85351b91027e052809e803b0fd400e409f80e20aac034801b077e0d1c1a883411dea13d404f81f70f35027e27a822108161b6436d80c30a8e07c414781c7013e043c0d4875d247902960528065077e0d041a9841724ca029c23580a9054a0aac6ec8ea71d6e04ec78240a99b9e17f46e640a786a60d041df80a524ca019423787831f66372c78182a505563ad43928ea4814b006c1df8efa80cb14dc052805d003608841df834706a205fc08c8065014e03340638e971bea027c19d84c109ea13e47498e9f082e02a43be8861095218d44218e7a8153221c74e406584420efc743814f00ca1c6c38381a507d21c2c1df8e48814b08841df814f034a073c0f881f5014a0fa4032871b0e0e084c71d83e900ca1c6c38382130e2a3fcc3728e58814b0334743401b84420efc278833b014a01740f881f708160a3c1a383512492006c29a87a280370d4c1a08e5309e20cec0f881f7068e0efc110840b0da21b5c36d888906a20a3c04f9249014a01740e3810f03aa02a42158299049e0a741df8353004a109400d84990b823aa2054c05d003202a415b40a5844213c419d81f1077e07dc205828f068e0d4492481f5014907563a09062815314bc14240a584420efc0a38663053a36dc00dc259044243d40d2814f075a0fa414c8a7f006e006c052840b0db21be42fc80a9062a3732054c14f16ae) (ReplayFast.packedGroup 6 0x63c0c388d711b606c446e88b50a9e236492682b6830f063c0d888dd0c5e061a0d8cfe3031f2e3446f407f95fa237c320807f235e234a03fcafd11be1284664877a80a32bf4028807f11be235c46785d1202e061e2a782b680ff2bf40c3890b1fc601fa0c3cafd031e061c7f188a6830f063c7f1805115fa24b42e885e5193a10c4489838f123608c40c3418f80a2367c57e892b127a17442f290170f0a156c15b40518f0609642e38afd0f2601446cf893d114a171c1ae8cfb0a8a244203fcd9f121101462e3878304b242843c98afd00a2242c483865b1f1e0f4466b88e480a3096485080511146174c35f865b1f9a324430684a31d42126c44f846b0b361aac604405184b242841ae8afd00fe014435f80a919ae15141b98ca3113501fe8508afd0c9a196c7e480a880a30964850805115fa1bbc1e8807f11d6335c054407f8dda167c2d086ef07b20f5c3f685d31f9a183481d863b093e0f0c03f8471208640f40c781ad01fe141203fc07f040e06c2028c05113261eba3c9c899119e367c46e864121423a8446c85f90b9a1afc32d8c910862234c62e879b11a11e0e2e38afd0e22237c44c8cf70ef7151446842b7856e23ea1d5c3ed0e220c9c12c91a705e509fe13f83aa8ea3167c37942b78ea2335c48080190b8e1d443bd825907661e0c34886bf11f2152c44082990a8a0adc47a897b001235bc5ac889c8f072404471878311fa194437783d111991e0e7f187508ef700642e3871111991d465c688fe8e772e6c3c9472986f61cea0f2c1e50ea10fd636783f48d5f07a44a8469b87621aba2afcb8d14c50c8e0f78c3a825700f409542c7858e26a2111c6e12345076e0839006823f096408f40f5907a01b644488fd00da220466b86d901ea301466985f90b820964388822281eb22242a280f511021b648238cd7076610c40ed91b71ad220442e081751d523b2c19184b9008a0c7c3df432391fa088c44b82c105ae3e1c566422394d241c44dc41db84b21c444248a7881eb335c44086d90766152c44488fd16622b443948b4301ea157c54e890081eb2a0c1ae904716462d248448cfb06e61c44160896f01fa09644e88bbb0bf20c8c25c406d80da2e344448a8101b625b42a0859315020d745a7836f16420dcc0ed80fd131a192411181c7139e03d45a341db86ba23f41b783730e22263412c8d6901522d0435f9129155e2b3a06dc35d0a82356a036c88911fa2e345a78a81168e1944036896d0f06221a036c88911fa2e345a38b4f15020d7459780db00da2c5480a8373165203f436781db07721ec206dc8fd168e0d745a7883510720dbc590871106e62634080810704b200d41d881490d3603dc8ac80da8d37194405481750d7e174c8448d3b1c9a1a6c11e83d90a021dea44bc9c122522732444cfe301723294444488795fa221a444cb8d169e2a044b6888799462b3a422cc2b086241d41bb483d908a2b2441e8cd7167121164228a7d16760f441f483ef15fa2bb459c855311ed211641e854b167120f657e8b3a816f0eb44fa400789b202dc0038f708f9740cc524873f99ae195c39f8a471496194445b8a41107a289c8688a1d0f9618b42a78a48907b20f439f8a471166290c4439159148218b4524862f21d520f6525873f148e195c328867b0e7e291c32888870c9622cc521832722b22114520473f8ff220f450e88870c8a1cfc444840b235e290451a854521920b7a444c5450e7e0b7c508894b110e19142a985c7112e08cc0988a3118a630b42c5852314691cfe41e8a1d144e1cfc2a282df086e148451892828e7f221c32291af11121cfc41eca4b0a9e20f245bc8b31486456444348b39166019c5248fe3148e18a487548b38bf622cc7a08a4891673f8c5238a4b142244a43194887971a29242a78657110e291c4598a41149619444d89117143922ce5c68a49116622d61d9872891672e345248887148e195c521864f0766153c0ba8a1d0c523c12444c54505bd221e5c68fe3149121863208118907b2bf4524437d86fa471a3fccb8d14911f2e8688a1d0a86431416f479b8dda166c4be86388f070eb407b907a8efb2c245eb8d83135113e627c82328c672e34553854f0c661df455380191e5628123bec019140a18cc3c182df0aa6436c46a46338efa29ec12c87cb154a1e6c3198629154e2a844cd8d688f9709643be90a115423f8c7e98aa68f370964552879b15421df45c68d6913362a9a3cdcaa30c9e19e23c8c595193d1e0e2a28b8d154d1df654f877d154e3d9453d46098c122eec21880fd18351df653d8a9f1fc62a943178545197a0b7a3b0cbbf05ed1d5e03380690ea61d5c0544759916226d408389da8eaf041c1dd475380ce48023a8c1b90f21188e44d89448be7040c4c845c7918e15142e345f18d56057a2e3c8c719ae152c31143678ca2195a19cc6350cad04d64da89db13e630aa053c5f90be2175c13440638c82018c35a826680c7152c19c854900c6190437d8b8d014e293c09a8d4d0be21e8c2eb8ba6826b018c5c686fb06ce04d467880a7095e153400c85cb0b1e041421885f30b8e28a462e8b508be7195c62e8b948b8f12842908b72814f018c00c86fb0c821a0c34680a70a9a0d9c09a8cf1171a172c2c78105026238ba053c64122de419c05344af934a26242508972846308c449c44618032288a1b4d1790be5)) (q (ReplayFast.packedGroup 6 0x2cc05880b5123e416a045c04906d60db402580250a8e111c03e843106ca0d6c0458545171a132c3cd897281171504024836b06da009420e85470a0e165c04587631f16493c29591308117012c046859700920dac1b680250d5215042a384430d6e022c0d18545070a1c0414b82ef0dc5025e57b8bc9153a40ba045c59700920dac1b680250886151c35483b900620d944d381c680970124295804b0a161eaa03fc34b05ca0bd2025c36b06da01243fa86ad006214ac29381cd01f21514283819b00fe09642188365171a069c025841a80ff10c425c864b171a01fa024c43100620db41b586ad0a0e35ac023804908a6011402b86e10a8a07343a18b8d01f2066c03fc1a712e6012e25784c4806300c41b5807f008e15142a385430a82191402b8f190082022c04984f9178a37bc2ce403186d601fc0238031008a03a2018c36b00fe011c2a185470a82141c04b86d90dc240ac0e0803f009600c43b18785033e32aa0e0c36b00fe011c074409786d601fc023805701d1011e283864b012e050402384b8833f005c1b680b7068e0c6c559413997a62f645eb8b2f13b22f22025c36b00fe03a402b86d9008a012c29585410a8a1ab46b5854703f60db435485070d6e1c141198bc5171a067c301827d03820c9c1ff92530b7e357c33f892081d315042a283650a8e07ec1ad850701d214b407e85bf06e61fe2074c6e10db6165c1198bc51bde299405b407f8a820dac074807f0a8e150c3249197027215141c48645226a0db401291b50cda1c8c0fecf2503972e3478841398a8a03a403f86450a8e150c89a86490cde05cc1b5836d2216009203fc0e90d5201fc40d8c8081d31aa403f8935075a03a440d8547178a37bc53289f481d30eb41b5836d004a01fc1b286a90a0e1b842a381390f42066c0968f51033e109c35780e91a6104e61a3836b0dc2151c11285430d5201fc10c83ad06da009435685070d6e10243c5839307c60e14061919508fe144429582ef039501fe2a087ab0db61b641b286a90d6e151c03f879f027209bc5e28def136504e635486db0db21adc03f83fd0f3e1bf42a283e90a8e07f40d28543044a089c2859183046a0e8418c82f50272448c3918306846b0e5c890422783fa1adc36d86d90d5201fc3cf836b07fa0db43568507037e06dc17a81df063203041d0898f0a7214dc11384bb0a1901fe2a381fd0db208cc03f831f037e08d405e814d03d237bc2da83a0863f1b6c2a3823303fa1b64283850b084e0c7c3578139046b08d465580b308a901fe36d836b0a8e08cc36c86a90a0e1adc03f41fd8db61b641b6836b0d52141c35b8403004a151c1db823300ff12e465881fd00fe109c18f43b788060e2c36d86d90d52141c35b854704660edc28584270a7e0c7c15481eb02720bd459f8234876f100c2a38233037e1b642a282a905ea0b9438043a584b21e8c5c6839586e2288a1bcc16f107a1fbc47e431fa2623e2c84242c786da493c7c581a284f3002413c807283f31c4c33c82c6833f05341ca838b095505ce3918f0082df2ca415b8a2315022cbc5e1896c82bf220c40440bb86961c02048c019012215242a185510466052c24b816f005a10c40af80670e56171c72780bb0f5105be016855100322e34228809102bf15242a7823301c2041470e40918a26052c2488543092e0244016886903e2057c2d883ad06760aea0afc51302961244016904910d1024601683a510d207c40b7819f03e20db42d885790122057c061416f805a0084009801f0d6a05ba048c01f03f246f432580911b2d05be2f78b0082bf0a5c3cb413d8e22171a088c8a915fa038625683b6805b00b429584e281930eb4481405f86f20ada016c01f004204442a88f6108ca017c01683b11d49017e1b68013003e057c1d890a505420642016c3b106da052c1ce8259003e0084088814f01de03842a88ce902de05cc7b086b5032213043238321005a368c6d78dab027a1cf439080c9063e3662016c4c101de052c070802d09a2374c02f87150e2e3fcc390813d1c6e38cc0648de689a309640c886b506da052c1ce801f0642191c18fc4d120a6220c18f415f8d6a11242f7815e88ab37bc17a44458e222a3a14ac455088a1eac35a847d0baa0a546d8481198c2318c37147bf857a26723d7c5c70e6a01421abc0b3016a0d5c82d479b92161ffc51447938c42189447e478585e20c6415a478385521a1a3bdc0190abd1d4e39a86328df314243d884cf0b0518b63128b970df114164e7862513d1128e1dd801900d2041c3a985430e450eee1dd8931124e11ee31680a888e31c44319422f875e11ea103c019141507965af8bab17c642c45f541b18e46061e2e081751e49049617e823d189101fe0f281b9045d014602888d7031e01fc7f188dc80ff063c2a78545056e044c46840518362061c0c785d500a2237466b91eb11963ca44554051824a233c238863311c2061c46d807f00320142092c1b10baa063c0c388930c8e418c4688d6908620964092820711ba1bd47b982ad061e146c6b18699093f0dc42e34207824a102c10388aa824b06c40c7889311a211c431981870d6622640928ca71b06232a092c6471ad21754831843108f20ab462e830f0b8e2bac0928ddc8363236424f81b111b9127e470818f0a9e285415b44718a96063a103c187031e3ca466b88ca830f) (q (ReplayFast.packedGroup 6 0x1adc54b8b3280971ec45c68b47149e2ed47d84049800602742a28723008e01040c340478a0e1b4c36a830f0a5a00fc13c40418006027401885070d6e2ccc54b91db0a5a01043708803009101060188b330006027428386b723b614b43d186e104f2005c0244003813a151401885070d6e011c36986451666000c020824f00961c8c2ef842303623c0415387a280970a64020c0470c96191404e850700621b4c35b8041111a150482880030c3a258c8a887a316661f942a286e100320ad419e866f131622141bc4041813a011c2a286450e4605d40fe400380321adc2838031013a011c3698b3300820bbc00140419006093c30985de8007141c0188545013a011c369864b0c8a2ccc2a086b7100614e46f6804109de0b5484683a3009617745df8065090a000c39182f11bf602fc27082af074e32ac075815d1cad012e0588025022a022a020c6b71006005409380410bbe2e343098139211a0e8c02580b1a0360fca023c047002a010425c4047813a00c428386b701be2ccc0588047049e1c62023c0b10062037c5998047013a42341d180f90bbe20fc2a085450d6e14a437183f70e0103e607c804700620e8c06f8b330162141c35b85dd177e121417980c1017e14a40af83e681d7370c6dd8d6501d505767588e9d1d7a0c3479240f9808e00c41d180df166642340588541013a151428386b7125e14a40fb86e307ee1c040ae8bbf01f1057641f85de816300c406f8b33008e1adc0118429125e14a437180b1211a0e8c1fb81f7203603e683791c681631adc06f8031008e14a459985410a8a1b8c18c80b1238d037e02382790a56150425285a707be00dc02780df0046104425c906101560d3c39780e70e7a1ba411d823d0a7a0c642d140df83221b3c28380df01f23d1400681f70d9903e60c886cf0a0e14fc8fc8f5b001a408c1c685c30b49037e1ef81910d9e17ec06f853f1eb600341c68fe10a7a170c1a7823b0b4a0bfc10540df8d9e1a9429a8f45001a0e343dd861e817b141c35b8b3310a222140164047813a151406f80470daa14e405e801510ce067205ec6a504f2064418783910c3605ba023c0df0296141c35b8047017a0572023c0470339037e2a0814b013a151401885070d6e049c29b827901be03e40b488511036066c0b78f008337067c1d6870082df067c391416984ee064207cc2790a8200c435b80f901320a4425e40f98b2e053428386b705ee0be418881ed03be07240c883ff1955037e0938597029a052c04e80310a0e1adc367856d17d215f43348faf145a1d8205ec59510cd02763248b9b04ea02740a583b90bf10276324803117362ccc5c2854704ea02742ec85450a8202f46098c0f171a301422e83b904f221a40c083ad01be0f3c80d81ef064213ec6558199212203e45b085c70fd6014207cce1d1c7636cc74b81530461037e018864917362ccc5c2854704ea301422e827910122e0205ecb850a82192413a809d0a8a34e42fc409d970a192482c864904ea00c45cd8b330bae17641b0814b073a02742ca8597203613ea04ec03117362ccc2eb864904ea0d842a0814b0a8e09e42a286b71a4e0274058c15f0175027613a82ba811b1d4c3e540498bbe06ac023c01511e500c6356804912d215142a1854701f203f4024803106da0dac1b2835b008e165c093802502de066c04680b3017a0a5c03982b9236a0e2c04e8ceb0a6a0e9204ec1a31a3202c4033809c811b00c4023859701f2049c1b5836d004a05bc0cd8def02d2023417a864501be0ab4414817282d300c4023859701f2049c1b5836d004a05bc0cd804901fa150435686a90a0e1adc039838502d21ddc0e0923505720e4c1cb8407034d0706023859702de1adc3548507006201242a080f901fa049c1b581690eee0db4012838503361ab41c58389075a46d40d3c70120b602fc23f851082d30dac1b68365004a0e140cd8def198a0d6c0e482f5058e19140b4419b85520a74175833d069207241c2832303da0e820b7c0f9008e049c1b5836d004a141c35b819f03360d1c19e8349070a05ba0cdc6a90336002413880728337066c15a419f8c8a0d2c13c8b8082df011c35b86a90a0e15042cb80f9024e0dac1b68031004a03f40b780090e02206c17682ef03370e2415d416f8d5232c41b2835b03920b1c0b4c4810e4602c2023c0f906ca01242a0836d06d604b43538047008200ec5c6838f067e1e140b78327068e1df4612809681f301242a0803106d60d941ad850723b61ec42a3852d0dc21b6c0ea80e904b205a45c680f901c20ab47434169907a25541ca40f986ca0dac01880490a82141c8ed87b10a8e14b437086db03aa03a4139836d0d5a1aa435b8cd50f460e2c15485350d1a05a41bf8b8d1e7607e2074cb8d097205bc0708009171502c6364809d81520dcc331408b971a04e4025c0e10b7d0126018836d06d6012402580250886151c004808b068e0eb420383930571022e024836b06da009422185470d520ee41b289a706ca0db4354804b0772022c1a5804906d60094221841d0a8e00243fa80310d5a0d6c28386b7013a162407c87631316023438580c3123e0a5c0588387056a3f8c12c849f0e56019c1ca862d015102c625382b10b8e481c028409d80920dac1b68025083a00c428382c70a2a022c1a5804906d60db40258025088e1ab428386b7013a) (ReplayFast.packedGroup 6 0x3603d807500f21b3c055800d186e021c621400d81563efc36780990116406c169800d018212ea045c0ab1f5601ec03c8c851a3604dc5798d1e810f3d541fa407f83b202aa037c3ad0f6d01ae66b804280cb1f64610404b938e1f9a024c0190fb1010e00c87f70fda204a00fc14f00860124652845906a646b401e804b0cca199c01e82990bea0a143d5801f0bba268c20b839f1706030c7ca831324264a94358404ba0fa0a6c142404980860d4c91a404386a61a1c021814f03220d4c11182b906863ffc1c9839900920a4c15d84591ee61bf48aa8a130ce62da44c584f70d42375449787750d1a329441d85670c8621d42618a01161e25ac2918b10809306447ff8afb0dfa0d5c22c83530d1a0ae41c9829306860aec36e86410bea46f40d5818b09261a1a021c3530dfa010c035804905661254346868724221b4c92a8b6907320a4c1c985f10a7d0126021814f00d611641a986fd15f61a34652868724221b4c92a85f5050a1e9c5b4801f049601bc0358feb08b20d4c111883709ee1f0c2a487b50346182c492819480873dcc0a780470086484c57d4043829e002422c80431ee60d4c37e83e908d201240338505195a21bc3128a8105822d1a024c14f1db2380c7648cb3066a1db43908ea7171a27a40438245136a273c26081a5020610e47148de11de1011e5c680a8808709345a6404181ea288a018cf4f00e6034c0e4402f8c0e01cc06981cc80432d845ae4005a1020be2001c5430a8e000c04e8545000a00840178031075a05cc37e8a0680631b441d681d524260642017c021000a000c04e85450062141c35b804300920aa4017823f0da61b440208c0d0e46133c8a5402f8086000c2a2809d000a008415480470da61b44367804100ce1c8c0548685084a00ba023c0210b2e00c42a2809d0006010c00c81c5055a096428386b71666200c2e687a3107a011c86a8a228093010c0028003013a151401885070d6e012411f86d30da20104154868d0e45012602180210b2e00142a38003013a151401885070d6e15048ed9197226a06fc0e282a9009635f4401804880971a2c21681650c61012615687a30ce61e0c0d8404780ce179a021c0210006027428385970d6e00c42a380430492001411f8b331f5e345c8ed85451e02019c39180a90c8a00bc3b191b1145a01fa017c1e50c4a2c545a78b2921622d1a010c0050a8e000c04e85450062141c35b8021008e2ccc11f802f00322a242968f010e460d2c024402f8042151c35b85070062027400180050a8a011c11f8541166606ac21482491f5e17344f087290a5a0ab411982590552012457a8e991b6a3a4474a802f1cfd01263708db90e45011e2a0823300860ab41f0804100ce0382021c12b03210086002854700c2150401086d1075a075405b860b032100862a38003013a00c428386b7166608fc544802080833524156830e8043000c283852d1aea1b8436d8020800b000c139829900621adc00285450082165432589350086052c4ae83a307ee011c05e8541009218ac38040498d6e00c40a583a30c9616544ae83f70a0e192c02491dd024247ca024ce3109a9011e018800516661adc020893500860a640a583a30c9616544ae83f70a8a15040b581ef08261c02021c005006221da020c50700621adc002888d0006027423180410a5a26ac01885410532151c2a281150192052c1d183cf171a0122020c5290a0e00c435b8005111a02742318589097a165c36d86e10a820a6400182490a8e151416a802104660104004804305d23f0c01280b3016a052c1d183cf0d1a19bc02380670091011e39580eb056e341c72b8ebd08323b7a020c0030a0e00c435b8005111a0a6412480410552325c0238024808300c4002829912ba21da010c1d5075a0d1c06a84a8800b000c2a385070daa40ac00280410042012c0c8829f0006151c00291b50081012e150882e8083141c02580650a820102032c6cf0d4a02d462d81910c360e341c881a080971b5435285070a8214b402080b522a242dc0c840418d9e1a941ed87ad027e24ba002c0050daa1b3c00180310a0e11ac24084831eb60f6c02085410a5a1eb47f085390156184480083df0c6e0644302834f071a139407380fb0a7a170c174816d1aa60cc42d240418032000c04e83db0d9e3d6c23580050a8e00c42a087ad134e14e430883df0c6e0f740c8860501c601ec1c681e109ca03ec29e85c305d2354c2d28ff90659000e2a385430a0e000c020804b00ca14b43708299075a2d12032c04b00820a641d68b648097010404e85450062000c2a085070d6e019436986e10c961914599888d0a5a17342318431008a0a641ba8ab7171a012c07085bf1abe025a032c0410d6e141c00180650a5a1b54756854523b600c41c185410f6213e407440658a4e019417c80091701019604e86b700ca0024267808b0dc606442e1838d0019022e2a08545017501962838041013a1adc17b8ca905ee0c44367887910b61dbc7ad84da80972e342f28096809303841f785bf15dd011e0a5901b074501060018541013a151401885070d6e01042ca864b0a16011c59989350bbe2efc12882f30176363c1fd9218808f000c2838041028202742a2816f008d0106001809d0a8a141c024852d0daa0104025883c809301243228003013a1514018876f00ca011c02b816e80cb))))) (q (q (q (ReplayFast.packedGroup 6 0x1c94458890b114e00642e38a770366244c07e85092082491a05dc0ab00ea23bc37f8229017602f426f87c5028600642e388b1127201d4477805106ba31a41e78788817b246c2a08913015601d4477890b12723c5c2cd8c408177150405d80fd125a02ac4858913087a02f4657891a817724e403a88ef0452164c055890b038e060405d8003122602f484b891a817b01d447785a91e2d02ee03a88ef0b2608a40e38181127200642e388b11b3a063a055c07700ea23bc00c85c701920f0445880ab016224b2055c07511de01dc06486ff0d6a0b2c32386bd0d4a246c36585f7214e244a03cc49b0862056a03bc259012d01d600c85c707d202ec05e807700f2034c03a4079817601dc055893d0032171c37d80791216034e49f821300a101e649c80bd125a02ac49e80bb0c8a01e448d84a11f9501de03b80c980321ebc00c8541020901de05d800307d200642e380bd114e01dc07083f1060201d426089230156244c0828cf72012383a05ec0bb015624f403180bd121629bc70b8566817b01e448d80ab127a018c49180bb0c8a24e425080bd0232244c510879c817b02ec055893d0982135a05dc939116200642e3805106ba31a41e8893e81634a5402840ab9272006405580bb016222c459b832f22ee063a05dc0ab125a19d449c8079046227ac7d840b18032171c05880fd00a21c4412c8bbb00060412058c0190f5d02ae00c80ab01621ebc20580fd0f220412058c0ab127201e41188cc700f502ae49c807911620cbc02886bb22ee02ac11890890c7a291405440ab8c8e24e412c8d6913ca02a415b864f0c5242d204bc051003204f2045c0fd08b501e603c893e810f3ec44d086ec80ff24a47d8407ba2b202a203cc18f0032171c03c8ca3114d01e61e880790b12006412185c680f300642e380790b1a090a03cc9130032171c1ae8cfb114d01de47780e107dd01d6485892d12720dbc03a89131f4e10f43c388a71856096459b80fd098a4304118807d0b1a1d8c55b81cd11e21e1203ac92d1272242c1b785d100062cdc2f484390a8623fa035c40303e5012e5148953010226d2024c0ef013d010e006851b0a0614047e8400d971a0064006804b0a8a010a006c0750092003403589ef0fad01d603a807905c2010c03580c913de0032035c54b008501967f2883c801b003403587c100921ee40218fe3182a1f32025c00d00d601dc03a87c10fc629dc40c4049809201dc03d804b00ca012403f80971616215203fc043009201dc03d8079010e300403f806310be155c4db884e810f01dc03d885d136e000c426407f80ee01ec4fc8857136e155c42340658092003403b807b01561f3c2b987c68093012404580b10092010c035882b00ca1bdc4f7887080cb0124035882b01620dbc03b807f10e208240328f8510a501fe1b78043001a01fc3ec80868163003402487ce811700643fd40878b0e3cfa024c06b00ee01e4024880b182e208a024c049010e010c03580b1011602ec4f790bd0fc502ee03b80790176305c40f88270fc502ee3f088270c6502c603d80790fda02c44f68806816301243f6880d00d61ff4043806313de18ca024c049010e02ae4f7806b008601dc03d80790ffa208c4f689c7104209fc3f1404980f601e46008048810f0034035807700f21ef460b87c08093010c2a5886a801b010c035854b0019008e08382de801b0ecc006802300ee01ec03a8dff1cd206ec1848086801b008c00683b300ee01ec03a80791bfe39a47618f531dca0f44024400d8046003403d807500f218cc05583cf01620ecc6ff8ec303720934742839b07d6094c8418ed4816301dc03d83b31cd102ae03b807b00f202c47308e6f1cd22b040f483b50156396a058c07b00f202c47a983b31d8502c603d80751c0e3b940dc83b51d1a02ae10780508047003400c808700461f4c3f687d0810f1ff43f687e2804702f4055800d010e0934011818d00ee3f8c058880d065e0fb484e83cf0f4a0ed48958e6504a6420a055c00d10561f7c03a80791fc60b8444a4087804606340554023804601e41d98ec4809306ec40a83090091008e011800d0d660afc043857b1985008e00680bb059e0b44060802318c903267f1886c817701dc03c8e62815701e403b83b31cbd012e00180aa801b00342a28019009501263f687fa801b0064024840b01920124006864b0d9e163490a840b01a6065c58b807b00ea10ac06f80d51c0e02ec70440d58d9e163490a804908160034069857b0966035206fc07700f2202c4e3865681ab1b3c2c692150816034c0cc86b312fe32c2069c58d00ee01d403c8c0b1bd230448cd8df11bd6032437586e701a602ee32880bb1049034e40591471045032603d807910fa27b444840bb81922252024c6cf0b1a4854024404b80ee01e40258b0b100a271c3f4404b80ee01e402588008157218c4db8852801b003432291af017602ac43840bb801a19148d780ab017503261e8880c801b003406488950117209403b80790115032603b807b00f239c473182e71822399c73a86771ce502f643880bb903e01dc03c8c170c65003600686f501320122058c07700f2305a055c07700f202ac40e8863182e2012055c07700f601e42b98575160e205204bc00305bd01264fe80488117305c406404980f601e43f8400d837a1acc00680490dc5021e77b8f550345) (ReplayFast.packedGroup 6 0x1b0c47e406da1c2035a029c01100da3f8c029812b0bf605d42e080111fc623f42f083e900320ecc07a8a2521be00641408eea825701b42f0801901ea26ba036c83d002201b4095818b13a104ae41e818f0faa014c0088fe311fa1e4c0c386550cf634ec195833302b60f547d9812a831f20f4036818b002101b60298019144a26bc0c288fd0f262bc2029c05300222704036883d0032282c0c5c84b1fc61e4a036c06d040d061e2e786550d7e18342748d20830b3f8c00840db93360042032c54b0021014e66b801080830f443a24011971a118402988fd008200440c38b4f107a2d1c5278cca802301944b6858d00ca25b40088acf15021d1c121404195022d3c032896d06de004456783d1015e273c388825f00810196540835d00222b3c02988fd19f62c840328b2f1ffa000c4e7406581b62a02008c0611446063c4b68185139e004459080650bc20642008c185139e01845118a81031601845118a81030a273c0c7896d00222c540408197149e131a0cbcb4700c2288c540835d030a273c2c4850906e6367407e928480233d2c008419180c201020c2c0611446063c4b68a811e1a06120c7ca8100a623f40308a23031e273c0c88b47032b0d741b98d9d0e2203f40c082590f0202a46b4906d0dc2191c85d41918316273a0c7cb4700c2288c1ae805311fa0dcc38880fd04b2116c0c683ad000603e20c6d1591f322ac4054415d86ba1b94634405380a6273c00c815d1445014e00c8a231502014c0c5d2951079014e00c8052830f17841b7804082bb2d1c54086450e2209641a5921705e602a45da815c830b000c590411983c204620bfca4d06e505ce3e5877f0c6505be3888aba82db17cc3e5416b955a097c504407b995a01ec6fb8dfc82cb05942de41698b1a464a02bc5d709b21924136802500ae17e20b2c5690bfe17f475d415f87ca19e20a1d02102ca057c56c814315b645641d98ad70a9e2b1c3178f0082cb270c0b28ad70032283412f871114d50596810815f116a2b620afc14315b6057c32a8ade82bf3eec56e81430bf62b6c1d984990c5243620aec2bd221d056e35f86550c42173c2f58bad0c1d050e56f8fe3203905062c88b9b0ab904fe14a8cd2827b052c0c2413b84b200642228a3280a71784020400d801a014a09cc00d0dd104de006870c825700344de400f801a003a090c00d0e050466006832c822f00347d040fb801a3e8a07cc45f00b23bba075cb6b13a60b0454340e9894e05fc02f40e184421c9a06fc9c52186277206bc553056d03560018a8a81a7000c5b940c98dc20eaa05ec54316e502ee67d8b72815702ac5c680ba815702ac48e8cd70a962ba454e8ba48177154c5e040ab971a2f0204bc09705b60b74687409799b20b6466e407b995a258416d8ea280f3243c1bd876480ef2e3402f40759352269432889ac80bf01d449e805f121624e449f89eb0cfa01dc24d84c5098e30047d8863908620b6449685cd12d222c203bc07f124601dc03c8305150901e603f892300ea24f402f890b1272246c80a893e80eb017c485807f124624e403c892d0ba224fc03a891b0462288431f8f350d2215cc82e83c3031d01d603c892d00ee01d447780190b8e162428485c921fe22c203cc07710c2000c45388b100be242c49c80790ba602a48208d4c80f3017c49c864100ea23bc37e8077184208c452d863880bf01dc49c807511de24fc02f86fd00f224b47f880a90ba6196c39d86bb0c7501e600c85c700ee01d4477805f00a20d7432186fd0b2a24e42e880791e72415c81888b104b20d346ef4079927200642e3807700ea23bc02f805106ba229c61488b10e2217241a6825912361efc143405f80ee165449c80190b8e27ac03d892d00be403c6798fb100f222c202fc07b00be01da03dc9eb127a01dc49c807511de115c03d840b0a661b2c35d836311260eb409d407b927201dc00c85c7002203f42a182b706ee493412c921d0151017e2a1805e80ef006405e807b12721aec02880190b8e01dc24d8913138e060404b859918f6246c2b580ab03f6498a055c0190b8e01fc49c807b00a21aec49189c700ee126c0c080970b3231ec48d856b0b75025e00c85c7127201ec02886bb138e060403b849b245608c203dc07511de01dc03d840b046216347cc82bd015501ee03d8077093630ca03dc07b127a24b416a807500ee244c49c80190b8e242c118843d0b1a025c055c18f00ee126c00c8b910b8d025e2e881a50c6a014416185e909960984396867c80f724b403a88ef069a01dc24d89131272079c48585990132377c925897080ef01dc03d893d00ea1164477407b812e0af403b893913da422403d892c812f01d447780771226025c12c80ab125a0d1c14382f1121601f486040ab80ea23bc7cc8076812f01dc04b80751f3223ba04bc07511de01dc49683471272244c00c85c70f0e242c1bb8cc5020901de49c86bb127200644898077012e2cdc31f86950ba602a4789906c80ff006403b80ab017601fc11880c911621c942a08105026229cc36380b3016a028c06b84bb002a389471082cd05ae388a064c0030176006405ec1050b8e1cd40c7407f803201fc49e8063017a219459b40bd80fe24f4031892d003202ec055890b12721e1c08b891280ff24fc2c386cf127201d447786ff0ca202f4693807f125902f639880bb0156)) (q (ReplayFast.packedGroup 6 0x2a640148ae5130e082465c80aa80cf019c0148069012f2e345734069805200640338a6d12be283c1ae8cfb0a8a050a033c0ab00ce00644a48a0319c601e2033c079012e02ec4c489590156019c4bb90e100d1019e1e8800300ce250205dcafd0155025e04b80ab041202ec65c8ffd153626ec7cf80d481773ff41048cb913762a4c1f8832704ea0ecc1be8880812f082404b80ab19720fbc05d80110ab6159454590e100a102ee317815e812f08240558cb9171a2a6a03cc09700f2245204bc0190f96260c081808c80f3154c5c68ba280d3154c44f40678052312c4af402999ae2e34014405d9fc62a62014c029003228f44c48a9b06ba000c05d402980522ef454d805d194a2eaa032c0ab08ea2ee202ec9df007f006494a8a3c8053277c33a8019147a00a45d58bb901ee02a43c08a9a8053097c00ec7111535005610685be801b005403286d70dba1a14006801d00520174156803e80bb00540148495201a059c36f86b50dae1acc35b86dd1a8e128c0998810807f00a424a8497090e005402e803f1b21017600a8029092a40340b386b50d661adc251813318e100fe0148d731ace33b415381231a11007600680150d6a1acc29c900d00d1003600e803f0a92007400a900d0052019436e86d70d0a00fc0338497001a07ec6c286b30052017435a8078801b121c00a900d00ca1b7436b86851b0a025c0068d60812f00546c4400d805201940068d25054e0ab409c400d8d661ad41dd83030cee33340688097191e17f400681ff1799025e18180d103a600346b6403f802a403404b401d8a6a007400a869f007e3e4400a809780ca1b5c36e86890d6a1acc034c7231b0900fe01484951ad9007623586a0802b005401480650dae1b74346801d0d6a1acc6a0817d0d3e125c24a8bc7030500766c28d41007e00a400a849500d21ae435b813102661a84060801c80d300a46a082a7002a2e3436f869f0dae1acc36e84cd092a125c5e380dd015100fe0be8028802b35041d8801500222e346a0802900ca1b7c35a86d70d661adc36e86b9055a002438382f9020a01a43638c5518be0b7415380d7099a03cc69f4015971a350401480650d661adc36e86b901b205dc1568f4f00e6002400a803f05f2035c3ac8f69012d035e36e806505f21b7c35a86d70d66133462a8c5f18ce37942f182dd13d103060148607005205dc0fd805d00ca1ad434f86d70d661b7424a868d178e01e62518159077500766a080290d46007410b406980521adc35c81710261019e038802880b32e3402c402980520194908402982560ec4060801100ce00a435a869f0d66361465b84a2805300a40958c1d0182004435a86b70d72035c6668c711b0a3d0c0988c4700f203b43b58c9508ce055406d402982563074060806900ce1adc35c8d0301ea31c40988029034a06fc673828b188903d607a86b50d66060e2518d8481eb019c06080f5002100a6032920b0d6a1adc35c813100f206940df82d500523112026cb8d161100a60148c3f009904ae03280670571030660e812b1ac203046c2412b890e04ac6b6848d1b0904ae35a86b700ce01941ba875c81af019c095406980ca34ca033c29900ca1ad435986b91a663614034806701ae061c0c1825f17ce0cbc1d68af68307019460e920b05321ad43598d850e46121c06b8187115e1c743b9829f1a661adc36e86b9031e0be419083b10eae35546388183026206fc666418f8d6a1acc033928a81af035c03282ba81af0a6414f8d470d66019c06b418799ce0a7c6a0415b8c4211ea04bc065012e30e461782d71869053630b8b94827301946958d2d19ba048c67a412b80ca0ad207ac69f196d0376635860118b1036e35a86b308fa0eea060c48f183902fe5618abf0ca22aea032c0c1029a02fc03286df0d461b5c35986b7053247fc85283a30f3207dc2e585668183019434f80db01820c5a06dc0650d3e036c06e82990186120c30d40db80ca1a8c35986b7053247fc85285670dbe1b5c2e5806505321a7c34e40d782ea3c446a54065971a019406b86b302ea3c446c840d78d661ad403287230aa23e9435c86b50d6601a42518c3c80db154402f40659b0a019468186b3171a02a4300806d0a7235b2036c6b3171a02a42ff860100ca0d5435183a300da35dc3bc86a080db1b5c36e86830dae1b7427b821a80cb0a8c6a040538b1a192c04c84b308821372008c06500a6151400840538032004403680db107a035c07a882d0e7e2c9416f805300220ecc14c8eb5048234d4555828d087e10d408081390eb503d600c80f5144a04ac59140f580da00440ad8b190b3e335c07a814282b704ac03680191436056c0c3418b87a2167c2b7905d0ea21a4c19c83c6830f00640088cd71415056e2cf80f5a17e03d415b40d78022056c06b418587a20eaa0adc053168601b45938b2d0022307c1078cd71595036e00c805301b6287c58e812b81ea438415b40f58aa6004206dc8b5002101b600883b30022335c00880db00a603d40368b1c81eb00447f1888105321b6c28787c9130a099429b8539225a40b430d40db8022006451287cb19ae0064505801105020fbc10780d680a7014c07a80db0d7e17ec00884591832170477640f58256061447e80db01ea1e4c88f412b8bf606142e0801901b61afc14086ee81b7006451280f51692014c06d80111fc6) (ReplayFast.packedGroup 6 0x1614003409786960d1203dc57d000d017621b8010807f00fc369834705e60c6480f40558daa1b4c25c8fbf039100fe368829105560a84156840f081249b41418239106d006e00d803f00aa038201fc997027200fc5c3810902b100fe2a0801b9792015457b8beb007e006c95185b8807f04e401f807b00bd00fe556813906ba00fc5f592a30b722f2201fc03f132e151c02e405582722ab41f48beb0192025c02a8cb8812f032455683e917d605dc04b40c987d22e5c556828f17d6328c4cb407b932e040c0ac405d99f62e1a01fc58d00362bdc00c8a51155a2e5c121401d87a2090a00dc0190d9e1634074801d007e006c5f5403f8c861bf4064401b807e03a44378be300ba0ebc1108aad14a20d744f48be70ca231a41e7840700360d044218ec71d96394c57c401d807e2f2400e8aac807f01ec00c803e80f71634367809901ba192c08d8061023a014c03d8401000a07ca08dc11b0442216407e815e80f72ab436780dd0806101466282bd00f6060408e89c714a10476030805304d501ee36780dd080a331415e80990c9600146ef858d17d601ec5f3887b14c2160c24d8c0117c500fe5288b5f0236143c55682210b1a0d1c1df8407215a0f3c3f5803f030201f42bb85828237017c5288003170e041c0ac407b8dfa055202ecaad00be2f240b3850913d216343678a5106ba00742a18a9117c631a41e783ad0962017407a807b0ec60cea03dc07b080e3fd467f86f881d30fa4070caf70b8a2bdc00c89e914a22f8c0ae8aac812f2bdc4f48d7f07da006452880399d821c4200ecb5f17d600e449681670252141c2a191db02e2007201cc9e9023629441ae871100722bdc5cb809707d900e608d8a5107621cd407e822101c200e40a480e881c3088408e80e101f201c40744177955a05f45e483e9030607ec107892d0236294439a83ab02ee03f4859418399722ab20bec3e9172d05de57b8a510302415455641718a1216e42cd8a850936131421891db025303f4094873514a1059e5c3801921c229420afca5102b31cd455641558c8a04aa09cc01914a104ce5c68b98819f192c2c880ce81171c4439a8259011500562dc86790cfe13b41818014801b0034133412b801a1af2091c00d1bb903d60068cc281e700347fd40df801a20c206ec00d1e6d036e00683fc81af00348a040d5801a301a069c00d1b1d033e0068cf88193003437140c1801a1ac205eca6706ba2b0a05dc65714a245b44f640b1957e18cc53a90d7137d02be2c5800681573e1c04bc2d722710176006902b0bb500562dc85bf002a075c07d40299a5e004200ecda708be472c29580ce800f007466b80970022001c00e83b31ee62b940148ae30c523c02014c007003a00a445a8ae08053001c00e80291fc62b92014c097002218bc00e83b31e01001e00e8fe3003201740148007146e28ec00e83b3116a28e40ba864f1e0a025c033407f889611743d5405d800e0292014c019005100fe0e4918505e900a6003801d01563f8c51d8367000e00747f18a3b012e4344008400780ba001c014801d007e279c12f87110a8a2a2a033c629002100a601f806700fe00a40018007015e0b7c0838d2306ee178c21e82590c122d4a057ca9d007d01fe03383e900fd00fe01f88ad0162001a028c3d1028d00fe055803f03f632e4028403f805200fc02840418db61c1a01fc3d101920102003c01d0a9602bc01f801d1fc6001c54e8918800f00745d089dd000e2e7a057c03f015e02ec04b8011015619d400e9159076605d47808f030c5219445d740bb87d2017403fc0df0b7e277202ec553003900fe01f805d00fe02be00e8553003a151448b90e116e101fe03f8011012f153c00e407f865e02ac00e807f0c520fb41e888b5152901fe19780ab05aa00741f483b31db222d41ac8f050ca20b2202ec03f175202ac00e88b51762017423a8bb680cf152c00e403f9fc600765c6803f175601fc12c8067003a2ef4322834b05e60af4343864d219e2ee200ec01d0156367c5dc401d80fe007401f8bab003228f4008825900ce178c0ad869b00be348c069401d812e00fc5d58bbd0c5e00745aa843919e62ee204bc01d16aa00fc5d5843904b2019c322834b03ea0be203fcbb9007e2eac033801d16aa1e1c0694067803228f400e8b55007e2eac4ef825f06e21a5c2f48439087a02f4008406584be309a01fcbb9007e09d43248065177a3dc41a5825480cb00fc8ac80a9153606345739129015500fe0148019147a277c54d803f177a06545dc403f8c82277c0148a9b007e02a42ea8d4d2142091c05c8bb90582113c2d1813e807f277c0328a9a803b00a4055801d177a2a6c01f8bab081611345dc89df08ea02a201fc00d003a2ef432180290b32019c37e86e3007e277c04c834d1fb602da033ca9b01562b9c1e88029007e277c0578066807f00fc54d401d805200745d5840b0c8e2ee44ef8a9b012e01fc6b440978f0202a203fc259012d0076055801d13be01fc54d401d803228f401480bb028a096400e40bb81560af48698bb8812f00643888a3c80ff34445dc4067803228f2014c0290a9a019a03cc12f002100a60148b8d00ce152c03f406988760042014c0ab15fa01a4055802915ce26241018cb9153501a62a5806780d23f8c03340698052025c5c68a9b003228fc5c68989194602aa033c07900ce))) (q (q (ReplayFast.packedGroup 6 0x462043ccd7031901167f1813a806700cc2d5401f8032007a01fc5e10c4d00962a88076801b00942af819f007e1914002809b008e0114003800d025200942af8459007e197c32e8a1907a20b540e287cb19720fb41088201022d011609480250abe116450c83d1008a1f2c0f1818a808b00fc32680250abe1914001819d09fe011406a80f300be14ec0d840458d4a442c30c90691fde0f6a01fc0250abe116450c803f003604a40228007033e00141e886ef1f621a4c379856b22fd011600280250abe116450c803f003604a40cf83d11f621bbc24d8044804b00fc00d81290cea04fc00280d7004a011c0ad86bf1c1a042c04381e0804b04a433a80d7007e006c0028fb1093604fc0cf8091004a19f2048c7b3008b1bcc349859b014a0f22012c327000a04a401f801b0cea035c867813f004a067c16181b11f62127415e82d5038a0f641e8804501f6286436c91c7018a027452b4045879e0f4405b8a18804b00fc33a801b000a035c0a08011027e11dc2c5864b1f62126c86782bd1866365c26a80450f56095c04880248217192c08541418cea035c01f90d1003504fe0028129007e04fc3e58007003619447d884a10362192c686862f0a92004209fc00703ba04a204ec5c50f96130401f801b000607842dc859b062a454a044cc2318fd00fe01f86cf033e04a404480630b0e1574103855e811305040d8809d033a00fc367819f0c9204a416a81c50f9605a402f81ad0022084c2af8ce3143204fc02386bf0caa34ec32c867d07ae0f6407d80c517260224602421388b2338c50c4169813a00fc0a081b10f9605a40ce87cb060a454c2a8849b04c600420b4c5b90b7e166c0fd915309361314263843100fa05a4529403f8006001c0cf8129033a13fc01f845900c628640c587ca807f05040d88007007e067a103ca192252081a01fc55f0252001406b82c5007e0f0c79941418252084c0a08a190816153402f807722ca067a109c2130abe001410b818d1431085e109855f02521f2c0ee800717360fa43808abc8427102c02f812908b2018c50c87cb19c6067a0a3c1f3000a084c0cf80050252085c50c81f301ee051a10bcf9d07a21a4c634421381ae443c023420d875a43d400f807684170f3c88081f683cf0d740bf90550792061c1e7910083bb0014001819d0b3e13fc80a81b10c96077424d819f0ae244f402f419ba1fe006a0ccc0190251060e0d08209030d056621c8010828f433c00d41138362097c4ea40a583021612030c371025100e60cc8006800b00140018fc10072006432b81e7187900e6052800583060564002819b00c20f441f680190072195a052c0a500c200140cd815907a2051c0894207a2b2011a0ffcb8d241105365c6814c80372e3400d40b1971a02c205ecb8d017902ee5c680ba817f2e3405f413b971a04ea0b5cb8d02d506565c68194831b2e340c6416d971a05b2075cb8d01d5012e5c6804a81f32e3407c41fd971a0e0203acb8d00e9026e5c6809a83f32e343634135971a04d20fbcb8d09e507d65c68a5c83e72e348b641ef971a24120f6cb8d2231079e5c68a4c83cb2e3469e41e1971a48320efcb8d075107665c6875483af2e349534105971a04120eacb8d142d074e5c6916083932e3452f41c5971a1fca0e0cb8d0fb506f65c68a7483772e3457741b3971a2d420d8cb8d145106ae5c68ad283532e345b641a7971a25ca0d1cb8d135106865c68942833f2e34504419d971a28ca0cdcb8d1609065e5c689da83232e344fd418f971a278a0c3cb8d1391060e5c689f682ff2e344ff417d971a2f5a0bbcb8d161905c65c68bfe82df2e345b74167971a2b0a0afcb8d17b105765c68b9c82b32e3455d4155971a2a1a0a4cb8d137d04e65c68abe825f2e34547412b971a203a094cb8d14cd04765c6896681a72e344ad40a9971a26b2036cb8d136901865c68bfc80bf2e344a94005971a00145e9854900c100165c68005000e017c4d28abb00da2ff40018c7d172901865c68abb00c2195c1ae805f015205fa02fcb8d000a01b45fe85c517a636f42dc4005971a02a400280190252195a002cb8d157601b402f80d3000a0182069c06d0116195a02fcb8d00da02a42c68b9515762dac02f82210032195c069807d099643042188c050035034e7a581cc80bf2e340548b951576017c93880a48153000c036cb8d0032195c4fb806d0036097c0b7406d971a01b40318bf917fa034c1e78d3b0151034e0369245023902a607b80a880db2e3408e80190cae034c37e80b910c219045ca812b000e323403640d3971a04745fe8bf901ee0eb40548d3b1a4228541e7859b1b7a004406984e724aa205a08ecb8d0032195c08e8129949a1cd455d411d8a8e2e344d28abb0032195c1ae87ff00bd046e312801082272e3455d8bf918960fbc4fb81fb07561b843a240e982260042070cb8d13f627dc32889fe81bb2e341a9814d0032035c78880dd0baa21145c683531e2219342ea801901ae0d1c1a880fd0212041c03a805f04421cdc6b4906d0dc2191c59e40dd971a00641a3835301ae053400d8c3d020e017c06e8551002103765c68113223204ba06bcb8d14ce0d9c2af40d386a603dc5c683ad06a63c4483d406b89ce001a029c0d7035100fe32884a119c23cb2002c58d007e192c04c80dd023a014c069800500d5005654e80148193) (ReplayFast.packedGroup 6 0x1dc051802f05222d840a583b8805f141c01791da814700542a3802d0102141c8ed807f0a8602e403b8e87199e0ee4060814b0bda02cc01040818032151c01685410466044403b8e1d0b7e05b2016c0030102045405880a30a8e00b42a08111046603bc0a580190a0e14a4062813f020614d474d8e970ad63972081c111046637542cd8e8f0ac607f2062c5070a4a459a058c081022a00b400a854700ee150c323888b1126126c00a86470b2a00142a08047231237542cd8fcd01523dfc0af4081802a150c2a38019025a02e407e85410006151c03b80190162046200ac0190a8a005400d854700ee000c2c780c501023dec0c74081818a165c2a380770b2a02040d881031af103162cb80030b2a017c0d081a704be0592040c081018a132a0b2c0c5184d04660e487ca81631cd405840bb8b7e05940c740158006141c2a085450a8e01dc08c801503de066c02f8129040a3dfc60f859b00f6126c05d4015823215142a0801503df006c3e592950c6500562a2801500360464283854700ee083487f81c98252067c91c8a1882b300e443441198a8a000c08c80150a82063c2a3807704163dbc1068186823315140018541031e151c0f785be818b150c0ac4015818a1504001801b0a86151c0b480770232070400a818e8233006400182070a0e066a062c0030036141c0c88119000606442cb80c50b2a068c0d48081098e12840024119803204620ddd295003505f60be804681b70034036812900c606ec00d80db0b26067c00281c921ca13241e5849b00dd076600681d900d9085e03686f103b31a4c10c800483770f3c10b8a1906a612d20dac0d3021204ba0b9c59302e606d42dc8632836b03542cb8019043e08940ec80d50b2605cc10f81b507a216e40dd4225843e165c0b980d5025e050c0ae83d10369087e00c8599036205540d5816f0e220d7437091391f0e061416b89d4836b1bc434881b482e700642c980d5043e167c370863303760f443e5817307da0eac38882d7031d087e06a85970b3205bc0ae801903b304a464680770aa2057402e8d34836b3cd400240eb800a3b3479084a101d506260238c6d000905f600281cb221d05960dd8d5d02f9046687f855e822f43d403b410b80322862071c55100d1030e04e8007022e046406140cf81c63bea05bc1f321c20762037c1810281005e2a5806f002e059400c80b7019d03ce1d6801e819f1bfc06d83cf081a07ec07940b78a9601bc00c80a100ee05ec1d6801f016e072c0ba84f51c5502de00c817b06ee1cd40a480f702d501be0b2806e8143152c37f80b7079e0064006845902f61cd41b98167017e1a4c3774017875a059437f87b70142164406789f5080e49541168cdb09e2005c25f810a802f336c00b841f2485033e0b2854b00ee007c05081b5019e47840c441b58a9601dc00f859b036902866a780a0836b0f3c00c817b043e081a050c1650f6e152c03b801f036a08943bc8019001a028402580d71c0908962a58165036a0f3c2cd817b043f1cd46bd8166836b1edc00c817b0dfe27d420381fb036a1cd40a4815519fa034a0dac05f009606d2089c259003230ac218906d003610f40894165844a15042a5816500ee0d1c1a9801902f603dc1118005028e006c39a825f025e1e1c0aa41658dfe16440b2821f0b5e172a113c0690035054e06b80e104be054a0b2c59102f61bfc0b28f170b960ffc00c85410262389a112c225068e0d4c2a58019040d08962a58353064e05ec0e587350cfa04e2111c19700da49c40a4403f807e19820bdc54b02f507c60948109015105ee0bd854100321534082417b8dfe164c11485cb01fa08a42c981c703e20eb43db81658b5a0cea0a9c00501c245dc05f41038362040c0d341519c023b5c16e8ea4816715142288995016a0ab40598d690cda1d7c1538165008d043672481511d0d038e77f856b1cd5002e7168dd71ca200ac0718153021a002c38d928902f63a4c76e91971e79086e45081690639086600d85d10bd231a40b54213989a00120fcc59b00f506be39a81388237011c08d801a81e7036c1e782111432003402f80f3009606d42a083bd020903ce2c8854d0a82017c0ce81050a3a2aac0d784fd0302001a06dc2111432003410c81f9042601f406d821114321bfc006821903f216442e5822b00ee017c09480d70dde1a444a685410339036e2c886ff0b96190c879860701e60fe41e280da81e7164437f85cb21e6181c19280f28427084450c86ff001a08640fc85910b9608ac02f81b50a8204120fcc541009606c40ce821b0dfe07e411582130b9507e60fc8105026233044ba8e188433003410c81b1042228640fd86ff00da017c66885cb0b1e067410dc54900b908661088a1903f61bfc8354211801a01b4108855f1896085c0944211825208441f7821787a2067a108c1dd00c6006c10881b100be07ec10185c70ac215640ac819d1b4a084e69a80a484230774108855f20f207ec36083f08423003433a820780da051e06b814683bb07740cf41e3813a01ea0eec05f0f96082465c81288023122c00841ad891a00420c6c4890021062e247801082d318bc00840078afe001a0a0c581000d04fe2c18006827712cc00341198b62001a08bc5b3000d042e2d4800681f7145c00340d58b1a001a062c589000d02962c38006813b143c003409189d2)) (q (ReplayFast.packedGroup 6 0x1440b9819d025e074c121405380860144026802d02e6014c0d8815513aa11bc82a81810c92028c02e8e55027d014e328817300a60f4434786ef058a1bcc24d86930b3601bc8bf4053829209d40294051809a00b40218187035606f400c8a190e220964002865100a2014e324865123d217e46b48057086241fc84980c280a3286438881a50166006a026c04d005a06ac0218173037a001432882c11e6618ec31e88730d2e126c2cd806f079901360218015065e0fb41e880bf20e100b600c804d005a022c006402d800a00640268043002a0144160814700aa014c0bb802d1e4d014e14c801500c217342e8801b20fa45240294061809a010c3288c8680ab00143c0804680a3001400a80e1008601340bf8187003201b423781f702e60274347849b03f21bca026c019025e06f400a804302e6067c0268149017e014402a801b02d642d405e81d70a9218ca02ac6470baa35a423c836904d21eac14c907d2292048a028c0bf037a059c02384b71f1e006c1e790b50c8e011c0338555102e04f44f2404d82ce010c205801b009a011c0ad86550bd6096465f8dde809b102c00d8099033e04bc0b9804d017a18cc0029039046d013604c819f037a05cc12c81452336377c19e81451aa20c9c04c8bbb07e203f40fd805517da0a641d183130181011603c819c808700540b880150ef600540268173003a04e201ac019033d005600c804501c6018c00a800d00da04a40cf87cb07a207740ce81c519723e1c91c80d104020ca403b85510172006c10b85211aae168401a825b0085005603180e3008a0064028806100ca023439a8135002a338c08a406581c60184028804506ba1c44032815d0156065a032cd2300ee154438880b90036097439a8101006a0d7469a851b219a14040bf81c103ce048465c874901c90186028804500c204bc0a48c2b01fa34d428d81590d32433400d8641102e02e2030c04501d604ba028c063008a0064032805101d605cc691863300ee025c05e40518032038c02280651a4601dc1ae80a500a2018404bc259012e485c05c811b0e9a006a052c0f301c5019603280e280c7038c00c80a5033a018c0cb806581be04ba031c0a500320674031801b008a0192052c0e3008a00640528129033e0f4405881b10b2204a40cf83d1001a1bec03182170b360764108910d01f601da058c00d0252018c06d859b042d0296031801b008a02c40528c5d0e6a1c4405480fd020e096412f807702fe4a642698d36814b038c05885b7008a19d41e881031a4641540c080a50212045407a40a58a3e32bc27e8691014a43a4003410380c6006c2db8675034a1cd4388810704be03d61ae8cb91f0e415489c80d103a20bf419b8771042902c602288650292018c05840eb98ba034a071c1bd003228640a180451a4601dc071801b0e22096412f8187012e485c08d874c81c7006450c80450286348c03b8c5d023a154405c40c38b3601aa058c0650035011600c8045143206f405880450186061c0a18f0f01d606aa061c0450032286421881bd01861c4202fca190286047478681bc808b10c400c805f025e067406f8045032d037e028815c808b04bc0dd8641008a17e202fc05f003210c406f819f02520f4407180f5087a040a07ac0190252067c1e880f50207006c6a6818881eb0064006806d0252067c1e8855100ee48e41f687cb064e03d207dc3d1197248e437881fb222a1f2a071c0690172006a06fc05f01be191478780e301d710c421e91990035038e0b7818502a9037e00c805f01be038c07580fb00c611c207dc01b08e203ec4f3807681eb1bec343870f000a1934910815481d71c440a440e38032017c06f843104b2427c00d806904be15240c740df8862438403b80df02921c4412c909f01c6006a06fc173086202f4061c25904be427c00d40bda1c201dc1b8835b0d2602f41d88c031efa0f3c8af829720ba3d34061405f81d603d408884310206006402f80df023201a400d909f04b23aac084811482330064081805f21c2009208ac0a901a603141ae80aa80bf017c108820921f9044607a8063003610f400c80fb00ee041461e86fb0362017c38782031e45040e00c87cb03fe1d4a07dc0630ac2089a07ac01902ba26040ce8ca3025d03ae00c800d0c8a03ac07981b501a6047c1bb40f38032003439a8019001a191407940eb8032003432280eb0e6a03ce0c2801481d7219431940df8292061c0c7817f030632e201ec09d0baa00f406f8449027610ba062c711036a0dda046c1ff011902ee78681a28167433c33c867d0586178c3a784ca8163075439a40ad9562011a051c6490d5603ec056842081031e3c6b4845e80ff3c040d68dca80bb04fc8548006807b0274645402f80320032016c25904be4a7c00d402180ba334200ac1f102b900462cd814080170af40be40038a8a151c001807701e600541d6800b20fa072c781400b81ee05d2001c0150006002c2a085470022049c088914f01750046005801508ba141c29686e1002200f42fc4011802a002c22e85070a8e15048ed81110466150c03b8e8f1b66008400885391d25002e00a80030a0e14642a18547005a15046078081034a02e40b991db00fe00bc8cb913502f20a441dc8c8b029621a43af800501ea19b4420803901d6002c0d68da8805f005401685430102151c28391db02e6) (q (ReplayFast.packedGroup 6 0x5c7778cd3031600fc6e58b2b012a023a00bc09f134e03c46454011800a3c0400680190a6a21fc00880b50a5e194c6e586db0316078c7778049019d004624280031e85003677a80191e0201fc0c6803b1dde14ac04f8c75026203bc2cc8030800f033c0a04001801e0014000801d24a600640088e870a96000c00681bf029e44d47a181b7002e26646e58f010016194c0c585350a62121436c8eef000e020425f8c98803b000400b85390015004600b80190002372c0ab821d1c4e058400840178a9e0012006c00f003200046e5814f046604c474381571c4d00060028019000200340868e27029e000c2a781310082194a006c00f000a00640008e87029e005c71380030a96153c0068009040a083c311801b8e66194a00bc0ed00062492000c0050a9600140a780010a9e0022000c005029e036400080270a9e01ca000c00f1c02058c724804f029e23c40f48ee703d63bfc89a80d9232e2aa473581cf0466069400b8eb505420a947808ea51dae032c0a8824500660c0400080830e3e3c0c7628675026e19c430a8c11111d005e00781631c92053c47881e91dce0c2c89a80d9232e2aa473580e703d63bfc0e780171d4a0aac62d80cb092a024477a40178e720a2200ac3b30009004629c8028801f335c002400d80461f2a005c07f1de900160018019000a002c33a8207005e0016006800f00220524005812f000a0d1c043801b02ce00548698259057a0bc4143807d21820552007c00f002b0044097801519ee034a007c011001e18cc097801501a6005c0aa922900420814012401780220dbc0b5825905aa27943238d690059003e00680a106de00340bd8011001619d41b9837706b6059c0a4816b002e03dc85183cf001d004600a836f0022041439a4011803e002c00881970cea0074006401f8022002c00a8675001a3c340d0801d8e22097c2a880350035004600683bf002200742a8801b001619d40748169029a19e200ec7dd001900460068347077e0054008864904ea19aa008c00d077e004200ac00d002a171400e863302ce007c5c98093106616e406a809d0b3601ec03588c30111007e00a801d025e059c00685c50c660d1c00d801f02aa00dc03b83bf04422cd42dc859b0072167c24d81e2807310f4262403780360074097801f03b6055200fc015003a04bc00683471bbe096400f90db00ed007e1a3864b01320efc1108fd9080d007600a808b240e007400a800d003e0d1c0d28037077e088403890ad0f1900de002801b001619d400683e900ee49c4388814d016606ca00ec015001600342e2801f00360d1c16a83e902d2159c00e805908be19fc1df822104ba33cc74780d105f63604203401f801a002c0438004802b00540058675001a007c01ac0f7005b002c33a8047039607d4033911e803f0dbc0058675002a007c12c89e5000a00b403b8223016e06540be812f020e044a016c01f04b2002c00683bf00e20aec19380dd0cf9007e2a8802c802b005400e801f005b01dc86d8711025d007e005801b0bd6011c117800c803b002c00d81690d01005600d825f0292002c0cb927100ee1544074400b801a0eb400a800b003a0964062400b801a002c00f8116803b0064006800b08b207cc00a8363005a00740ce806d04b2011400d82e30c8235342ea80b90096344c1b484311a6a00f200ec01d005b011c0058019001a116400281f30136443a00ec0190016003400a8259237e006c7f581e104250056005800d003e01dc65280150016003422c90f50032006c0ce8197130204bc6148004802b002c006801f00ee1c24652801b00d21d348d6811a80171dec09c8133017604e4005801501161dea00ac015003604e400c855f03da1c4200ac00b02e204e420580190abe191c38882591ad2011c00a80048023154407c400b835204cc002800b00361e1c008801903d9004600c81a9000a04cc005801b0f0e09640ef800d0abe348c03b86c5077e03e2005c005001a00447cc9159001500460b880150022011a00ac19109d60b0409c401181ee0032007c04703963e3a006c015001a003c3bd81e5035d003e006800f0032017a007c015001a0074016800f0022006406b4011833200d400683d10de6166c00c8210801f001400880370ca2003a01bcf0d02cd003e084837700720f441e9812b19f6317407f91e5021e1a5c01b8639082a11b4007874b0ed22c0c3498a7703261bb201cc6ef0d2633ea008c0050152034c03a81a707a24154237868f0de60604057849b0021007600e802d82ba04bc00c8143001a2604651819c803b0014006801d0ca200b409580d30032067c67d81b519ee317407f835f021e00dc21981210cfa1d9c092402d801a0074016811d1e1a042a016c0050ca20f443d9868f058a1bcc349849b0b3645fc0c080c8803b00140bb80a902ce48b40bf8f0d005d003600a8043005a00340ae816f02ce05dc00e817f000a0cbc33e80190252054c0ca801a803b059c00c812924e21c4403b825900720c9c002801d003619248ac80ad05e500e60b3801902521cd407e871104b249c403b817702e60fc40fd81cd038e024c0c08005212e00e400e801b0e8247a200ec5e1218a016c34d8168801b00640028051005a05cc00681b1003a0552006c05500a6006c0218651009a10f43c3867904b205a40ad869b00ee348c006822280ab) (ReplayFast.packedGroup 3 0x15000a153c0028553001e001400880010a9608ca000c007000a3bbc008800300023c040c58dcb001205e4009800b007e2cac329400b800a029c36c8652800f0044001800d1c4e181c6e5802b0c0e372c0d28001001614d420e80171c02308c0e181b9000d005e002800f018e1e54239871705aa1c8404284c10f1e3f8c13d4011800a152c7438011001e001400c800d1c4e000c78086530dea253c10d8067116a2302008c005001a00447438dcb019a0034713802b0002002c29c8d451c910046004801a801b000c0028f01001a350c00080190262004432986d90a62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32532 : (runProg 6 (evenMask 217) (s32532,get4 s32532 0) p32532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h58 h61 h64 h69 h84 h91 h93 h94 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32532 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4383 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z768,(R Z5328 u93 93),Z768,Z768⟩,⟨Z1650,Z5956,Z1650,Z1650⟩,⟨Z2623,(R (R (R Z6996 u28 28) u40 40) u104 104),Z2623,Z2623⟩⟩,⟨⟨Z267,Z4698,Z267,Z267⟩,⟨Z909,(R Z5530 u93 93),Z909,Z909⟩,⟨(R u107 Z1805 107),Z6180,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2908,(R Z7444 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z450,(R Z4848 u127 127),Z450,Z450⟩,⟨(R u7 Z1137 7),(R Z5646 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),Z6428,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3315 u127 127),(R (R (R (R Z7761 u28 28) u40 40) u104 104) u116 116),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z599,(R Z5020 u127 127),Z599,Z599⟩,⟨Z1338,Z5774,Z1338,Z1338⟩,⟨Z2345,Z6672,Z2345,Z2345⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4447,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z796,Z5360,Z796,Z796⟩,⟨(R u65 Z1694 65),Z6020,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,Z7089,Z2667,Z2667⟩⟩,⟨⟨(R Z297 u69 69),Z4745,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z999 84),(R Z5567 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1879,Z6240,Z1879,Z1879⟩,⟨(R u121 Z2952 121),(R Z7502 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z481,Z4886,Z481,Z481⟩,⟨(R u71 Z1174 71),Z5670,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z6488 u116 116),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3373,(R (R (R Z7835 u40 40) u104 104) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5050 u127 127),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5820,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2409,(R Z6746 u116 116),Z2409,Z2409⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4543,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z825 1),Z5397,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1739,Z6076,Z1739,Z1739⟩,⟨(R u126 Z2809 126),(R Z7228 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4794,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1032,(R (R Z5585 u93 93) u127 127),Z1032,Z1032⟩,⟨Z1924,Z6308,Z1924,Z1924⟩,⟨Z3071,(R Z7633 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4929,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u84 Z1213 84),Z5700,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R (R Z6550 u28 28) u40 40) u104 104),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3427⟩,⟨⟨Z691,Z5235,Z691,Z691⟩,⟨(R u84 Z1438 84),(R Z5837 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2481 108),(R (R Z6824 u40 40) u104 104),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z4071⟩⟩,⟨⟨⟨Z163,(R Z4646 u127 127),Z163,Z163⟩,⟨Z884,(R (R Z5414 u117 117) u127 127),Z884,Z884⟩,⟨Z1760,(R Z6130 u28 28),Z1760,Z1760⟩,⟨Z2848,Z7337,Z2848,Z2848⟩⟩,⟨⟨Z387,(R (R Z4825 u93 93) u127 127),Z387,Z387⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5626,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1977,Z6368,Z1977,Z1977⟩,⟨(R u126 Z3207 126),(R Z7732 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4985,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u57 Z1245 57),(R Z5742 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2286 108),(R (R Z6610 u40 40) u104 104),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3505⟩,⟨⟨(R u7 Z723 7),Z5292,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1579 u27 27),(R Z5856 u127 127),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2560,(R (R Z6877 u40 40) u104 104),Z2560,Z2560⟩,(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4405 u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,(R Z5338 u93 93),Z774,Z774⟩,⟨(R Z1654 u94 94),Z5972,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2631,Z7026,Z2631,Z2631⟩⟩,⟨⟨Z271,(R Z4705 u127 127),Z271,Z271⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5541 u93 93) u127 127),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1821,(R Z6196 u28 28),Z1821,Z1821⟩,⟨(R Z2928 u104 104),(R Z7450 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z459,Z4856,Z459,Z459⟩,⟨(R u7 Z1145 7),Z5650,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z6442 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,(R (R (R Z7789 u40 40) u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z615,Z5034,Z615,Z615⟩,⟨(R u91 Z1369 91),(R Z5778 u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 Z2380 126),(R (R Z6686 u40 40) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4466 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z800,Z5371,Z800,Z800⟩,⟨(R u65 Z1701 65),Z6036,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2672,(R (R Z7135 u28 28) u116 116),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z314 7),(R Z4750 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1007 84),(R Z5572 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1894,(R Z6256 u28 28),Z1894,Z1894⟩,⟨(R u121 Z2960 121),(R Z7530 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z485,(R Z4890 u117 117),Z485,Z485⟩,⟨Z1184,Z5685,Z1184,Z1184⟩,⟨(R u108 Z2175 108),Z6500,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3382⟩,⟨⟨Z654,Z5054,Z654,Z654⟩,⟨(R u91 Z1423 91),Z5825,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u107 Z2428 107),Z6764,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4570,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z845 65),Z5401,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z6092,Z1744,Z1744⟩,⟨(R u126 Z2816 126),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4798 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1047,Z5592,Z1047,Z1047⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6324,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R Z7650 u28 28) u116 116),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4944,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u84 Z1220 84),(R (R Z5704 u117 117) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R (R Z6564 u28 28) u116 116),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3445⟩,⟨⟨(R Z702 u94 94),Z5245,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5841,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u108 Z2499 108),(R Z6841 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z4102⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4655,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z894 84),(R Z5509 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1764,Z6140,Z1764,Z1764⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7356 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z404 1),Z4832,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1108,(R Z5631 u127 127),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R (R Z6384 u40 40) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3230,(R (R Z7739 u28 28) u116 116),Z3230,Z3230⟩⟩,⟨⟨(R u108 Z582 108),(R Z4990 u127 127),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u121 Z1271 121),(R Z5746 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,Z6628,Z2295,Z2295⟩,Z3524⟩,⟨⟨(R u71 Z739 71),Z5301,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1606,(R Z5861 u127 127),Z1606,Z1606⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6920,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4414 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,Z5345,Z778,Z778⟩,⟨Z1659,Z5988,Z1659,Z1659⟩,⟨Z2651,(R Z7051 u116 116),Z2651,Z2651⟩⟩,⟨⟨Z289,(R (R Z4719 u117 117) u127 127),Z289,Z289⟩,⟨(R Z943 u27 27),(R Z5559 u93 93),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u108 Z1846 108),Z6208,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2940 57),(R Z7466 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z470,Z4865,Z470,Z470⟩,⟨(R u71 Z1158 71),Z5655,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6452,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3326,(R (R Z7803 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z623,Z5040,Z623,Z623⟩,⟨(R u91 Z1375 91),(R Z5782 u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2388 126),(R Z6710 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4494,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z806,Z5379,Z806,Z806⟩,⟨Z1712,Z6048,Z1712,Z1712⟩,⟨Z2680,(R (R (R Z7165 u40 40) u104 104) u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z320 71),Z4782,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1017 84),(R (R Z5577 u93 93) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1899,Z6272,Z1899,Z1899⟩,⟨(R (R u121 Z2964 121) u123 123),(R (R (R Z7559 u40 40) u104 104) u116 116),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z489,Z4895,Z489,Z489⟩,⟨Z1198,(R Z5692 u127 127),Z1198,Z1198⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6512,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3388⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5201,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5829,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u107 Z2438 107),Z6786,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4582,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),Z5406,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,Z6108,Z1752,Z1752⟩,⟨Z2827,(R (R Z7273 u40 40) u104 104),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z342 7),(R Z4816 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5597 u127 127),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z1968,Z6340,Z1968,Z1968⟩,⟨(R u126 Z3195 126),(R Z7689 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z547,Z4949,Z547,Z547⟩,⟨(R u84 Z1225 84),Z5715,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6576,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3470⟩,⟨⟨(R u7 Z707 7),(R Z5257 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1557,(R Z5846 u127 127),Z1557,Z1557⟩,⟨(R u57 Z2512 57),(R (R Z6851 u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4191⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4671 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z901 84),(R (R Z5517 u93 93) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1790 u43 43),(R (R Z6150 u40 40) u104 104),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2876 u127 127),(R (R Z7383 u40 40) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4837 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1123 u94 94),(R Z5637 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),Z6400,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z7746 u28 28) u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z586,Z5007,Z586,Z586⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5762,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6644,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3548⟩,⟨⟨(R u71 Z746 71),Z5305,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5865 u117 117) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2607 u116 116),Z6931,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4431,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z787,(R Z5351 u127 127),Z787,Z787⟩,⟨(R u1 Z1677 1),Z6004,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7074,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z293,(R Z4737 u93 93),Z293,Z293⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5563 u93 93),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6224,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2947 57),(R Z7477 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z477,Z4880,Z477,Z477⟩,⟨(R u71 Z1167 71),Z5664,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z6468,Z2136,Z2136⟩,⟨Z3353,(R (R Z7824 u40 40) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z632,(R Z5046 u127 127),Z632,Z632⟩,⟨(R u91 Z1384 91),Z5786,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2394 126),(R Z6721 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4507,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,Z5392,Z811,Z811⟩,⟨Z1724,Z6058,Z1724,Z1724⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7195,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z328 71),Z4789,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5581 u93 93) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6292,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4899 u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1206,Z5696,Z1206,Z1206⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6528 u116 116),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3417⟩,⟨⟨Z680,(R Z5223 u93 93),Z680,Z680⟩,⟨Z1432,(R Z5833 u117 117),Z1432,Z1432⟩,⟨(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R Z6813 u40 40) u104 104),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176)⟩,Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4631,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,Z5410,Z864,Z864⟩,⟨Z1756,Z6118,Z1756,Z1756⟩,⟨Z2833,(R Z7297 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z365 71),(R Z4821 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,Z5612,Z1079,Z1079⟩,⟨(R Z1973 u104 104),Z6354,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z3201 126),(R (R Z7695 u28 28) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4971 u93 93),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z1232,Z5736,Z1232,Z1232⟩,⟨(R u108 Z2281 108),Z6592,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3498⟩,⟨⟨(R u7 Z716 7),Z5271,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1569,(R Z5852 u127 127),Z1569,Z1569⟩,⟨(R u121 Z2542 121),(R (R Z6869 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4686,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z905 84),(R Z5522 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u107 Z1796 107),(R Z6164 u116 116),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7424 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z430 65),Z4844,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1128 u94 94),(R Z5642 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6412 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3303 126),(R Z7753 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 Z590 108),Z5015,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1322,(R Z5770 u117 117),Z1322,Z1322⟩,⟨Z2336,Z6652,Z2336,Z2336⟩,Z3613⟩,⟨⟨Z754,(R (R Z5309 u117 117) u127 127),Z754,Z754⟩,⟨Z1640,(R Z5869 u117 117),Z1640,Z1640⟩,⟨(R Z2612 u116 116),(R Z6972 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4310 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4390 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z770,(R Z5332 u93 93),Z770,Z770⟩,⟨Z1651,Z5960,Z1651,Z1651⟩,⟨Z2625,(R (R Z6999 u28 28) u116 116),Z2625,Z2625⟩⟩,⟨⟨Z268,Z4699,Z268,Z268⟩,⟨Z910,(R (R Z5531 u93 93) u127 127),Z910,Z910⟩,⟨(R u107 Z1808 107),Z6184,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7445 u28 28),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z452,Z4849,Z452,Z452⟩,⟨(R u7 Z1139 7),(R Z5647 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),(R (R Z6430 u40 40) u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3318,(R (R (R Z7762 u28 28) u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z605,Z5029,Z605,Z605⟩,⟨(R Z1339 u94 94),(R Z5775 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2346,(R (R Z6680 u40 40) u104 104),Z2346,Z2346⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4455 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z797,Z5361,Z797,Z797⟩,⟨(R u65 Z1695 65),(R Z6024 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,Z7112,Z2668,Z2668⟩⟩,⟨⟨(R Z298 u69 69),Z4746,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1001 84),(R (R Z5568 u93 93) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1885,Z6244,Z1885,Z1885⟩,⟨(R u121 Z2953 121),(R Z7512 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z482,Z4887,Z482,Z482⟩,⟨(R u71 Z1175 71),(R Z5671 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2164 108),Z6492,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3375,(R (R (R Z7846 u40 40) u104 104) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z5051 u117 117),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5821,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2423 u43 43),(R Z6754 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4551 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z828 1),Z5398,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1740,Z6080,Z1740,Z1740⟩,⟨(R u126 Z2812 126),(R Z7238 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4795 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1038,(R (R Z5586 u93 93) u127 127),Z1038,Z1038⟩,⟨Z1931,(R Z6312 u28 28),Z1931,Z1931⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z7646 u28 28),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u91 Z522 91),Z4935,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u84 Z1215 84),(R Z5701 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R (R Z6552 u28 28) u40 40) u104 104),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3428⟩,⟨⟨Z693,Z5237,Z693,Z693⟩,⟨Z1461,Z5838,Z1461,Z1461⟩,⟨(R u108 Z2486 108),(R Z6827 u116 116),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z4074⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4647 u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z885 u20 20),Z5415,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1761,(R Z6132 u28 28),Z1761,Z1761⟩,⟨Z2850,(R (R Z7338 u40 40) u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z389 1),Z4826,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5627,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),Z6376,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7733 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z577,(R Z4987 u117 117),Z577,Z577⟩,⟨(R u57 Z1254 57),(R Z5743 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2287 108),(R (R Z6612 u40 40) u104 104),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3517⟩,⟨⟨(R u7 Z725 7),Z5296,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1584 91),(R Z5858 u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2576,(R Z6883 u116 116),Z2576,Z2576⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4407 u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z775,Z5340,Z775,Z775⟩,⟨(R Z1655 u94 94),Z5976,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2632,(R Z7036 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z285,(R Z4706 u127 127),Z285,Z285⟩,⟨(R Z940 u20 20),(R Z5543 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1822,Z6200,Z1822,Z1822⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z7451 u28 28) u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z461,Z4857,Z461,Z461⟩,⟨(R u7 Z1146 7),(R Z5651 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z6444 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,(R Z7796 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z618,(R Z5035 u127 127),Z618,Z618⟩,⟨(R u91 Z1370 91),(R Z5779 u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u126 Z2382 126),(R (R Z6688 u40 40) u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4467 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z803,Z5375,Z803,Z803⟩,⟨(R u65 Z1703 65),Z6040,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,(R Z7136 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z316 7),(R Z4770 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1008 84),(R (R Z5573 u93 93) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1895,Z6260,Z1895,Z1895⟩,⟨(R u121 Z2961 121),(R (R Z7541 u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z486,Z4891,Z486,Z486⟩,⟨Z1191,Z5687,Z1191,Z1191⟩,⟨(R u108 Z2177 108),Z6502,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3384⟩,⟨⟨Z657,(R Z5055 u127 127),Z657,Z657⟩,⟨(R u91 Z1424 91),Z5826,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,(R Z6769 u28 28),Z2429,Z2429⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4571,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z847 65),(R Z5402 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,(R Z6096 u116 116),Z1746,Z1746⟩,⟨(R u126 Z2818 126),(R (R Z7255 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4813 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1049,Z5593,Z1049,Z1049⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6328,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u108 Z3116 108),(R Z7651 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4945,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u84 Z1221 84),Z5705,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6566 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3446⟩,⟨⟨(R Z703 u94 94),Z5252,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5842 u127 127),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2504 u104 104),(R (R (R Z6843 u28 28) u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z4103⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4659 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z895,(R Z5511 u93 93),Z895,Z895⟩,⟨Z1765,Z6142,Z1765,Z1765⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R (R Z7357 u28 28) u40 40) u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4833,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1114,Z5632,Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6392,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,(R Z7740 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z583,Z4991,Z583,Z583⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5748 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2310,Z6632,Z2310,Z2310⟩,Z3545⟩,⟨⟨(R u71 Z740 71),(R Z5302 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,(R Z5862 u127 127),Z1614,Z1614⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6923,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4415 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z779,Z5346,Z779,Z779⟩,⟨(R u1 Z1663 1),(R Z5992 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2655,(R (R Z7063 u40 40) u104 104),Z2655,Z2655⟩⟩,⟨⟨Z290,(R Z4726 u127 127),Z290,Z290⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5560 u93 93),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1848,Z6212,Z1848,Z1848⟩,⟨(R u57 Z2941 57),(R (R Z7469 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z472,Z4866,Z472,Z472⟩,⟨(R u71 Z1161 71),Z5656,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6456 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3328,(R (R Z7809 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z625,(R Z5041 u127 127),Z625,Z625⟩,⟨(R u91 Z1378 91),(R Z5783 u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2390 126),(R Z6712 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4498 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z807,Z5380,Z807,Z807⟩,⟨Z1717,Z6052,Z1717,Z1717⟩,⟨Z2683,(R Z7178 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z321 71),Z4786,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5578 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1902,(R (R Z6276 u40 40) u104 104),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7590 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z490,Z4896,Z490,Z490⟩,⟨Z1202,Z5693,Z1202,Z1202⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z6514 u40 40) u104 104),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3390⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5202,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5830,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u107 Z2440 107),(R (R Z6788 u40 40) u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4031⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4587 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),(R Z5407 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,Z6112,Z1753,Z1753⟩,⟨Z2828,Z7275,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z361 71),(R Z4818 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z5606,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z1969,(R Z6344 u116 116),Z1969,Z1969⟩,⟨(R u126 Z3197 126),(R Z7690 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z548,Z4950,Z548,Z548⟩,⟨(R u84 Z1226 84),Z5725,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6580,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3471⟩,⟨⟨(R u7 Z710 7),Z5266,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1562,(R Z5848 u117 117),Z1562,Z1562⟩,⟨(R u57 Z2518 57),(R (R Z6858 u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨Z189,Z4675,Z189,Z189⟩,⟨(R u84 Z902 84),(R Z5518 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1791 u43 43),(R (R Z6152 u40 40) u104 104),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z7390 u40 40) u104 104) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4838,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1124 u94 94),(R Z5639 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z6404,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7747 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u108 Z587 108),Z5010,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5766,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6646 u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3550⟩,⟨⟨(R u71 Z748 71),(R Z5306 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,Z5866,Z1637,Z1637⟩,⟨(R Z2608 u116 116),(R Z6936 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4437,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z788,Z5355,Z788,Z788⟩,⟨(R u1 Z1678 1),Z6008,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2663 u116 116) u123 123),Z7075,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R Z294 u69 69),Z4738,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z958 91),(R Z5564 u93 93),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,(R Z6228 u116 116),Z1871,Z1871⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7480 u40 40) u104 104),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z478,Z4881,Z478,Z478⟩,⟨(R u71 Z1169 71),Z5665,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6472,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3355,(R (R (R Z7825 u40 40) u104 104) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z5047 u117 117),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5787 u127 127),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2401,(R (R Z6726 u40 40) u104 104),Z2401,Z2401⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4510 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),Z5394,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,Z6060,Z1726,Z1726⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7197 u40 40) u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z329 71),Z4791,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5582 u93 93) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6296,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z3019 57),(R (R Z7613 u40 40) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4900 u117 117) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1207 u20 20),(R Z5697 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2230 107),Z6532,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3422⟩,⟨⟨Z683,(R Z5227 u93 93),Z683,Z683⟩,⟨Z1433,(R (R Z5834 u117 117) u127 127),Z1433,Z1433⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z6816 u116 116),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,Z4058⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4633 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z871,(R Z5411 u127 127),Z871,Z871⟩,⟨Z1757,Z6120,Z1757,Z1757⟩,⟨Z2836,Z7301,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4822 u93 93) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1082,Z5614,Z1082,Z1082⟩,⟨(R Z1974 u104 104),Z6356,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z3202 126),(R Z7696 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z573,(R Z4977 u93 93),Z573,Z573⟩,⟨Z1235,(R Z5737 u127 127),Z1235,Z1235⟩,⟨(R u108 Z2282 108),Z6600,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3500⟩,⟨⟨(R u7 Z719 7),Z5275,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1574 u27 27),(R Z5853 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2547 121),(R Z6872 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4245⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4689 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z906 84),(R Z5525 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1797,Z6168,Z1797,Z1797⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7429 u40 40) u104 104),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z436,(R Z4845 u117 117),Z436,Z436⟩,⟨Z1129,(R Z5643 u117 117),Z1129,Z1129⟩,⟨(R Z2024 u104 104),Z6416,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3304 126),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u108 Z591 108),Z5016,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1328,Z5771,Z1328,Z1328⟩,⟨Z2339,(R (R Z6656 u40 40) u104 104),Z2339,Z2339⟩,Z3642⟩,⟨⟨Z758,Z5310,Z758,Z758⟩,⟨Z1641,(R (R Z5870 u117 117) u127 127),Z1641,Z1641⟩,⟨Z2613,Z6976,Z2613,Z2613⟩,(R Z4311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4391 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,(R Z5333 u93 93),Z771,Z771⟩,⟨Z1652,Z5964,Z1652,Z1652⟩,⟨Z2626,(R Z7000 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z269,Z4702,Z269,Z269⟩,⟨Z915,(R Z5534 u93 93),Z915,Z915⟩,⟨Z1814,Z6188,Z1814,Z1814⟩,⟨(R Z2926 u116 116),(R Z7447 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z453,Z4853,Z453,Z453⟩,⟨(R u7 Z1141 7),(R Z5648 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2105 u43 43),(R (R Z6432 u40 40) u104 104),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3319,(R (R Z7768 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z606,Z5031,Z606,Z606⟩,⟨(R Z1340 u94 94),Z5776,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2347,(R (R (R Z6682 u40 40) u104 104) u116 116),Z2347,Z2347⟩,Z3651⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4459,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z798,(R Z5362 u127 127),Z798,Z798⟩,⟨(R u65 Z1698 65),Z6028,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z7122,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z304 7),Z4748,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1002 84),(R Z5569 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1888,Z6248,Z1888,Z1888⟩,⟨(R u121 Z2958 121),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z483,(R Z4888 u127 127),Z483,Z483⟩,⟨Z1177,Z5680,Z1177,Z1177⟩,⟨(R u108 Z2166 108),(R Z6494 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3376,(R (R (R Z7848 u40 40) u104 104) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z652,(R Z5052 u117 117),Z652,Z652⟩,⟨(R u91 Z1421 91),(R Z5822 u127 127),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2425,(R (R Z6759 u40 40) u104 104),Z2425,Z2425⟩,(R Z3995 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4562,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z830 1),(R Z5399 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1741,(R (R Z6082 u40 40) u104 104),Z1741,Z1741⟩,⟨(R u126 Z2813 126),(R Z7248 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z334,Z4796,Z334,Z334⟩,⟨Z1044,Z5587,Z1044,Z1044⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6316,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R Z7647 u28 28) u40 40) u104 104),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z523 107),Z4939,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1217,(R Z5702 u117 117),Z1217,Z1217⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6560 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3430⟩,⟨⟨(R Z699 u94 94),Z5239,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1464,(R Z5839 u117 117),Z1464,Z1464⟩,⟨(R u108 Z2487 108),(R Z6829 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z4082⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4650,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z891 84),(R Z5416 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1762,Z6136,Z1762,Z1762⟩,⟨Z2857,(R Z7343 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u1 Z392 1),Z4827,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1103,Z5629,Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z6380,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3228,(R Z7735 u28 28),Z3228,Z3228⟩⟩,⟨⟨Z580,Z4988,Z580,Z580⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5744,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u108 Z2288 108),Z6620,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3519⟩,⟨⟨(R u71 Z733 71),(R Z5297 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u91 Z1585 91),(R (R Z5859 u117 117) u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z6896 u40 40) u104 104),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4411 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z776,Z5342,Z776,Z776⟩,⟨(R Z1656 u94 94),Z5980,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2634 u179 179),(R Z7043 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨Z287,(R Z4707 u127 127),Z287,Z287⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5544 u93 93),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1828,Z6204,Z1828,Z1828⟩,⟨(R (R Z2930 u104 104) u116 116),Z7455,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z462,Z4862,Z462,Z462⟩,⟨(R u7 Z1148 7),(R Z5652 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z6448,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,(R (R Z7798 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z620,Z5036,Z620,Z620⟩,⟨(R u91 Z1372 91),Z5780,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 Z2384 126),(R Z6704 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4485,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z804,Z5376,Z804,Z804⟩,⟨(R u65 Z1704 65),Z6044,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2677,(R (R Z7153 u40 40) u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z317 7),Z4776,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1010 84),(R Z5575 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1897,Z6264,Z1897,Z1897⟩,⟨(R u121 Z2962 121),(R (R Z7547 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z487,Z4892,Z487,Z487⟩,⟨Z1196,Z5688,Z1196,Z1196⟩,⟨Z2187,Z6506,Z2187,Z2187⟩,Z3385⟩,⟨⟨Z663,(R Z5056 u127 127),Z663,Z663⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5827 u127 127),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u107 Z2432 107),Z6780,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),Z5403,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1749,Z6100,Z1749,Z1749⟩,⟨Z2825,(R Z7256 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R Z4814 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5594 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1956,(R (R Z6330 u40 40) u104 104),Z1956,Z1956⟩,⟨(R (R Z3119 u116 116) u123 123),(R (R (R Z7680 u40 40) u104 104) u116 116),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4946,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1223,(R Z5706 u127 127),Z1223,Z1223⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6568 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3447⟩,⟨⟨(R Z704 u94 94),Z5253,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5844,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2507,(R (R Z6846 u28 28) u116 116),Z2507,Z2507⟩,Z4111⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4663,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z897,(R Z5513 u93 93),Z897,Z897⟩,⟨(R Z1787 u43 43),Z6144,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2874 u117 117),(R (R Z7360 u28 28) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4835,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1118,Z5635,Z1118,Z1118⟩,⟨(R u7 Z1997 7),(R Z6394 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7741 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z584,Z5000,Z584,Z584⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5750,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2313,(R (R Z6634 u40 40) u104 104),Z2313,Z2313⟩,Z3546⟩,⟨⟨(R u71 Z742 71),(R Z5303 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5863 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2592,Z6926,Z2592,Z2592⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4419 u93 93) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,(R Z5348 u117 117),Z780,Z780⟩,⟨(R u1 Z1666 1),Z5996,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,Z7069,Z2658,Z2658⟩⟩,⟨⟨Z291,(R Z4727 u127 127),Z291,Z291⟩,⟨(R u84 Z947 84),(R Z5561 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u108 Z1853 108),(R (R Z6214 u40 40) u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2945 57),(R Z7472 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,Z4876,Z473,Z473⟩,⟨(R u71 Z1163 71),Z5661,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z6460,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R (R (R Z7810 u40 40) u104 104) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z626,Z5044,Z626,Z626⟩,⟨(R u91 Z1379 91),(R Z5784 u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u126 Z2391 126),Z6715,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4505,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z809,Z5390,Z809,Z809⟩,⟨Z1720,Z6054,Z1720,Z1720⟩,⟨Z2735,Z7189,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),Z4787,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5579 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1908,Z6284,Z1908,Z1908⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z492,(R Z4897 u127 127),Z492,Z492⟩,⟨(R Z1203 u20 20),(R Z5694 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z6516 u40 40) u104 104),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3412⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5206,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1430 91),(R Z5831 u127 127),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2451 u127 127),(R Z6791 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4623,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),(R Z5408 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,Z6114,Z1754,Z1754⟩,⟨Z2830,(R (R Z7284 u40 40) u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z362 71),(R Z4819 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,Z5610,Z1076,Z1076⟩,⟨(R Z1971 u104 104),Z6348,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z3198 126),(R Z7691 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z551,(R Z4951 u127 127),Z551,Z551⟩,⟨(R u84 Z1227 84),Z5730,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2279 108),(R (R Z6582 u40 40) u104 104),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3472⟩,⟨⟨(R u7 Z713 7),(R Z5267 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1563,(R (R Z5849 u117 117) u127 127),Z1563,Z1563⟩,⟨(R u121 Z2535 121),(R Z6861 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4205⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z903 84),(R Z5519 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u107 Z1793 107),Z6160,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2878,(R (R Z7391 u40 40) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),Z4839,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1126 u94 94),Z5640,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),Z6406,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3301 126),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u108 Z588 108),(R Z5011 u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5768,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6648 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3610⟩,⟨⟨(R u71 Z749 71),(R Z5307 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1638,(R Z5867 u127 127),Z1638,Z1638⟩,⟨(R Z2610 u116 116),(R (R Z6941 u40 40) u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z790,Z5356,Z790,Z790⟩,⟨(R u65 Z1689 65),(R (R Z6010 u40 40) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2664 u116 116) u123 123),(R (R Z7077 u40 40) u104 104),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R Z295 u69 69),Z4739,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z997 84),(R (R Z5565 u93 93) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1874,Z6232,Z1874,Z1874⟩,⟨(R u121 Z2950 121),(R (R (R Z7481 u40 40) u104 104) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z479,(R Z4882 u127 127),Z479,Z479⟩,⟨(R u71 Z1171 71),Z5667,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R Z6476 u40 40) u104 104),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3357,(R (R Z7826 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z647 u69 69),Z5048,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5788 u127 127),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2403,(R Z6738 u28 28),Z2403,Z2403⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4531,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z817 1),Z5395,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z6068,Z1729,Z1729⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7200 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z330 71),Z4792,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1023,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1023,Z1023⟩,⟨(R (R Z1922 u69 69) u117 117),Z6300,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3020 57),(R (R (R Z7625 u40 40) u104 104) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4901,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u84 Z1209 84),(R Z5698 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2233 107),(R Z6536 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3424⟩,⟨⟨Z687,(R (R Z5231 u93 93) u117 117),Z687,Z687⟩,⟨(R u84 Z1435 84),Z5835,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6818,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4635 u117 117),Z141,Z141⟩,⟨Z873,(R Z5412 u117 117),Z873,Z873⟩,⟨Z1758,Z6124,Z1758,Z1758⟩,⟨Z2839,(R (R Z7302 u40 40) u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z368 71),(R Z4823 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1088,Z5615,Z1088,Z1088⟩,⟨Z1975,Z6358,Z1975,Z1975⟩,⟨(R u126 Z3204 126),(R (R Z7713 u40 40) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z574,Z4981,Z574,Z574⟩,⟨(R u57 Z1242 57),Z5738,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2283 108),Z6602,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3501⟩,⟨⟨(R u7 Z720 7),Z5285,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1577,Z5854,Z1577,Z1577⟩,⟨(R u121 Z2548 121),(R (R Z6875 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4249 u127 127)⟩⟩,⟨⟨⟨Z247,(R Z4691 u127 127),Z247,Z247⟩,⟨Z907,(R Z5526 u93 93),Z907,Z907⟩,⟨(R u107 Z1799 107),Z6172,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7434 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z440,Z4846,Z440,Z440⟩,⟨(R u7 Z1132 7),Z5644,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6420,Z2083,Z2083⟩,⟨(R u126 Z3305 126),(R Z7758 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u108 Z592 108),Z5018,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1336 u94 94),Z5772,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2342,Z6664,Z2342,Z2342⟩,Z3644⟩,⟨⟨Z762,(R Z5311 u127 127),Z762,Z762⟩,⟨Z1642,(R (R Z5871 u117 117) u127 127),Z1642,Z1642⟩,⟨Z2619,(R Z6982 u28 28),Z2619,Z2619⟩,(R Z4371 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4399 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z773,(R (R Z5336 u93 93) u117 117),Z773,Z773⟩,⟨(R Z1653 u94 94),Z5968,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2630,Z7003,Z2630,Z2630⟩⟩,⟨⟨Z270,Z4703,Z270,Z270⟩,⟨Z917,(R Z5540 u93 93),Z917,Z917⟩,⟨Z1818,Z6192,Z1818,Z1818⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R (R Z7448 u28 28) u40 40) u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z456,Z4854,Z456,Z456⟩,⟨(R u7 Z1143 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6440,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3320,(R (R Z7777 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z609,Z5033,Z609,Z609⟩,⟨(R u91 Z1368 91),Z5777,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u126 Z2377 126),(R (R (R Z6684 u40 40) u104 104) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3663⟩⟩,⟨⟨⟨Z35,Z4462,Z35,Z35⟩,⟨Z799,Z5366,Z799,Z799⟩,⟨(R u65 Z1700 65),Z6032,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,(R (R (R Z7132 u28 28) u40 40) u104 104),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z306 7),Z4749,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1004 84),(R Z5570 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1893,Z6252,Z1893,Z1893⟩,⟨(R u121 Z2959 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z484,Z4889,Z484,Z484⟩,⟨Z1182,Z5682,Z1182,Z1182⟩,⟨(R u108 Z2173 108),(R Z6496 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3378⟩,⟨⟨Z653,(R (R Z5053 u117 117) u127 127),Z653,Z653⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5823,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R Z2427 u43 43),(R Z6762 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4567,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),Z5400,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R Z6084 u40 40) u104 104),Z1743,Z1743⟩,⟨(R u126 Z2815 126),(R Z7249 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4797,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1046,Z5588,Z1046,Z1046⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6320,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7649 u28 28),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u91 Z525 91),Z4941,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u84 Z1219 84),(R Z5703 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R (R Z6562 u28 28) u116 116),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3443⟩,⟨⟨(R Z701 u94 94),(R Z5243 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5840,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u108 Z2493 108),(R Z6840 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z4091⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4654,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z892 84),(R Z5417 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1763,Z6138,Z1763,Z1763⟩,⟨Z2858,(R (R Z7348 u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u1 Z398 1),Z4828,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1105,Z5630,Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R (R Z6382 u40 40) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3229,(R (R (R Z7736 u28 28) u40 40) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u108 Z581 108),Z4989,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u121 Z1270 121),Z5745,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2294 108),(R Z6622 u116 116),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3521⟩,⟨⟨(R u71 Z736 71),(R Z5299 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5860,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6907 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4413 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z777,Z5344,Z777,Z777⟩,⟨(R Z1658 u94 94),Z5984,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2635 u179 179),(R (R Z7048 u40 40) u104 104),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z288,(R Z4709 u117 117),Z288,Z288⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5549 u93 93),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1834,Z6206,Z1834,Z1834⟩,⟨(R u57 Z2939 57),(R (R Z7463 u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z467,Z4863,Z467,Z467⟩,⟨(R u7 Z1149 7),Z5653,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6450,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3325,Z7800,Z3325,Z3325⟩⟩,⟨⟨Z621,Z5039,Z621,Z621⟩,⟨(R u91 Z1373 91),Z5781,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2386 126),Z6708,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3755⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4486,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z805,Z5377,Z805,Z805⟩,⟨Z1706,Z6046,Z1706,Z1706⟩,⟨Z2678,(R (R Z7158 u40 40) u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z319 71),(R Z4780 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1013 84),(R (R Z5576 u93 93) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1898,Z6268,Z1898,Z1898⟩,⟨(R u121 Z2963 121),Z7549,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z488,(R Z4893 u127 127),Z488,Z488⟩,⟨Z1197,Z5691,Z1197,Z1197⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6508,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3386⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5196,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1426 91),(R Z5828 u117 117),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u107 Z2434 107),(R Z6783 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z4029⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4579,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),Z5405,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1750,Z6104,Z1750,Z1750⟩,⟨Z2826,(R (R Z7267 u40 40) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),(R Z4815 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z5596,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z1957,(R (R Z6332 u40 40) u104 104),Z1957,Z1957⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7687 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z546,Z4947,Z546,Z546⟩,⟨Z1224,(R Z5707 u127 127),Z1224,Z1224⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6572,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3469⟩,⟨⟨Z705,Z5256,Z705,Z705⟩,⟨Z1553,Z5845,Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z6847 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4666,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z899,(R Z5515 u93 93),Z899,Z899⟩,⟨Z1788,Z6148,Z1788,Z1788⟩,⟨(R (R Z2875 u117 117) u127 127),Z7364,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4836,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1121,Z5636,Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R Z6396 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z7743 u28 28) u40 40) u104 104),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u108 Z585 108),(R Z5001 u127 127),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1288,(R Z5752 u127 127),Z1288,Z1288⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z6636 u40 40) u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3547⟩,⟨⟨(R u71 Z745 71),Z5304,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5864 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2596,(R (R Z6927 u40 40) u104 104),Z2596,Z2596⟩,(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4422,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z782,Z5350,Z782,Z782⟩,⟨(R u1 Z1672 1),Z6000,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7072 u28 28),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z292,Z4735,Z292,Z292⟩,⟨(R u91 (R u84 Z948 84) 91),(R (R Z5562 u93 93) u117 117),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u108 Z1859 108),(R (R Z6216 u40 40) u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2946 57),(R (R Z7474 u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z476,Z4877,Z476,Z476⟩,⟨(R u71 Z1165 71),(R Z5662 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z6464,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,(R (R Z7818 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z629,Z5045,Z629,Z629⟩,⟨(R u91 Z1381 91),(R (R Z5785 u117 117) u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 Z2393 126),Z6716,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4506,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z810,Z5391,Z810,Z810⟩,⟨Z1723,Z6056,Z1723,Z1723⟩,⟨Z2738,(R Z7192 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z327 71),Z4788,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5580 u93 93) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1919 u69 69),(R Z6288 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7595 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,(R Z4898 u117 117),Z493,Z493⟩,⟨(R Z1205 u20 20),Z5695,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6524,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3413⟩,⟨⟨Z679,(R Z5222 u93 93),Z679,Z679⟩,⟨(R u84 Z1431 84),(R Z5832 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2454,(R Z6796 u28 28),Z2454,Z2454⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4627,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z859,Z5409,Z859,Z859⟩,⟨Z1755,Z6116,Z1755,Z1755⟩,⟨Z2832,(R (R (R Z7285 u40 40) u104 104) u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z363 71),(R Z4820 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1077,Z5611,Z1077,Z1077⟩,⟨(R Z1972 u104 104),Z6352,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z3200 126),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z557,(R Z4968 u93 93),Z557,Z557⟩,⟨Z1228,(R Z5731 u127 127),Z1228,Z1228⟩,⟨(R u108 Z2280 108),(R (R Z6584 u40 40) u104 104),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3488⟩,⟨⟨(R u7 Z714 7),Z5270,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1568,Z5850,Z1568,Z1568⟩,⟨(R u121 Z2541 121),(R (R Z6864 u40 40) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4227⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4683,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z904 84),(R (R Z5520 u93 93) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1794,(R Z6162 u116 116),Z1794,Z1794⟩,⟨Z2885,(R Z7397 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z428 65),Z4843,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1127 u94 94),Z5641,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),Z6408,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3302 126),(R Z7751 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z589,Z5013,Z589,Z589⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5769,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2332,Z6650,Z2332,Z2332⟩,Z3611⟩,⟨⟨(R u71 Z751 71),(R Z5308 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1639,(R Z5868 u127 127),Z1639,Z1639⟩,⟨Z2611,(R Z6949 u28 28),Z2611,Z2611⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4443,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z794,Z5358,Z794,Z794⟩,⟨(R u65 Z1692 65),(R (R Z6012 u40 40) u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2665 u123 123),(R Z7080 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z296 u69 69),Z4743,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z998 84),(R Z5566 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1877,Z6236,Z1877,Z1877⟩,⟨(R u121 Z2951 121),(R (R Z7482 u40 40) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z480,Z4883,Z480,Z480⟩,⟨(R u71 Z1172 71),Z5669,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6484,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3372,(R (R Z7834 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5049,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5817,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2404,(R (R Z6743 u40 40) u104 104),Z2404,Z2404⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4539 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),(R Z5396 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1732,Z6072,Z1732,Z1732⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7205 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z331 71),Z4793,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1025,(R Z5584 u93 93),Z1025,Z1025⟩,⟨(R (R Z1923 u69 69) u117 117),Z6304,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z3029 57),(R (R Z7626 u40 40) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4903 u127 127),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1212,Z5699,Z1212,Z1212⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6544 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3425⟩,⟨⟨Z689,(R Z5233 u93 93),Z689,Z689⟩,⟨(R u84 Z1437 84),(R Z5836 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),(R Z6819 u28 28),(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176)⟩,Z4069⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4639,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z882,(R Z5413 u117 117),Z882,Z882⟩,⟨Z1759,Z6126,Z1759,Z1759⟩,⟨Z2840,(R Z7333 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R Z386 u104 104),(R Z4824 u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5616 u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1976 u104 104),Z6360,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z3205 126),(R (R (R Z7725 u40 40) u104 104) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z575,Z4983,Z575,Z575⟩,⟨(R u57 Z1244 57),Z5741,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2284 108),Z6608,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3503⟩,⟨⟨(R u7 Z722 7),Z5290,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1578 u27 27),Z5855,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2556 u117 117),(R (R (R Z6876 u40 40) u104 104) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨Z262,(R Z4695 u117 117),Z262,Z262⟩,⟨Z908,(R Z5529 u93 93),Z908,Z908⟩,⟨(R u107 Z1802 107),Z6176,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7442 u116 116),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z446,Z4847,Z446,Z446⟩,⟨(R u7 Z1135 7),Z5645,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6424,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3306 126),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z593,Z5019,Z593,Z593⟩,⟨(R Z1337 u94 94),(R Z5773 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2344,(R Z6668 u116 116),Z2344,Z2344⟩,Z3645⟩,⟨⟨Z765,(R Z5312 u127 127),Z765,Z765⟩,⟨Z1649,(R Z5872 u127 127),Z1649,Z1649⟩,⟨Z2620,(R Z6995 u28 28),Z2620,Z2620⟩,(R Z4374 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32532 ok32532)
