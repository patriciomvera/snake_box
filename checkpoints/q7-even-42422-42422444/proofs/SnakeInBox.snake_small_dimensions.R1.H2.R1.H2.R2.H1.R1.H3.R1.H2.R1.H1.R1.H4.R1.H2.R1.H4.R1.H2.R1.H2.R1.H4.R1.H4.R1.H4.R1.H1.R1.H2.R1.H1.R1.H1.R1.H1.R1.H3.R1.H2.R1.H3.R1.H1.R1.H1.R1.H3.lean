import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s27601 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954868683179196480) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 119858310889516) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 16643981412) (lf 5302214727) (lf 5302214727)) (node (lf 1999084) (lf 7305793440084505690132) (lf 1999084) (lf 1999084))) (node (node (lf 1663115) (lf 1080990363735162982) (lf 1663115) (lf 1663115)) (node (lf 1351112876580175884) (lf 119858847760436) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1777753) (lf 1103500666968145956) (lf 1777753) (lf 1777753)) (node (lf 3473723) (lf 7231979445490303877146) (lf 3473723) (lf 3473723))) (node (node (lf 10182836931262867980292) (lf 1116978477548617756) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107986125593821334) (lf 12885426234) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1859747) (lf 5903633718300100444168) (lf 1859747) (lf 1859747)) (node (lf 3506545) (lf 1044953871946547238) (lf 3506545) (lf 3506545))) (node (node (lf 88521223397525) (lf 9150539916047970631720) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289283) (lf 9150593979034708475980) (lf 117111747289283) (lf 117111747289283)) (node (lf 202317723713616) (lf 7231790286609372577804) (lf 202317723713616) (lf 202317723713616)) (lf 954857688331354156))) (node (node (node (lf 1335435) (lf 1080976069815566412) (lf 1335435) (lf 1335435)) (node (lf 99517145063557) (lf 7822239241346715402292) (lf 99517145063557) (lf 99517145063557)) (node (lf 1712209) (lf 1103489669972656136) (lf 1712209) (lf 1712209)) (node (lf 3260685) (lf 7010483406417541988374) (lf 3260685) (lf 3260685))) (node (node (lf 7527046286980775231620) (lf 8486258964412544385052) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174653609) (lf 864791188308705334) (lf 16174653609) (lf 16174653609)) (node (lf 1794139) (lf 1103490773108179006) (lf 1794139) (lf 1794139)) (node (lf 3408201) (lf 1044926383752790048) (lf 3408201) (lf 3408201))) (node (node (lf 117110136348821) (lf 774711500656181288) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 1117015860944044090) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108608413863) (lf 7305631303900850290696) (lf 128108608413863) (lf 128108608413863)) (node (lf 3441021) (lf 8191327250706466537534) (lf 3441021) (lf 3441021))) (node (node (lf 6375596059) (lf 126455112319016) (lf 6375596059) (lf 6375596059)) (node (lf 5436399685) (lf 119860995244116) (lf 5436399685) (lf 5436399685)) (node (lf 1007699) (lf 7969687071156861091852) (lf 1007699) (lf 1007699)) (lf 954862086109429812))) (node (node (node (lf 9463472261) (lf 123154362794070) (lf 9463472261) (lf 9463472261)) (node (lf 127004935774371) (lf 12080070708) (lf 127004935774371) (lf 127004935774371)) (node (lf 1080987069898670224) (lf 1103496267310956556) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3391773) (lf 7969849206241004863510) (lf 3391773) (lf 3391773))) (node (node (lf 1140957193) (lf 810733700605444124) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 8855355989767643299894) (lf 12282405043) (lf 12282405043)) (node (lf 123710025195727) (lf 1103500669249847366) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359063) (lf 7674728330355460833316) (lf 3359063) (lf 3359063))) (node (node (lf 14563942551) (lf 7084369471799921393704) (lf 14563942551) (lf 14563942551)) (node (lf 96111964126363120197550110) (lf 954868680830386240) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136355549880550) (lf 7674611221371986198536) (lf 136355549880550) (lf 136355549880550)) (node (lf 1116978478555529244) (lf 8191327255104513048646) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 53330676293661) (lf 7822239236948668891180) (lf 53330676293661) (lf 53330676293661)) (node (lf 13893214411) (lf 123152013983830) (lf 13893214411) (lf 13893214411)) (node (lf 1108019663920054450) (lf 7969849200743446724620) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 100064618299446))) (node (node (node (lf 1237127) (lf 123154631262304) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 112162266251316) (lf 15637749927) (lf 15637749927)) (node (lf 12544308434414017740820) (lf 1103472079396962336) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162411) (lf 7969930271034297679894) (lf 3162411) (lf 3162411))) (node (node (lf 1204243) (lf 85768618328092) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 1008906378800791606) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025179297) (lf 5460866824533992112136) (lf 123710025179297) (lf 123710025179297)) (node (lf 3514795) (lf 7305766428382346068006) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 8265006128515753967656) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 123158187999296) (lf 5033746499) (lf 5033746499)) (node (lf 1941709) (lf 1044943974328483848) (lf 1941709) (lf 1941709)) (lf 92368305684520)) (node (node (lf 123708011454621) (lf 864785692227010604) (lf 123708011454621) (lf 123708011454621)) (node (lf 114912724082829) (lf 9150621008329054142554) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 7231817312605183361044) (lf 16712130791) (lf 16712130791)) (lf 12214951990)))) (node (node (node (node (lf 286739) (lf 1008911878707740736) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 1035922479141126188) (lf 55528357404707) (lf 55528357404707)) (node (lf 7449731143) (lf 136355548954736) (lf 7449731143) (lf 7449731143)) (node (lf 3416479) (lf 7969885233938512265236) (lf 3416479) (lf 3416479))) (node (node (lf 81000833945388945089052676) (lf 1117024658312331376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611185293) (lf 9150593965840568942644) (lf 11611185293) (lf 11611185293)) (node (lf 6510288983) (lf 1103486373450989606) (lf 6510288983) (lf 6510288983)) (node (lf 3277119) (lf 7674737332057157451802) (lf 3277119) (lf 3277119))) (node (node (lf 12147925139) (lf 1035913683048103964) (lf 12147925139) (lf 12147925139)) (node (lf 8120623157) (lf 13690830906) (lf 8120623157) (lf 8120623157)) (node (lf 13134604253569890156580) (lf 7305586267904576503816) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3252619) (lf 8191291210914331230250) (lf 3252619) (lf 3252619))) (node (node (lf 720662262378037388) (lf 1035920280117755944) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112163408068740) (lf 1117004865827799116) (lf 112163408068740) (lf 112163408068740)) (node (lf 16175194345) (lf 7969660049559096819724) (lf 16175194345) (lf 16175194345)) (lf 94567328940076))) (node (node (node (lf 1597603) (lf 1008922873824018516) (lf 1597603) (lf 1597603)) (node (lf 774711505958748292) (lf 8486322028001467220020) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 62128917192781) (lf 1103496267042521096) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244303) (lf 7231862349700968775702) (lf 3244303) (lf 3244303))) (node (node (lf 81605370723245044590002182) (lf 6641602571436743295004) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174817449) (lf 100062269489206) (lf 16174817449) (lf 16174817449)) (node (lf 12765696388194831515674) (lf 134705745215550) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195211) (lf 7674728328156437577760) (lf 3195211) (lf 3195211))) (node (node (lf 10256632915856606773254) (lf 6715425583125804515368) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575931) (lf 15435874362) (lf 4362575931) (lf 4362575931)) (node (lf 131407143297191) (lf 7231862342004387381256) (lf 131407143297191) (lf 131407143297191)) (node (lf 3383707) (lf 7969885260326791331908) (lf 3383707) (lf 3383707))) (node (node (lf 10805829787) (lf 6715425585324827770924) (lf 10805829787) (lf 10805829787)) (node (lf 5436399625) (lf 1080980466318475348) (lf 5436399625) (lf 5436399625)) (node (lf 679987) (lf 7231844329804901122060) (lf 679987) (lf 679987)) (lf 981883684142137396))) (node (node (node (lf 10000375941) (lf 131950455947350) (lf 10000375941) (lf 10000375941)) (node (lf 1035920284480454790) (lf 8043645206227906461748) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107603027) (lf 1103496267847827476) (lf 6107603027) (lf 6107603027)) (node (lf 3211553) (lf 7305793441184017317910) (lf 3211553) (lf 3211553))) (node (node (lf 5435957257) (lf 9150395794262824747036) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 8265096208204882935862) (lf 12282388627) (lf 12282388627)) (node (lf 123160269373598) (lf 1103512763877933126) (lf 123160269373598) (lf 123160269373598)) (node (lf 3490135) (lf 7674737337554715590692) (lf 3490135) (lf 3490135))) (node (node (lf 14563844233) (lf 8264961092519480180776) (lf 14563844233) (lf 14563844233)) (node (lf 12886466718) (lf 116561118134336) (lf 12886466718) (lf 12886466718)) (node (lf 136355549880488) (lf 7674701293364533772296) (lf 136355549880488) (lf 136355549880488)) (node (lf 774711504212951080) (lf 1044953874362466378) (lf 774711504212951080) (lf 774711504212951080))) (node (node (lf 87046201075363972919820304) (lf 8855256905078282829868) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13893198019) (lf 131948912345174) (lf 13893198019) (lf 13893198019)) (node (lf 958549) (lf 7674737324360576057356) (lf 958549) (lf 958549)) (lf 100064618528822))) (node (node (node (lf 2751602697) (lf 1080987065200279648) (lf 2751602697) (lf 2751602697)) (node (lf 128104447385737) (lf 8486457135990288580660) (lf 128104447385737) (lf 128104447385737)) (node (lf 1098997070630109380) (lf 1103496268653133856) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3522861) (lf 8191327228716233981974) (lf 3522861) (lf 3522861))) (node (node (lf 10134659219) (lf 7822284264148849655836) (lf 10134659219) (lf 10134659219)) (node (lf 4228309015) (lf 1035927976699265078) (lf 4228309015) (lf 4228309015)) (node (lf 123709958062240) (lf 6124949611188743929864) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457381) (lf 7305793449980110340134) (lf 3457381) (lf 3457381))) (node (node (lf 981871590588432522) (lf 105564391079976) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 126456722931776) (lf 15235326147) (lf 15235326147)) (node (lf 15906480301) (lf 1044949471886704648) (lf 15906480301) (lf 15906480301)) (lf 1080956278874701864)) (node (node (lf 8265006124671624773776) (lf 8486367059599694495788) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 130306155323533) (lf 136354072559706) (lf 130306155323533) (lf 130306155323533)) (node (lf 2039929) (lf 6125039689778361270292) (lf 2039929) (lf 2039929)) (lf 9328836666)))) (node (node (node (node (lf 1138821) (lf 1080969472745799744) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 9150620983040286703660) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 666607519896076296) (lf 14966989007) (lf 14966989007)) (node (lf 3178761) (lf 1044953870738587668) (lf 3178761) (lf 3178761))) (node (node (lf 95118293049477) (lf 6346436651858344083484) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 1116991671688265780) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 1103496269055787046) (lf 66526963769429) (lf 66526963769429)) (node (lf 3408193) (lf 8191327230915257237530) (lf 3408193) (lf 3408193))) (node (node (lf 10537312389) (lf 9150620974244193681436) (lf 10537312389) (lf 10537312389)) (node (lf 4362510377) (lf 123151745466426) (lf 4362510377) (lf 4362510377)) (node (lf 13208400242012121219142) (lf 5903651732698609958920) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3449251) (lf 7969876249829001691198) (lf 3449251) (lf 3449251))) (node (node (lf 87971467526284) (lf 119858042454056) (lf 87971467526284) (lf 87971467526284)) (node (lf 1630279) (lf 9150666036628746534988) (lf 1630279) (lf 1630279)) (node (lf 16175177937) (lf 5682272791614206427148) (lf 16175177937) (lf 16175177937)) (lf 1116987274648551468))) (node (node (node (lf 2483101701) (lf 1035944471588290644) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 864790088797077556) (lf 1368103) (lf 1368103)) (node (lf 123709085573325) (lf 1103512759717183496) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227925) (lf 7010510428015306260502) (lf 3227925) (lf 3227925))) (node (node (lf 1695889) (lf 7822194192156302082076) (lf 1695889) (lf 1695889)) (node (lf 131954281644200) (lf 8486367065097252634678) (lf 131954281644200) (lf 131954281644200)) (node (lf 122060489244826) (lf 936856482887630916) (lf 122060489244826) (lf 122060489244826)) (node (lf 3539277) (lf 1044957170078826528) (lf 3539277) (lf 3539277))) (node (node (lf 12282159251) (lf 810740297675210792) (lf 12282159251) (lf 12282159251)) (node (lf 4362575925) (lf 7822338327135587500096) (lf 4362575925) (lf 4362575925)) (node (lf 8781695141208057757862) (lf 1044925282630533128) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 819740903416971292) (lf 8191291225207982391364) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 10671579287) (lf 810742496698466348) (lf 10671579287) (lf 10671579287)) (node (lf 5973254153) (lf 9150621005030519259220) (lf 5973254153) (lf 5973254153)) (node (lf 2007251) (lf 7231862344203410636812) (lf 2007251) (lf 2007251)) (lf 1035926879402246196))) (node (node (node (lf 13221666949) (lf 1106006) (lf 13221666949) (lf 13221666949)) (node (lf 2751782949) (lf 9150449850652492824628) (lf 2751782949) (lf 2751782949)) (node (lf 14295916691) (lf 1103486372377247766) (lf 14295916691) (lf 14295916691)) (node (lf 3309861) (lf 8191237156723686408214) (lf 3309861) (lf 3309861))) (node (node (lf 1187981) (lf 7527091322972686172188) (lf 1187981) (lf 1187981)) (node (lf 3557187605) (lf 116560447045686) (lf 3557187605) (lf 3557187605)) (node (lf 53332690018385) (lf 127557308473424) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490139) (lf 7969930278730879074340) (lf 3490139) (lf 3490139))) (node (node (lf 118757994446996) (lf 864783491727310888) (lf 118757994446996) (lf 118757994446996)) (node (lf 4362592289) (lf 1080969471202082880) (lf 4362592289) (lf 4362592289)) (node (lf 16040878251) (lf 7674728314962298044424) (lf 16040878251) (lf 16040878251)) (node (lf 92368036905000) (lf 8781650092559614853200) (lf 92368036905000) (lf 92368036905000))) (node (node (lf 106113677910173) (lf 954857684640153644) (lf 106113677910173) (lf 106113677910173)) (node (lf 1679437) (lf 1117019159478976598) (lf 1679437) (lf 1679437)) (node (lf 2007221) (lf 1044957168736649228) (lf 2007221) (lf 2007221)) (lf 100064887078966))) (node (node (node (lf 756683911430455428) (lf 15033524320) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90067113590792198824411146) (lf 981883680853770292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1098997070629994644) (lf 134705744969760) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3473717) (lf 6051252716781923729434) (lf 3473717) (lf 3473717))) (node (node (lf 14161207443) (lf 9150449837458353291292) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 9150620988537844842550) (lf 105015642841255) (lf 105015642841255)) (node (lf 1859683) (lf 7969624018563054534664) (lf 1859683) (lf 1859683)) (node (lf 3408231) (lf 7674737338654227218470) (lf 3408231) (lf 3408231))) (node (node (lf 33537319477275) (lf 8855355982071061905448) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161633475) (lf 8486457149184428113996) (lf 14161633475) (lf 14161633475)) (node (lf 13503521126143398363182) (lf 1044957168468213768) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1116985075893731368)) (node (node (lf 2886000675) (lf 112161729380396) (lf 2886000675) (lf 2886000675)) (node (lf 1062963875027697804) (lf 9150621011627589025888) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 136905708437720) (lf 7969714097152671875092) (lf 136905708437720) (lf 136905708437720)) (lf 9060515898)))) (node (node (node (node (lf 1204359) (lf 954875280517398604) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 136350985551916) (lf 99517145063587) (lf 99517145063587)) (node (lf 16040714443) (lf 1103473177297993736) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 6125012669280108625942) (lf 3293449) (lf 3293449))) (node (node (lf 6346382602072256233604) (lf 7084306414808068325404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 126455917625396) (lf 7449468967) (lf 7449468967)) (node (lf 15101272277) (lf 1103490771766001706) (lf 15101272277) (lf 15101272277)) (node (lf 3162439) (lf 7010510433512864399392) (lf 3162439) (lf 3162439))) (node (node (lf 14295408773) (lf 136349911810076) (lf 14295408773) (lf 14295408773)) (node (lf 1405158271735988264) (lf 119853479051322) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 128108608643239) (lf 7969687068957837836296) (lf 128108608643239) (lf 128108608643239)) (node (lf 3219847) (lf 8191246185913173721150) (lf 3219847) (lf 3219847))) (node (node (lf 4228128799) (lf 1080956277062664232) (lf 4228128799) (lf 4228128799)) (node (lf 113263053914246) (lf 116554944135252) (lf 113263053914246) (lf 113263053914246)) (node (lf 1007735) (lf 6051225687487578062860) (lf 1007735) (lf 1007735)) (lf 98965106671668))) (node (node (node (lf 4630618117) (lf 1117009264881107028) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 1008905279020417076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 132506252353681) (lf 738667312957390860) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293463) (lf 8191102048734865047574) (lf 3293463) (lf 3293463))) (node (node (lf 1695879) (lf 810733698726395932) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 7822338321638029361206) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 127556503167044) (lf 1826911) (lf 1826911)) (node (lf 3424597) (lf 1044926384021225508) (lf 3424597) (lf 3424597))) (node (node (lf 10805764245) (lf 8486313014205142695976) (lf 10805764245) (lf 10805764245)) (node (lf 4094074909) (lf 9150503900445091135552) (lf 4094074909) (lf 4094074909)) (node (lf 136905372803303) (lf 7674593206973476683784) (lf 136905372803303) (lf 136905372803303)) (node (lf 954848892238331932) (lf 8781623064364780814404) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 14966579351) (lf 9150395803058917769260) (lf 14966579351) (lf 14966579351)) (node (lf 1477229061658411016) (lf 136353669906516) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 2023603) (lf 7969741114352389636108) (lf 2023603) (lf 2023603)) (lf 12080021511))) (node (node (node (lf 188423) (lf 1117012563684425818) (lf 188423) (lf 188423)) (node (lf 1333088032240467976) (lf 918833286741590068) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 46734814781461) (lf 1103496267982045206) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260711) (lf 7969885235038023893014) (lf 3260711) (lf 3260711))) (node (node (lf 14026940553) (lf 100066027552796) (lf 14026940553) (lf 14026940553)) (node (lf 93091568025196665124454420) (lf 1080963973643943990) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1585320401457315920) (lf 127557845344344) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408225) (lf 1044953871812329508) (lf 3408225) (lf 3408225))) (node (node (lf 1269787) (lf 11274764328) (lf 1269787) (lf 1269787)) (node (lf 12953567392) (lf 1008911876358930496) (lf 12953567392) (lf 12953567392)) (node (lf 130857723052202) (lf 8781532959386884407304) (lf 130857723052202) (lf 130857723052202)) (lf 92368037134376)) (node (node (lf 10805813393) (lf 1116987273641410604) (lf 10805813393) (lf 10805813393)) (node (lf 1495239061920104516) (lf 16643981398) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147447) (lf 1044917586854330388) (lf 8121147447) (lf 8121147447)) (lf 1080963975456096310))) (node (node (node (lf 614411) (lf 136348770959460) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1080962874132316212) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 1103489671851704356) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227961) (lf 7969714100451206758426) (lf 3227961) (lf 3227961))) (node (node (lf 1220629) (lf 9150539909450900865052) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 136351656640566) (lf 135802505322647) (lf 135802505322647)) (node (lf 1892579) (lf 7231790284410349322248) (lf 1892579) (lf 1892579)) (node (lf 3408241) (lf 7969930279830390702118) (lf 3408241) (lf 3408241))) (node (node (lf 33537319477269) (lf 8265096200508301541416) (lf 33537319477269) (lf 33537319477269)) (node (lf 5704884293) (lf 112156897624140) (lf 5704884293) (lf 5704884293)) (node (lf 131957436235982) (lf 6051198665889813790732) (lf 131957436235982) (lf 131957436235982)) (lf 810742500255236140)) (node (node (lf 15235063971) (lf 94564711579692) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 136354475212896) (lf 5436465227) (lf 5436465227)) (node (lf 1007675) (lf 7305658332095684329492) (lf 1007675) (lf 1007675)) (lf 136348770959418))))) (node (node (node (node (node (lf 286725) (lf 954868683447631936) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 8486511174787770613804) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 9150666050922397696102) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 7674728321559367811092) (lf 3195139) (lf 3195139))) (node (node (lf 1155085) (lf 1117019160754192486) (lf 1155085) (lf 1155085)) (node (lf 11611234469) (lf 1008905279289163828) (lf 11611234469) (lf 11611234469)) (node (lf 53332287348821) (lf 134705745002532) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522875) (lf 7969849208440028119066) (lf 3522875) (lf 3522875))) (node (node (lf 10182981046450943836164) (lf 10469687324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989974220062870) (lf 954875276826345530) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 55531981545509) (lf 6272568599774962565128) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359091) (lf 8781623047872106397734) (lf 3359091) (lf 3359091))) (node (node (lf 88521223397517) (lf 116559507521576) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289221) (lf 123158993305676) (lf 117111747289221) (lf 117111747289221)) (node (lf 24696987728) (lf 7305577262904345001996) (lf 24696987728) (lf 24696987728)) (lf 94567060389932))) (node (node (node (lf 1597579) (lf 116557292945492) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 819754093999734836) (lf 99517413499013) (lf 99517413499013)) (node (lf 6510223439) (lf 882780302010253320) (lf 6510223439) (lf 6510223439)) (node (lf 3326221) (lf 7231844335302459260950) (lf 3326221) (lf 3326221))) (node (node (lf 253969) (lf 8855193845887406506012) (lf 253969) (lf 253969)) (node (lf 12953428113) (lf 918834384642457654) (lf 12953428113) (lf 12953428113)) (node (lf 52232909840411) (lf 972881980969123902) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424585) (lf 7231979448788838760480) (lf 3424585) (lf 3424585))) (node (node (lf 117110136283269) (lf 8043555127638289121320) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124558541550665770) (lf 131948912345146) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 131407143526599) (lf 7674566185375712411656) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473789) (lf 1044953873557159998) (lf 3473789) (lf 3473789))) (node (node (lf 4228112407) (lf 9150666016837537234984) (lf 4228112407) (lf 4228112407)) (node (lf 5973270597) (lf 1008922871475208276) (lf 5973270597) (lf 5973270597)) (node (lf 1007667) (lf 6051252709085342334988) (lf 1007667) (lf 1007667)) (lf 954862086377865268))) (node (node (node (lf 10000343173) (lf 123154631229526) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 7527136372163099492404) (lf 127005875314855) (lf 127005875314855)) (node (lf 1080987069898653840) (lf 1103500665357533196) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3440925) (lf 8191210135125922136086) (lf 3440925) (lf 3440925))) (node (node (lf 2214731789) (lf 8264952078723155656732) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 9150503894947532996662) (lf 12148170915) (lf 12148170915)) (node (lf 123710025195679) (lf 972886379418288198) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408215) (lf 7969876235535350530084) (lf 3408215) (lf 3408215))) (node (node (lf 14563860617) (lf 7527091329569755938856) (lf 14563860617) (lf 14563860617)) (node (lf 11732417495893667069982) (lf 8486457142587358347328) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1117024664621465768) (lf 7969759126551875895304) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 1116978478823964700) (lf 1044953874094030918) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 10625612834976808796176) (lf 819749695953223724) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 120410282221763) (lf 1035951066443415638) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007157) (lf 8191210129628363997196) (lf 2007157) (lf 2007157)) (lf 100064886734902))) (node (node (node (lf 1368199) (lf 1035951068658057312) (lf 1368199) (lf 1368199)) (node (lf 128104447402121) (lf 954862082821095476) (lf 128104447402121) (lf 128104447402121)) (node (lf 12544308436063486509076) (lf 1103489671583268896) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195179) (lf 8191291199919214952470) (lf 3195179) (lf 3195179))) (node (node (lf 1543675923) (lf 1116978477548388380) (lf 1543675923) (lf 1543675923)) (node (lf 134152566636692) (lf 8486511180285328752694) (lf 134152566636692) (lf 134152566636692)) (node (lf 123710025113761) (lf 5534653800828964536328) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375461) (lf 7969849215037097885734) (lf 3375461) (lf 3375461))) (node (node (lf 711654513434574986) (lf 864783494143279144) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 1035933474257403968) (lf 13356277955) (lf 13356277955)) (node (lf 1941677) (lf 8781541966586139164680) (lf 1941677) (lf 1941677)) (lf 1035920282332479528)) (node (node (lf 12953329809) (lf 8043645201829859950636) (lf 12953329809) (lf 12953329809)) (node (lf 112713566560397) (lf 126458467762266) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 7969687075554907602964) (lf 16712130743) (lf 16712130743)) (lf 112159514787898)))) (node (node (node (node (lf 548883) (lf 1008911878976176192) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 1116987273641754668) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449862223) (lf 134704670924888) (lf 7449862223) (lf 7449862223)) (node (lf 3482023) (lf 1044943975133790228) (lf 3482023) (lf 3482023))) (node (node (lf 81000834017446539126980612) (lf 16107233392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15906218149) (lf 123157382692916) (lf 15906218149) (lf 15906218149)) (node (lf 66526963769431) (lf 855775196920397862) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309887) (lf 7969885237237047148570) (lf 3309887) (lf 3309887))) (node (node (lf 14295408787) (lf 1080949679992897564) (lf 14295408787) (lf 14295408787)) (node (lf 4362526761) (lf 1080980466318344250) (lf 4362526761) (lf 4362526761)) (node (lf 1603345245796859940) (lf 7674521149379438624776) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3375481) (lf 1044953872214982698) (lf 3375481) (lf 3375481))) (node (node (lf 87971467575444) (lf 1080956277062549544) (lf 87971467575444) (lf 87971467575444)) (node (lf 116561454579844) (lf 13691027532) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175194321) (lf 8191020978444014092300) (lf 16175194321) (lf 16175194321)) (lf 1035922481624170540))) (node (node (node (lf 7158066364012550996100) (lf 1008922874092453972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 810740302977712260) (lf 8855256909476329340980) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7584096337) (lf 1103500665089097736) (lf 7584096337) (lf 7584096337)) (node (lf 3260687) (lf 7305649325995941199894) (lf 3260687) (lf 3260687))) (node (node (lf 1187979) (lf 774704901707366428) (lf 1187979) (lf 1187979)) (node (lf 16174620817) (lf 7527136373262611120182) (lf 16174620817) (lf 16174620817)) (node (lf 122610245066907) (lf 1103490773510832196) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293515) (lf 1044942876427452448) (lf 3293515) (lf 3293515))) (node (node (lf 10256777031044682629126) (lf 7084360464600666636328) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094124085) (lf 1117024657037197370) (lf 4094124085) (lf 4094124085)) (node (lf 135805189808295) (lf 7305649318299359805448) (lf 135805189808295) (lf 135805189808295)) (node (lf 756690508365234204) (lf 1044943978355015748) (lf 756690508365234204) (lf 756690508365234204))) (node (node (lf 10805829783) (lf 7084360466799689891884) (lf 10805829783) (lf 10805829783)) (node (lf 5973270537) (lf 1117009263874310228) (lf 5973270537) (lf 5973270537)) (node (lf 111830139851395718072385586) (lf 7305631306099873546252) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1008905281637974068))) (node (node (node (lf 11074117765) (lf 131950724382806) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981128999046) (lf 8265006135112823734324) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6107619411) (lf 134705744871444) (lf 6107619411) (lf 6107619411)) (node (lf 3244321) (lf 7453367393773962166294) (lf 3244321) (lf 3244321))) (node (node (lf 5436088337) (lf 98966515908636) (lf 5436088337) (lf 5436088337)) (node (lf 819754100241744018) (lf 954863183272247350) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123160269275294) (lf 134705745313866) (lf 123160269275294) (lf 123160269275294)) (node (lf 3359067) (lf 7969885242734605287460) (lf 3359067) (lf 3359067))) (node (node (lf 14563942537) (lf 819747497869492264) (lf 14563942537) (lf 14563942537)) (node (lf 105565935550622) (lf 1008911876090413120) (lf 105565935550622) (lf 105565935550622)) (node (lf 16040960227) (lf 7969849198544423469064) (lf 16040960227) (lf 16040960227)) (node (lf 810740300963545128) (lf 8191327260602071187536) (lf 810740300963545128) (lf 810740300963545128))) (node (node (lf 10625756967207516225552) (lf 9150404810258172526636) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14698537163) (lf 136347495727190) (lf 14698537163) (lf 14698537163)) (node (lf 958517) (lf 8191291194421656813580) (lf 958517) (lf 958517)) (lf 981884783385329718))) (node (node (node (lf 9740061023700435124228) (lf 1117015861950873696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15637749897) (lf 8855392017465150701620) (lf 15637749897) (lf 15637749897)) (node (lf 1098997070630109332) (lf 936836691678330912) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3375413) (lf 1044953870872805398) (lf 3375413) (lf 3375413))) (node (node (lf 10403094675) (lf 864776896133988380) (lf 10403094675) (lf 10403094675)) (node (lf 3691307031) (lf 1080963973644058678) (lf 3691307031) (lf 3691307031)) (node (lf 123709957996704) (lf 7231754255613330292744) (lf 123709957996704) (lf 123709957996704)) (node (lf 3506533) (lf 7674728331454972461094) (lf 3506533) (lf 3506533))) (node (node (lf 1286173) (lf 7822338313941447966760) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 9150666030031676768320) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 8191327221019652587528) (lf 1957999) (lf 1957999)) (lf 1116985074618007559)) (node (node (lf 1335331) (lf 9150449846254446313516) (lf 1335331) (lf 1335331)) (node (lf 130305886822541) (lf 1080987063388242016) (lf 130305886822541) (lf 130305886822541)) (node (lf 1693419988264583256) (lf 7010483405318030360596) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 119856096297018)))) (node (node (node (node (lf 1204357) (lf 1116998270033264704) (lf 1204357) (lf 1204357)) (node (lf 55528357404677) (lf 126455380754476) (lf 55528357404677) (lf 55528357404677)) (node (lf 16040730831) (lf 1103464381204840456) (lf 16040730831) (lf 16040730831)) (node (lf 3211529) (lf 1044957169273520148) (lf 3211529) (lf 3211529))) (node (node (lf 112710479093893) (lf 6641584557038233780252) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 12080414772) (lf 4228243499) (lf 4228243499)) (node (lf 8120901717) (lf 1103500667102363686) (lf 8120901717) (lf 8120901717)) (node (lf 3506497) (lf 1044953871141240858) (lf 3506497) (lf 3506497))) (node (node (lf 12147990677) (lf 126454307012636) (lf 12147990677) (lf 12147990677)) (node (lf 8120705077) (lf 136347495612474) (lf 8120705077) (lf 8120705077)) (node (lf 13208400238163494748198) (lf 6272586614173472079880) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473785) (lf 1044942878440718398) (lf 3473785) (lf 3473785))) (node (node (lf 1302559) (lf 8486511172588747358248) (lf 1302559) (lf 1302559)) (node (lf 6912925767) (lf 131955086458956) (lf 6912925767) (lf 6912925767)) (node (lf 16175145169) (lf 7231799293808627335180) (lf 16175145169) (lf 16175145169)) (lf 11543863340))) (node (node (node (lf 4630585349) (lf 1035944471856726100) (lf 4630585349) (lf 4630585349)) (node (lf 56628540153895) (lf 918833285130829876) (lf 56628540153895) (lf 56628540153895)) (node (lf 132506252353743) (lf 666609718516678668) (lf 132506252353743) (lf 132506252353743)) (node (lf 3162391) (lf 7231871356900223533078) (lf 3162391) (lf 3162391))) (node (node (lf 1302667) (lf 774704904525938716) (lf 1302667) (lf 1302667)) (node (lf 131952939434128) (lf 8855301946572114755638) (lf 131952939434128) (lf 131952939434128)) (node (lf 122060489179290) (lf 1103500669115629636) (lf 122060489179290) (lf 122060489179290)) (node (lf 3342673) (lf 7231871364596804927524) (lf 3342673) (lf 3342673))) (node (node (lf 12282224791) (lf 8043591156435308150824) (lf 12282224791) (lf 12282224791)) (node (lf 4362575917) (lf 918839882871832640) (lf 4362575917) (lf 4362575917)) (node (lf 9076843046387410583718) (lf 7010510420318724866056) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 85771235573788) (lf 1044949475913236548) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 12819095707) (lf 8043591158634331406380) (lf 12819095707) (lf 12819095707)) (node (lf 5973352457) (lf 126458065109076) (lf 5973352457) (lf 5973352457)) (node (lf 2007219) (lf 1044925282898968588) (lf 2007219) (lf 2007219)) (lf 1080962875676033076))) (node (node (node (lf 13221798021) (lf 1138774) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 105565196386356) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569923) (lf 855766400827375638) (lf 14698569923) (lf 14698569923)) (node (lf 3162407) (lf 1044942875756363798) (lf 3162407) (lf 3162407))) (node (node (lf 14026940557) (lf 819740899860201500) (lf 14026940557) (lf 14026940557)) (node (lf 4094074917) (lf 1008906378532274230) (lf 4094074917) (lf 4094074917)) (node (lf 53332690018337) (lf 1103512764549021776) (lf 53332690018337) (lf 53332690018337)) (node (lf 3539291) (lf 8191291207615796346916) (lf 3539291) (lf 3539291))) (node (node (lf 118757323341960) (lf 1008898681950650408) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362575905) (lf 1116998268757917760) (lf 4362575905) (lf 4362575905)) (node (lf 16040681643) (lf 7969876220142187741192) (lf 16040681643) (lf 16040681643)) (node (lf 92368305340456) (lf 1044957173836922968) (lf 92368305340456) (lf 92368305340456))) (node (node (lf 12953329823) (lf 981879282807029804) (lf 12953329823) (lf 12953329823)) (node (lf 44535388921869) (lf 15435874390) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 6124994653782087483412) (lf 2023543) (lf 2023543)) (lf 1035927978913873974))) (node (node (node (lf 106507) (lf 126452897726564) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 1008905279020646452) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 52232775721031) (lf 1103473179177041956) (lf 52232775721031) (lf 52232775721031)) (node (lf 3522869) (lf 6125039693076896153626) (lf 3522869) (lf 3522869))) (node (node (lf 12013756563) (lf 105563585773596) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 126456051843126) (lf 105015642841239) (lf 105015642841239)) (node (lf 6913040483) (lf 8190984947447971807240) (lf 6913040483) (lf 6913040483)) (node (lf 3457383) (lf 7969885243834116915238) (lf 3457383) (lf 3457383))) (node (node (lf 15944730714125) (lf 9150503887250951602216) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 8855392030659290234956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175194343) (lf 5534689831825006821388) (lf 16175194343) (lf 16175194343)) (lf 11275395112)) (node (node (lf 11208532131) (lf 8486457131592242069548) (lf 11208532131) (lf 11208532131)) (node (lf 1062962225558880396) (lf 126458870415456) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1121531563521933528) (lf 1044923084412551188) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 9328951354)))) (node (node (node (node (lf 1335431) (lf 981896878281670732) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 819754092120686644) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966972615) (lf 1103475376321282056) (lf 14966972615) (lf 14966972615)) (node (lf 3178765) (lf 7010456384819777716246) (lf 3178765) (lf 3178765))) (node (node (lf 7526974222789667537028) (lf 756690505076899868) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 9150666023434607001652) (lf 7449600047) (lf 7449600047)) (node (lf 16711885013) (lf 1103500667370799146) (lf 16711885013) (lf 16711885013)) (node (lf 3211591) (lf 7231871362397781671968) (lf 3211591) (lf 3211591))) (node (node (lf 14295670933) (lf 6641602578033813061672) (lf 14295670933) (lf 14295670933)) (node (lf 1405189058061565992) (lf 1117012562409111610) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 131407277777095) (lf 8191047997842755108872) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375485) (lf 1044943977952362558) (lf 3375485) (lf 3375485))) (node (node (lf 6375612447) (lf 1116985074618499112) (lf 6375612447) (lf 6375612447)) (node (lf 126457193447558) (lf 1117009263874195540) (lf 126457193447558) (lf 126457193447558)) (node (lf 974947) (lf 6125012663782550487052) (lf 974947) (lf 974947)) (lf 98965375107124))) (node (node (node (lf 2483200005) (lf 1117009265149542484) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 98962757861428) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1080987069898670284) (lf 855760903269236748) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3326231) (lf 1044926383081701398) (lf 3326231) (lf 3326231))) (node (node (lf 1695903) (lf 7084360458003596869660) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 918834385313693750) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 1103496271203270726) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473749) (lf 7231979450987862016036) (lf 3473749) (lf 3473749))) (node (node (lf 10134659209) (lf 8855247895680004816936) (lf 10134659209) (lf 10134659209)) (node (lf 4094009373) (lf 112163071557696) (lf 4094009373) (lf 4094009373)) (node (lf 132506789404841) (lf 7969741112153366380552) (lf 132506789404841) (lf 132506789404841)) (node (lf 85770967367708) (lf 7969930297422576746566) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 14966841503) (lf 98967589650476) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 1080983764853276758) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 8191102043237306908684) (lf 1859795) (lf 1859795)) (lf 12080701492))) (node (node (node (lf 319495) (lf 14630838362) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 8486421107193269551156) (lf 11342766245) (lf 11342766245)) (node (lf 12544308436063486623812) (lf 134705744887830) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3309863) (lf 8191246163922941165590) (lf 3309863) (lf 3309863))) (node (node (lf 1319057) (lf 864776894657544220) (lf 1319057) (lf 1319057)) (node (lf 99517816152213) (lf 1116992771199778870) (lf 99517816152213) (lf 99517816152213)) (node (lf 1585320401457315872) (lf 1103512765085892696) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440993) (lf 1044957170347261988) (lf 3440993) (lf 3440993))) (node (node (lf 50031738724379) (lf 7527136365566029725736) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 8486511185782886891584) (lf 1597507) (lf 1597507)) (node (lf 129757540335786) (lf 7674737322161552801800) (lf 129757540335786) (lf 129757540335786)) (lf 92368305569832)) (node (node (lf 12953329821) (lf 11543199788) (lf 12953329821) (lf 12953329821)) (node (lf 1495239061920055308) (lf 123159932829786) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7986798679) (lf 6051225691885624573972) (lf 7986798679) (lf 7986798679)) (lf 1116992772475125814))) (node (node (node (lf 1155211) (lf 1106020) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 1116991671688151092) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 1103490771363348516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277113) (lf 7969741122048971030554) (lf 3277113) (lf 3277113))) (node (node (lf 46731190509587) (lf 116558702215196) (lf 46731190509587) (lf 46731190509587)) (node (lf 855784546461073558) (lf 954868679756480570) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15504007363) (lf 7305577260705321746440) (lf 15504007363) (lf 15504007363)) (node (lf 3441009) (lf 8191291208715307974694) (lf 3441009) (lf 3441009))) (node (node (lf 33537050976269) (lf 954855486690852904) (lf 33537050976269) (lf 33537050976269)) (node (lf 6778626117) (lf 1117004865827684428) (lf 6778626117) (lf 6778626117)) (node (lf 1974385) (lf 6124985642184786214924) (lf 1974385) (lf 1974385)) (lf 94567328596012)) (node (node (lf 11476983971) (lf 1116987273641639980) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 1117019159478976612) (lf 5436465223) (lf 5436465223)) (node (lf 1007677) (lf 1044926382947483668) (lf 1007677) (lf 1007677)) (lf 1105978))))) (node (node (node (node (node (lf 155659) (lf 105562176667712) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 9150593961442522431532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 131956831289446) (lf 7449731147) (lf 7449731147)) (node (lf 3260675) (lf 7969876226739257507860) (lf 3260675) (lf 3260675))) (node (node (lf 42334217805837) (lf 15436144742) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234445) (lf 8486511179185817124916) (lf 11611234445) (lf 11611234445)) (node (lf 5973401685) (lf 127554355683364) (lf 5973401685) (lf 5973401685)) (node (lf 3162431) (lf 8191210137324945391642) (lf 3162431) (lf 3162431))) (node (node (lf 10182981059645553156100) (lf 9150593952646429409308) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4362526773) (lf 112156897542202) (lf 4362526773) (lf 4362526773)) (node (lf 1603345245797105732) (lf 7010438362724686807048) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3391859) (lf 7231979454286396899370) (lf 3391859) (lf 3391859))) (node (node (lf 86322065875085) (lf 1008898681950879784) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561924366530) (lf 1035940071327170636) (lf 116561924366530) (lf 116561924366530)) (node (lf 16175194349) (lf 7453151215494289850380) (lf 16175194349) (lf 16175194349)) (lf 981879286095626284))) (node (node (node (lf 1335443) (lf 116557561380948) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 8264961099116549947444) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6510223437) (lf 1103490769484300296) (lf 6510223437) (lf 6510223437)) (node (lf 3162383) (lf 7305631311597431685142) (lf 3162383) (lf 3162383))) (node (node (lf 385041) (lf 9150341751067296202780) (lf 385041) (lf 385041)) (node (lf 16174817453) (lf 100061329965110) (lf 16174817453) (lf 16174817453)) (node (lf 12765696389844703002698) (lf 1103500668712976446) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3457353) (lf 7969849211738563002400) (lf 3457353) (lf 3457353))) (node (node (lf 7822230220957683957892) (lf 9150359772062875484200) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558541550665754) (lf 136347495727162) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 127008828350631) (lf 7969714090555602108424) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506557) (lf 1044957172092092478) (lf 3506557) (lf 3506557))) (node (node (lf 6375596055) (lf 131952670539816) (lf 6375596055) (lf 6375596055)) (node (lf 4765294601) (lf 9150593983432754987092) (lf 4765294601) (lf 4765294601)) (node (lf 811091) (lf 6125039685380314759180) (lf 811091) (lf 811091)) (lf 98965106901044))) (node (node (node (lf 11074084997) (lf 9060515926) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 7822284277342989189172) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728595) (lf 134705744805900) (lf 1728595) (lf 1728595)) (node (lf 3522845) (lf 1044939577221431318) (lf 3522845) (lf 3522845))) (node (node (lf 5435957261) (lf 810733701544968220) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 112162400469046) (lf 12148170899) (lf 12148170899)) (node (lf 123160269373646) (lf 134705745281094) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424599) (lf 8191237164420267802660) (lf 3424599) (lf 3424599))) (node (node (lf 10805747849) (lf 7822239234749645635624) (lf 10805747849) (lf 10805747849)) (node (lf 106115691372703) (lf 8855392024062220468288) (lf 106115691372703) (lf 106115691372703)) (node (lf 131957033582760) (lf 7231979435594699227144) (lf 131957033582760) (lf 131957033582760)) (node (lf 10470088732) (lf 8781623065464292442182) (lf 10470088732) (lf 10470088732))) (node (node (lf 10625756950164884652048) (lf 8264961094718503436332) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13758980291) (lf 1117015860944044118) (lf 13758980291) (lf 13758980291)) (node (lf 991349) (lf 7674728317161321299980) (lf 991349) (lf 991349)) (lf 864791193073483830))) (node (node (node (lf 1630343) (lf 1035951068926492768) (lf 1630343) (lf 1630343)) (node (lf 11342749833) (lf 8265096207105371308084) (lf 11342749833) (lf 11342749833)) (node (lf 119311307530437) (lf 882793496149786656) (lf 119311307530437) (lf 119311307530437)) (node (lf 3391789) (lf 1044949472826228758) (lf 3391789) (lf 3391789))) (node (node (lf 1812111379) (lf 10469457948) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 9150593966940080570422) (lf 1499191) (lf 1499191)) (node (lf 123709622460577) (lf 5903588682303826657288) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391845) (lf 8191210143922015158310) (lf 3391845) (lf 3391845))) (node (node (lf 8043492070650799079562) (lf 8486367057400671240232) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 12885721152) (lf 13624713411) (lf 13624713411)) (node (lf 16175177933) (lf 7969930263337716285448) (lf 16175177933) (lf 16175177933)) (lf 1035920282600914984)) (node (node (lf 15100813457) (lf 8265006130714777223212) (lf 15100813457) (lf 15100813457)) (node (lf 130306155323589) (lf 9150666044325327929434) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781943) (lf 1044919785877618708) (lf 16577781943) (lf 16577781943)) (lf 116557292929082)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176782400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 11543543852) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448523) (lf 1103458883646619656) (lf 14027448523) (lf 14027448523)) (node (lf 3514795) (lf 1044949472692011028) (lf 3514795) (lf 3514795))) (node (node (lf 95118293082253) (lf 16644104312) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906218125) (lf 1035926877187637300) (lf 15906218125) (lf 15906218125)) (node (lf 8120901719) (lf 1103489671985922086) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 8191246166121964421146) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626131) (lf 1116978477548732444) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705079) (lf 1117009263874179130) (lf 8120705079) (lf 8120705079)) (node (lf 1892455) (lf 7969669054559328321544) (lf 1892455) (lf 1892455)) (node (lf 3408249) (lf 7305793463174249873470) (lf 3408249) (lf 3408249))) (node (node (lf 87971467575436) (lf 1116985074618384424) (lf 87971467575436) (lf 87971467575436)) (node (lf 954875284410613892) (lf 9150621000632472748108) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507057856721) (lf 1044916486805815308) (lf 132507057856721) (lf 132507057856721)) (lf 1080958477629521964))) (node (node (node (lf 872488965) (lf 116557293060180) (lf 872488965) (lf 872488965)) (node (lf 810742502000967812) (lf 9150404814656219037748) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6510223377) (lf 1103503963624030216) (lf 6510223377) (lf 6510223377)) (node (lf 3293455) (lf 8191093041535610290198) (lf 3293455) (lf 3293455))) (node (node (lf 1187975) (lf 7084324429206577840156) (lf 1187975) (lf 1187975)) (node (lf 16174817425) (lf 864791189785149494) (lf 16174817425) (lf 16174817425)) (node (lf 120410684874907) (lf 891820486613844036) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457357) (lf 1044949473497317408) (lf 3457357) (lf 3457357))) (node (node (lf 10256777044238822162438) (lf 7527082322370501181480) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094124077) (lf 16107044922) (lf 4094124077) (lf 4094124077)) (node (lf 9076870068535266394310) (lf 7674584199774221926408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 774704907143184412) (lf 8781541999571487998020) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 12819112095) (lf 7527082324569524437036) (lf 12819112095) (lf 12819112095)) (node (lf 5973352517) (lf 14227898452) (lf 5973352517) (lf 5973352517)) (node (lf 2023669) (lf 7674566187574735667212) (lf 2023669) (lf 2023669)) (lf 1008905281906409524))) (node (node (node (lf 13221601413) (lf 136348502523990) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 8486367063997741006900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698586323) (lf 1103472078725873686) (lf 14698586323) (lf 14698586323)) (node (lf 3277089) (lf 7674728322658879438870) (lf 3277089) (lf 3277089))) (node (node (lf 9731940489) (lf 819740897981153308) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 8486457137089800208438) (lf 1482805) (lf 1482805)) (node (lf 122610177917086) (lf 1103500669920936016) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391835) (lf 1044943976207532068) (lf 3391835) (lf 3391835))) (node (node (lf 87970997764232) (lf 9150404808059149271080) (lf 87970997764232) (lf 87970997764232)) (node (lf 12819284126) (lf 105559827857472) (lf 12819284126) (lf 12819284126)) (node (lf 16040960203) (lf 1044939576281907208) (lf 16040960203) (lf 16040960203)) (node (lf 810740301231980584) (lf 1044953874765119568) (lf 810740301231980584) (lf 810740301231980584))) (node (node (lf 10625756967207516209168) (lf 100067101294636) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14698504387) (lf 819286) (lf 14698504387) (lf 14698504387)) (node (lf 2040053) (lf 1044949472155140108) (lf 2040053) (lf 2040053)) (lf 1008906381149601846))) (node (node (node (lf 11342520453) (lf 1117015862219309152) (lf 11342520453) (lf 11342520453)) (node (lf 1044928033423917192) (lf 9150539922645040398388) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9002984002601856041108) (lf 1103500666699710496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3391797) (lf 8781623039076013375510) (lf 3391797) (lf 3391797))) (node (node (lf 10403111059) (lf 864776897073512476) (lf 10403111059) (lf 10403111059)) (node (lf 7986405415) (lf 1116992771199893558) (lf 7986405415) (lf 7986405415)) (node (lf 1013431976446263456) (lf 7305541231908302716936) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3539301) (lf 7969876236634862157862) (lf 3539301) (lf 3539301))) (node (node (lf 18143888236565) (lf 8265060171711282511912) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 131954281152576) (lf 14161600707) (lf 14161600707)) (node (lf 1648379043718676558) (lf 1044953869933281288) (lf 1648379043718676558) (lf 1648379043718676558)) (lf 1116985075625295912)) (node (node (lf 2617548835) (lf 105564659515436) (lf 2617548835) (lf 2617548835)) (node (lf 1062963875027697860) (lf 1117015860944076896) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905775456473) (lf 7231844334202947633172) (lf 136905775456473) (lf 136905775456473)) (lf 123154362794042)))) (node (node (node (node (lf 1335429) (lf 12886007872) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 9150666019036560490540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893198023) (lf 1103466580228128776) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 1071984264596013076) (lf 3227913) (lf 3227913))) (node (node (lf 112711552835717) (lf 6715371533333206204444) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 8855473082258443518004) (lf 7449468971) (lf 7449468971)) (node (lf 8120967257) (lf 134705745018918) (lf 8120967257) (lf 8120967257)) (node (lf 3522881) (lf 7674584212968361459744) (lf 3522881) (lf 3522881))) (node (node (lf 14295474325) (lf 9150666010240467468316) (lf 14295474325) (lf 14295474325)) (node (lf 8120606761) (lf 704570) (lf 8120606761) (lf 8120606761)) (node (lf 13208400242012120989734) (lf 7305604282303086018568) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3506553) (lf 7674737351848366751806) (lf 3506553) (lf 3506553))) (node (node (lf 2214846491) (lf 9150593959243499175976) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 136353133035596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1085498367919587536) (lf 8191029985643268849676) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 819754097288069172))) (node (node (node (lf 1409392645) (lf 1080980467862077524) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 954862082686664756) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 132506252353741) (lf 1103463281961631756) (lf 132506252353741) (lf 132506252353741)) (node (lf 3227927) (lf 7305658333195195957270) (lf 3227927) (lf 3227927))) (node (node (lf 1695883) (lf 8486276978811053899804) (lf 1695883) (lf 1695883)) (node (lf 131954281644176) (lf 9150449851752004452406) (lf 131954281644176) (lf 131954281644176)) (node (lf 120410617757850) (lf 972885279906660420) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375445) (lf 7305658340891777351716) (lf 3375445) (lf 3375445))) (node (node (lf 100615985488019) (lf 8264952085320225423400) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 918839883811356736) (lf 4362575901) (lf 4362575901)) (node (lf 9076870068535266164902) (lf 7231871349203642138632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 918820095219302428) (lf 8191327254005001420868) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 14966579355) (lf 810742497637990444) (lf 14966579355) (lf 14966579355)) (node (lf 1477229061658427460) (lf 9150666041026793046100) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 2023651) (lf 7010510422517748121612) (lf 2023651) (lf 2023651)) (lf 1080962875944468532))) (node (node (node (lf 7231862348606289805445) (lf 1008926172627337306) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751782921) (lf 7822338320538517733428) (lf 2751782921) (lf 2751782921)) (node (lf 14698569875) (lf 882787998591647766) (lf 14698569875) (lf 14698569875)) (node (lf 3211559) (lf 8781532967083465801750) (lf 3211559) (lf 3211559))) (node (node (lf 10805715081) (lf 819740900799725596) (lf 10805715081) (lf 10805715081)) (node (lf 4094074901) (lf 100062269718582) (lf 4094074901) (lf 4094074901)) (node (lf 53332689952801) (lf 1103503968992739416) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 1044949473765752868) (lf 3318163) (lf 3318163))) (node (node (lf 118757994446984) (lf 92365688094760) (lf 118757994446984) (lf 118757994446984)) (node (lf 1441187619047702560) (lf 12885606464) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 130857723248842) (lf 8191237149027105013768) (lf 130857723248842) (lf 130857723248842)) (node (lf 954855489039663144) (lf 1071984269159415896) (lf 954855489039663144) (lf 954855489039663144))) (node (node (lf 15100813471) (lf 1008900880973905964) (lf 15100813471) (lf 15100813471)) (node (lf 42336231399437) (lf 1117024657037197398) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 7010438369321756573716) (lf 8121147495) (lf 8121147495)) (lf 1035927979182309430))) (node (node (node (lf 221195) (lf 131950455947364) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 98962758090804) (lf 11611234467) (lf 11611234467)) (node (lf 52232775720983) (lf 1103475378200330276) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178809) (lf 7010483408616565243930) (lf 3178809) (lf 3178809))) (node (node (lf 14161240211) (lf 9150503880653881835548) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 9150666024534118629430) (lf 100617327796375) (lf 100617327796375)) (node (lf 6778806339) (lf 1044912088490803208) (lf 6778806339) (lf 6778806339)) (node (lf 3285391) (lf 8191246172719034187814) (lf 3285391) (lf 3285391))) (node (node (lf 33537051025429) (lf 112161460944936) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 9150539935839179931724) (lf 1613893) (lf 1613893)) (node (lf 16175194319) (lf 5682263784414951669772) (lf 16175194319) (lf 16175194319)) (lf 11274616843)) (node (node (lf 11476967587) (lf 9150539918246993887276) (lf 11476967587) (lf 11476967587)) (node (lf 1062963875027648652) (lf 9150666047623862812768) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136905574121688) (lf 1044925283435839508) (lf 136905574121688) (lf 136905574121688)) (lf 131950724382778)))) (node (node (node (node (lf 1597575) (lf 1008918476045942860) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 7084369478396991160372) (lf 99517413531813) (lf 99517413531813)) (node (lf 16040714439) (lf 855758703843328008) (lf 16040714439) (lf 16040714439)) (node (lf 3195149) (lf 8191048005539336503318) (lf 3195149) (lf 3195149))) (node (node (lf 7527046280383705464964) (lf 8264898035527627112476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953428137) (lf 131953475846196) (lf 12953428137) (lf 12953428137)) (node (lf 16711950553) (lf 134705745051690) (lf 16711950553) (lf 16711950553)) (node (lf 3260743) (lf 7453232291282698944544) (lf 3260743) (lf 3260743))) (node (node (lf 99516339626117) (lf 6715389554328785485864) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405189058732671016) (lf 14630469690) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 131407277777063) (lf 6125039683181291503624) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391869) (lf 7969930293024530235454) (lf 3391869) (lf 3391869))) (node (node (lf 2080595991) (lf 11275108392) (lf 2080595991) (lf 2080595991)) (node (lf 126457663250566) (lf 14227783764) (lf 126457663250566) (lf 126457663250566)) (node (lf 974931) (lf 7010456379322219577356) (lf 974931) (lf 974931)) (lf 864790093561856052))) (node (node (node (lf 4630683653) (lf 14228185172) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1080962874132086836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1008921229322190992) (lf 1103489670241091596) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162395) (lf 8191120063133374562326) (lf 3162395) (lf 3162395))) (node (node (lf 927828394321723526) (lf 7527082315773431414812) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3959857203) (lf 8265060179407863906358) (lf 3959857203) (lf 3959857203)) (node (lf 53332690001999) (lf 936857582399258694) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490133) (lf 7969849213937586257956) (lf 3490133) (lf 3490133))) (node (node (lf 14563860629) (lf 9150395800859894513704) (lf 14563860629) (lf 14563860629)) (node (lf 1564735) (lf 954868679890862144) (lf 1564735) (lf 1564735)) (node (lf 136904835915945) (lf 8191102041038283653128) (lf 136904835915945) (lf 136904835915945)) (node (lf 1008892087766876188) (lf 8191291226307494019142) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 1318945) (lf 819749694074175532) (lf 1318945) (lf 1318945)) (node (lf 12175202411205714526218) (lf 1117012562409111638) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1859763) (lf 1044926382410612748) (lf 1859763) (lf 1859763)) (lf 12080021515))) (node (node (node (lf 581639) (lf 14630871130) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 8855355988668131672116) (lf 128104447402149) (lf 128104447402149)) (node (lf 12544308436063486623764) (lf 765696606900404250) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326247) (lf 1044943975268007958) (lf 3326247) (lf 3326247))) (node (node (lf 14027071633) (lf 954848888547131420) (lf 14027071633) (lf 14027071633)) (node (lf 134152566751396) (lf 12214517814) (lf 134152566751396) (lf 134152566751396)) (node (lf 1585320401054597152) (lf 134705745477726) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473761) (lf 1044928583178731558) (lf 3473761) (lf 3473761))) (node (node (lf 85232590831888008332066826) (lf 7822284270745919422504) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 8855446067257749012544) (lf 4765294659) (lf 4765294659)) (node (lf 130857051963562) (lf 7969885227341442498568) (lf 130857051963562) (lf 130857051963562)) (lf 1008898684568207400)) (node (node (lf 15100813469) (lf 7527136367765052981292) (lf 15100813469) (lf 15100813469)) (node (lf 114912724082885) (lf 1080983764853358682) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798647) (lf 6125012668180596998164) (lf 7986798647) (lf 7986798647)) (lf 12214919222))) (node (node (node (lf 1269899) (lf 1138788) (lf 1269899) (lf 1269899)) (node (lf 1351112876580225060) (lf 12080300084) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 103367511432038939215151126) (lf 1103492970386636836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3359035) (lf 8191102050933888303130) (lf 3359035) (lf 3359035))) (node (node (lf 46732801122323) (lf 1008892084881113116) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989974220161190) (lf 1080969471201902650) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15504007331) (lf 1044916486537379848) (lf 15504007331) (lf 15504007331)) (node (lf 3457393) (lf 1044949473899970598) (lf 3457393) (lf 3457393))) (node (node (lf 10478020867438799962132) (lf 8486457129393218813992) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 6778691653) (lf 13690912844) (lf 6778691653) (lf 6778691653)) (node (lf 202317723713616) (lf 6272559594774731063308) (lf 202317723713616) (lf 202317723713616)) (lf 918828891312324652)) (node (node (lf 12013854883) (lf 11543429164) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 15435874404) (lf 6376005711) (lf 6376005711)) (node (lf 208915397509180) (lf 1044928581970771988) (lf 208915397509180) (lf 208915397509180)) (lf 475147))))) (node (node (node (node (node (lf 548875) (lf 105562445103168) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 136354877866086) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 1044942875622146068) (lf 3318163) (lf 3318163))) (node (node (lf 80999653353768227677749252) (lf 1117024658043895920) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15906218155) (lf 8855446060660679245876) (lf 15906218155) (lf 15906218155)) (node (lf 66526426882133) (lf 1103512761596231716) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244351) (lf 1044942876024799258) (lf 3244351) (lf 3244351))) (node (node (lf 10537312403) (lf 123155772080156) (lf 10537312403) (lf 10537312403)) (node (lf 3691421737) (lf 1117004865827602490) (lf 3691421737) (lf 3691421737)) (node (lf 1603345245797105700) (lf 7231799291609604079624) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3506547) (lf 7969849217236121141290) (lf 3506547) (lf 3506547))) (node (node (lf 88521223348365) (lf 92365688324136) (lf 88521223348365) (lf 88521223348365)) (node (lf 954875284410613892) (lf 1080976068271964236) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192074449) (lf 7674512144379207122956) (lf 132507192074449) (lf 132507192074449)) (lf 1008900883859898412))) (node (node (node (lf 1597587) (lf 981901276328181844) (lf 1597587) (lf 1597587)) (node (lf 810742502202319010) (lf 819754094939258932) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7583965261) (lf 1103492968507588616) (lf 7583965261) (lf 7583965261)) (node (lf 3211535) (lf 1044923084546768918) (lf 3211535) (lf 3211535))) (node (node (lf 385055) (lf 92369446043676) (lf 385055) (lf 385055)) (node (lf 12953395345) (lf 1008906378532044854) (lf 12953395345) (lf 12953395345)) (node (lf 12765696389844703002650) (lf 972881981371777086) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3490121) (lf 7305793446681575456800) (lf 3490121) (lf 3490121))) (node (node (lf 1237015) (lf 94569274638376) (lf 1237015) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 819258) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135805726941383) (lf 1044923083607244808) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539325) (lf 7674737355146901635140) (lf 3539325) (lf 3539325))) (node (node (lf 6375858207) (lf 136350717116456) (lf 6375858207) (lf 6375858207)) (node (lf 5973352519) (lf 123159530176596) (lf 5973352519) (lf 5973352519)) (node (lf 811059) (lf 7010483400919983849484) (lf 811059) (lf 811059)) (lf 98965375336500))) (node (node (node (lf 13221568645) (lf 126452897726550) (lf 13221568645) (lf 13221568645)) (node (lf 819747502366670982) (lf 864790090273521716) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5839167571) (lf 1103490770289606676) (lf 5839167571) (lf 5839167571)) (node (lf 3178785) (lf 8781505945485701529622) (lf 3178785) (lf 3178785))) (node (node (lf 2214731785) (lf 8486313007608072929308) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 954863182332723254) (lf 12282388643) (lf 12282388643)) (node (lf 1008928926708908190) (lf 127556637384774) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473751) (lf 1044942876695887908) (lf 3473751) (lf 3473751))) (node (node (lf 14563942549) (lf 819747496929968168) (lf 14563942549) (lf 14563942549)) (node (lf 12886466742) (lf 9150539929242110165056) (lf 12886466742) (lf 12886466742)) (node (lf 136355080093864) (lf 7305766411889671651336) (lf 136355080093864) (lf 136355080093864)) (node (lf 10470121500) (lf 1044957172628963398) (lf 10470121500) (lf 10470121500))) (node (node (lf 10625756967207516225564) (lf 819749696892747820) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14698520779) (lf 15033172054) (lf 14698520779) (lf 14698520779)) (node (lf 958565) (lf 1044942875085275148) (lf 958565) (lf 958565)) (lf 954863185621057590))) (node (node (node (lf 1122313) (lf 1080987064931844192) (lf 1122313) (lf 1122313)) (node (lf 15637749925) (lf 954862083760619572) (lf 15637749925) (lf 15637749925)) (node (lf 117112149942421) (lf 1103490771094913056) (lf 117112149942421) (lf 117112149942421)) (node (lf 3457325) (lf 8781587010278994346006) (lf 3457325) (lf 3457325))) (node (node (lf 1812127763) (lf 7527136358968959959068) (lf 1812127763) (lf 1812127763)) (node (lf 4228309031) (lf 123157516910646) (lf 4228309031) (lf 4228309031)) (node (lf 123709958062288) (lf 6051162634893771505672) (lf 123709958062288) (lf 123709958062288)) (node (lf 3424613) (lf 1044939578295173158) (lf 3424613) (lf 3424613))) (node (node (lf 981870491076804746) (lf 9150449844055423057960) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161584323) (lf 9150620994035402981440) (lf 14161584323) (lf 14161584323)) (node (lf 16175177901) (lf 8191291192222633558024) (lf 16175177901) (lf 16175177901)) (lf 1080956278606266408)) (node (node (lf 15101075617) (lf 864785693166534700) (lf 15101075617) (lf 15101075617)) (node (lf 114912724033677) (lf 131956025983066) (lf 114912724033677) (lf 114912724033677)) (node (lf 136356019617974) (lf 6051252713483388846100) (lf 136356019617974) (lf 136356019617974)) (lf 116557561364538)))) (node (node (node (node (lf 1106053) (lf 1035933476472012864) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 8855473077860397006892) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027448519) (lf 1103463281693196296) (lf 14027448519) (lf 14027448519)) (node (lf 3383707) (lf 8191327227616722354196) (lf 3383707) (lf 3383707))) (node (node (lf 112710479126669) (lf 16644137080) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 1080962874132430900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510288981) (lf 1103490771497566246) (lf 6510288981) (lf 6510288981)) (node (lf 3375425) (lf 1044949473094664218) (lf 3375425) (lf 3375425))) (node (node (lf 117110136283283) (lf 10469802012) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120623145) (lf 14227767354) (lf 8120623145) (lf 8120623145)) (node (lf 61029808136231) (lf 8191029983444245594120) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424633) (lf 7674728344649111994430) (lf 3424633) (lf 3424633))) (node (node (lf 86321998758028) (lf 11274993704) (lf 86321998758028) (lf 86321998758028)) (node (lf 116561924366468) (lf 126457528238156) (lf 116561924366468) (lf 116561924366468)) (node (lf 16175177961) (lf 8781316788803793485836) (lf 16175177961) (lf 16175177961)) (lf 1080958477897957420))) (node (node (node (lf 1409359877) (lf 116557561495636) (lf 1409359877) (lf 1409359877)) (node (lf 810742502202318980) (lf 100067638165556) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 101553901350691461298487312) (lf 134705744773128) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195157) (lf 1044925283570057238) (lf 3195157) (lf 3195157))) (node (node (lf 1302673) (lf 7527046286976412385308) (lf 1302673) (lf 1302673)) (node (lf 105564660367504) (lf 8265006136212335362102) (lf 105564660367504) (lf 105564660367504)) (node (lf 122060489244874) (lf 1103496271069052996) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490125) (lf 1044953871543894048) (lf 3490125) (lf 3490125))) (node (node (lf 10256777044239291965446) (lf 7822230227550390878248) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094124061) (lf 16643981370) (lf 4094124061) (lf 4094124061)) (node (lf 9076870068535266394278) (lf 7969732104954111623176) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 810733704162213916) (lf 7969930296323065118788) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 14966595743) (lf 7822230229749414133804) (lf 14966595743) (lf 14966595743)) (node (lf 5436383241) (lf 8855473099850629562452) (lf 5436383241) (lf 5436383241)) (node (lf 2007267) (lf 7969714092754625363980) (lf 2007267) (lf 2007267)) (lf 98965107015732))) (node (node (node (lf 11074183301) (lf 136348770959446) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 8855301945472603127860) (lf 1384489) (lf 1384489)) (node (lf 14295916739) (lf 1103473178237517846) (lf 14295916739) (lf 14295916739)) (node (lf 3195173) (lf 7969876227838769135638) (lf 3195173) (lf 3195173))) (node (node (lf 10805715085) (lf 7084369465202851627036) (lf 10805715085) (lf 10805715085)) (node (lf 3557187621) (lf 9150539923744552026166) (lf 3557187621) (lf 3557187621)) (node (lf 1843297) (lf 134705745363024) (lf 1843297) (lf 1843297)) (node (lf 3440987) (lf 1044946175230820388) (lf 3440987) (lf 3440987))) (node (node (lf 972865490509791368) (lf 100066832859176) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1581121) (lf 1035933474257289280) (lf 1581121) (lf 1581121)) (node (lf 15906660555) (lf 7305793433487435923464) (lf 15906660555) (lf 15906660555)) (node (lf 819747500218302504) (lf 1044957173300052048) (lf 819747500218302504) (lf 819747500218302504))) (node (node (lf 10805829789) (lf 864785690750566444) (lf 10805829789) (lf 10805829789)) (node (lf 8043708269824413548682) (lf 1080990361923141718) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007253) (lf 1044953870201716748) (lf 2007253) (lf 2007253)) (lf 100064618643510))) (node (node (node (lf 11342585993) (lf 15033491552) (lf 11342585993) (lf 11342585993)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (node (lf 1098995421161226388) (lf 1103503965234642976) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3424565) (lf 1044957169407737878) (lf 3424565) (lf 3424565))) (node (node (lf 12013723795) (lf 8486367050803601473564) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 12214632502) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709555343520) (lf 7674476113383164837896) (lf 123709555343520) (lf 123709555343520)) (node (lf 3359079) (lf 8191237165519779430438) (lf 3359079) (lf 3359079))) (node (node (lf 18143888236557) (lf 918826689671823400) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 136352327729216) (lf 15235342531) (lf 15235342531)) (node (lf 13503521126143398363182) (lf 8781623031379431981064) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1116985074618007563)) (node (node (lf 2885984291) (lf 9150503889449974857772) (lf 2885984291) (lf 2885984291)) (node (lf 936861435992506508) (lf 15033204832) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905708437736) (lf 7305631310497920057364) (lf 136905708437736) (lf 136905708437736)) (lf 123154631229498)))) (node (node (node (node (lf 1597573) (lf 12885426187) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 131952938975276) (lf 95119098552483) (lf 95119098552483)) (node (lf 14966972619) (lf 1103472077786349576) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 6051225692985136201750) (lf 3260681) (lf 3260681))) (node (node (lf 112711552966797) (lf 756690503197851676) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 9150620987438333214772) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930389) (lf 1103489672254357546) (lf 136904298930389) (lf 136904298930389)) (node (lf 3547567) (lf 1044925284241145888) (lf 3547567) (lf 3547567))) (node (node (lf 12147925125) (lf 131951865233436) (lf 12147925125) (lf 12147925125)) (node (lf 8120705065) (lf 1008926169741606970) (lf 8120705065) (lf 8120705065)) (node (lf 128108608643271) (lf 7674539163777948139528) (lf 128108608643271) (lf 128108608643271)) (node (lf 3187075) (lf 7969885257028256448574) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 123156577386536) (lf 2214846487) (lf 2214846487)) (node (lf 127007486173379) (lf 1008922871206690900) (lf 127007486173379) (lf 127007486173379)) (node (lf 974965) (lf 1044917586317459468) (lf 974965) (lf 974965)) (lf 819754097556504628))) (node (node (node (lf 2483134469) (lf 1080980468130512980) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 98961818337332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085556881) (lf 666609718919331852) (lf 123709085556881) (lf 123709085556881)) (node (lf 3277079) (lf 7969741119849947774998) (lf 3277079) (lf 3277079))) (node (node (lf 1302663) (lf 9150359765465805717532) (lf 1302663) (lf 1302663)) (node (lf 131954281611408) (lf 105565330604086) (lf 131954281611408) (lf 131954281611408)) (node (lf 999919527894007962) (lf 134705745264708) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391829) (lf 7969741127546529169444) (lf 3391829) (lf 3391829))) (node (node (lf 819742003734659206) (lf 810740298614734888) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074925) (lf 8486421113790339317824) (lf 4094074925) (lf 4094074925)) (node (lf 9076870067985174806694) (lf 7305658325498614562824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 954848891969896476) (lf 1044953873959813188) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 12819095703) (lf 8486313016404165951532) (lf 12819095703) (lf 12819095703)) (node (lf 1477229060987322376) (lf 131955623329876) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 2023635) (lf 7231871351402665394188) (lf 2023635) (lf 2023635)) (lf 1116991672963498036))) (node (node (node (lf 73735) (lf 1080983766665396314) (lf 73735) (lf 73735)) (node (lf 2751766537) (lf 918833285802065972) (lf 2751766537) (lf 2751766537)) (node (lf 1744981) (lf 1103490770423824406) (lf 1744981) (lf 1744981)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943))) (node (node (lf 1187977) (lf 9150404801462079504412) (lf 1187977) (lf 1187977)) (node (lf 3557072917) (lf 1035927976699150390) (lf 3557072917) (lf 3557072917)) (node (lf 53332287299617) (lf 134705745428568) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375457) (lf 8191327236412815376420) (lf 3375457) (lf 3375457))) (node (node (lf 118757994430600) (lf 1116985074618155048) (lf 118757994430600) (lf 118757994430600)) (node (lf 12953575585) (lf 119859653066816) (lf 12953575585) (lf 12953575585)) (node (lf 130857723248810) (lf 1044942874816839688) (lf 130857723248810) (lf 130857723248810)) (lf 954855489308098600)) (node (node (lf 123708011454623) (lf 94564711350316) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535388872717) (lf 16107044950) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 7305586274501646270484) (lf 8121147479) (lf 8121147479)) (lf 1080963975187660854))) (node (node (node (lf 352267) (lf 136348502524004) (lf 352267) (lf 352267)) (node (lf 94569476931722) (lf 1035926877187522612) (lf 94569476931722) (lf 94569476931722)) (node (lf 48934106488855) (lf 1103486373316771876) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211577) (lf 7231844337501482516506) (lf 3211577) (lf 3211577))) (node (node (lf 7748434236364146507923) (lf 112160655638556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 131953610063926) (lf 105015642742935) (lf 105015642742935)) (node (lf 6778806307) (lf 5534689829625983565832) (lf 6778806307) (lf 6778806307)) (node (lf 3309935) (lf 1044943976341749798) (lf 3309935) (lf 3309935))) (node (node (lf 18143888187405) (lf 954855485751328808) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 116561923440716) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040911055) (lf 5903624713299868942348) (lf 16040911055) (lf 16040911055)) (lf 11275427880)) (node (node (lf 12013838499) (lf 116559775957036) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 131956428636256) (lf 1695823) (lf 1695823)) (node (lf 1007707) (lf 7010510426915794632724) (lf 1007707) (lf 1007707)) (lf 136348502523962)))) (node (node (node (node (lf 1204363) (lf 1035940073541779532) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 7527091336166825705524) (lf 95119098552453) (lf 95119098552453)) (node (lf 16040845519) (lf 1103486371437723656) (lf 16040845519) (lf 16040845519)) (node (lf 3244301) (lf 1044919786011836438) (lf 3244301) (lf 3244301))) (node (node (lf 7527046286980976582794) (lf 756690506016423964) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11611218065) (lf 136351522422836) (lf 11611218065) (lf 11611218065)) (node (lf 136354476007636) (lf 882809988421550142) (lf 136354476007636) (lf 136354476007636)) (node (lf 3342663) (lf 7969741125347505913888) (lf 3342663) (lf 3342663))) (node (node (lf 117108525670533) (lf 7084324435803647606824) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405189058732654632) (lf 123152013983802) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 135805324288167) (lf 7231844327605877866504) (lf 135805324288167) (lf 135805324288167)) (node (lf 3416479) (lf 1044949475510583358) (lf 3416479) (lf 3416479))) (node (node (lf 4228112411) (lf 8855473075661373751336) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 9150566961834990714964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007715) (lf 7231817308207136849932) (lf 1007715) (lf 1007715)) (lf 918833289358835764))) (node (node (node (lf 4630814725) (lf 14228217940) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707747) (lf 1116991671687921716) (lf 100616656707747) (lf 100616656707747)) (node (lf 1080978823360118928) (lf 1103490769752735756) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3244315) (lf 7305766419586253045782) (lf 3244315) (lf 3244315))) (node (node (lf 1187857) (lf 7822230220953321111580) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 918834386253217846) (lf 3959873587) (lf 3959873587)) (node (lf 53332690001951) (lf 972886379015635014) (lf 53332690001951) (lf 53332690001951)) (node (lf 3539285) (lf 7305793448880598712356) (lf 3539285) (lf 3539285))) (node (node (lf 10805764233) (lf 98967321215016) (lf 10805764233) (lf 10805764233)) (node (lf 35738356244535) (lf 8265096213702441074752) (lf 35738356244535) (lf 35738356244535)) (node (lf 136905372803241) (lf 1044926382142177288) (lf 136905372803241) (lf 136905372803241)) (node (lf 1080949681536499740) (lf 1044949476047454278) (lf 1080949681536499740) (lf 1080949681536499740))) (node (node (lf 53328528777233) (lf 7084369473998944649260) (lf 53328528777233) (lf 53328528777233)) (node (lf 120410416455883) (lf 14630469718) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 7231979437793722482700) (lf 1728691) (lf 1728691)) (lf 12080734260))) (node (node (node (lf 1122439) (lf 123154362826848) (lf 1122439) (lf 1122439)) (node (lf 11342766217) (lf 9150503893848021368884) (lf 11342766217) (lf 11342766217)) (node (lf 102762974708232082422267924) (lf 1103490770692259866) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3408169) (lf 1044946174291296278) (lf 3408169) (lf 3408169))) (node (node (lf 1712273) (lf 1008892084880883740) (lf 1712273) (lf 1712273)) (node (lf 134152566751380) (lf 119858981978166) (lf 134152566751380) (lf 134152566751380)) (node (lf 123710025179345) (lf 134706148212846) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490145) (lf 7231979452087373643814) (lf 3490145) (lf 3490145))) (node (node (lf 87421711769747) (lf 864783493203755048) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 9150593972437638709312) (lf 5033730115) (lf 5033730115)) (node (lf 1974509) (lf 8191246156226359771144) (lf 1974509) (lf 1974509)) (lf 92368037249064)) (node (node (lf 106113677893777) (lf 7822284272944942678060) (lf 106113677893777) (lf 106113677893777)) (node (lf 130306155323595) (lf 14630551642) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986667575) (lf 7010456383720266088468) (lf 7986667575) (lf 7986667575)) (lf 12214255627))) (node (node (node (lf 1400971) (lf 1080990363466727526) (lf 1400971) (lf 1400971)) (node (lf 1351112876580225036) (lf 8486484157588052852788) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 103367511405016791359471638) (lf 1103496268921569316) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3440955) (lf 1044926383350136858) (lf 3440955) (lf 3440955))) (node (node (lf 46732801187861) (lf 85768618557468) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220161174) (lf 1116998268757737530) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1859779) (lf 5682272789415183171592) (lf 1859779) (lf 1859779)) (node (lf 3482023) (lf 8191327237512327004198) (lf 3482023) (lf 3482023))) (node (node (lf 10478020867438799912972) (lf 8855392010868080934952) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 55531042086981) (lf 1008918473428697164) (lf 55531042086981) (lf 55531042086981)) (node (lf 24696987758) (lf 7010429357724455305228) (lf 24696987758) (lf 24696987758)) (lf 954857688062918700)) (node (node (lf 15235080355) (lf 9150566939844758159404) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 16107044964) (lf 7449747535) (lf 7449747535)) (node (lf 2007277) (lf 8191210134026410508308) (lf 2007277) (lf 2007277)) (lf 1138746))))))
set_option maxRecDepth 524288 in
private def p27601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189234ac6970d291a0e34b86828ce71a5c33946698d2e19a2322c6970c891b7e37086de8da31b8436846c98dc21b2235ec6e10d791abe37086ae8d4f1b8435346f38dfe1bca356c6ff0d591a9637f86a48dd31bfc37446058e521812377c7290ddd1b5636a86f68ca31b54328467b8dea19ea326c6f50c99180e38c86028c9f1c6432745fd8e4e17f2383c7250bf91c0e39185fc8b571c1c2d546058e0616aa006c6050019180e301800ca04b031c02b9024a063016c8184fef81ce01647f7501d8bee40727c0c5cd1f013dce0328f7289c7037427143cf81020f3a050c07b0141027603d809c85c31744170424780c6091a126c0630499092603182488497018c125427780fe09da7b6c07f1ed911ae2e7846a826f018409b409b80f6026a04cc07b0131027e03d809e88e3173c238446d8b9e11b2234c5cf08d111be2e7846e85bf174416f42e38ba20b8a2f7c5cd0bdd17ce2e685f282cb01f40b2416380fa058a0b3c07d02cd0e6e032839a873b01941ce439980ca0e627c3c36b1f0d3dee06c8f7a9ec3018c7b05025a04a01aa823c4ff005541162b086008ccf1bfc333400985ce00227e6cfcd0385407e2b483ec9fb7067c02d82ef203d3df6014822c873f01941cf468b81ba10fa32bc6d50d15002614b805b033e002432b8fda8d0f0bac00046578cae1c24343463d8c361c5c31e412981c604a24ffc02700260e2a038c05f00e1278e0228f7c936726cc4ff831313c503de09880f6a08707cc114462b8b26035c12f8359056d02a631580a8a083035c00d8015207140fe06f840f017940f606f903b882202f27fecffd011540e61358070a06f09ac81ac5930a8940ce7e681ca847708ec054503185223f6a354c7190d5140be03f80bc9fe702a47f9812aa05b018c05e4343869e0d0a815c411099940a605882b69fe300b40454fe9810202f2312c62501511c1638f87050b55196e2c982b68683015c129803100d5002619083408007064c0578571068615ec1a782b68003015c00086d50cb608d400480031fd1000602b86190c72000211dcff104751a2637a8688a04f164c159469f84f20aba346c68d0d3d3ff67fe80a88c4f189c054462f8c5e0402812d00b0385408e05782aea043185430f501f81ce04a2138c32104e1407622584bb094d3f3631a864a8d67017c0218fcc8c471acc3468622a037034414482aea00701ec0688289200540660ed818aa02f079c27750158ad614da306c60d0d791b3638f86cc8e1f1c44387462d8c5a02a235bc71f0d6d1a3e12182fc8cfb1a3c33e501383660d32808c1db0321183e307867c8c5f18bc38c8612a01f104c05e4909819a24227ebc0af01663f5a330c7170cc140363848656a017192c30ac7090c294026394867ca00f02ec1a6461d8e3218727b7c5ab0bfa3dbc38150059f12141a390c7210bf9400e02580989ff701dc02d81f11ff609cc32a86638e32198a7f8cff10cad400602d8ffa9fff0dec7c54ffd8c4a1c5c30d490980f6010404c48b5916a231c10889088c5318a40544ffb83e208da7fcc36108f20e527f2c0591fc90006035800102513dee0228f7a9fef039c7f24ff58102103405e4fe59fca02a231ac7090c693fce31a8ff18e1218a27f2c62b1f1e04a2319c7170c653f6603580a91fb21842329cfe50ca53fbe0ce81289fdb1c5c32946998e2e1a627f5c0a91fb2191a31bc6370dea19627f4c12900d63f9e3198fe58e2e18427f1c1c3020219247f0c7190c5d3f7e02c81289fbb0b5c01d82148c0f181c32d422f8196070a113c227002a08ba7edc1f104693f6638b86249faf012404c4fd5816e0d327e9c0af06993f4603181f3048d3f3e02f8fcc8dfb018c0f982488c17182c37e4fcd81ae01c27e5c0471eed3f2606b82b282d301f40b44fc7892a10ac7cb41ff83fa07fc2e04fc5893617c2306c60d0e293f0e2e786009f8317542f54fbf8bd617147dec6090e193e867d0867c8cdb1c7c3364fbb82263ed62e88fb48c1f183c38dc71b0bf93ee638e84d89f6f176c1c9847a9f6b0b0416f4fb383760d227d8c5e30be13ebe26d871d8db21826304871d0bf93eb60fb802a8d1f183c3474fab89b6172422386db0d7211727d4c4d90d6e1c7c36c4fa783b23e9608a818a8be317342f846438c861ae638886b89f47173429c85e10bdd1b2e39486ca9f431ca43854f9f88f63e7635a86c18e521b02337c7110cdd3e6e15680bc83bf077c047818c9f3315841e383ec9f2f17ac26c84438e1e1c4436d443b887602c42214f958b921214223845a85bb174416e46858e2e1a127c9c3a71ac13e4634e8f8f8dea18da7c6c0b5017200aa7c5c5c70a163e262fe86e70e221c820fbc1f703f217027c3c065082a0e627c2c5951f07107c05e4f818bc217ca2fac5cd0be9138e2718f7f882211027bec05f01ae09940384f7b80be09a40384f7981b60ad27bac109043600aa264c08106ca3dd2262c4c9017613127bbc05f01b201c27bac3dd081a0f3a7b9c40f07313dc62d886009edf1ca438d4f6d83f609da7b5c70d0dcb1c7c3724f698ad218027b3c5bf0b6e090c1804f658b7e16dc0d881b305fd3d8e227845100550c8e2fc82bf067e0ca41914f6183f609327afc5f70976112c2524f5d891210947ab4f5b891a12545a54f59891a125456945eb8b8a17aa5c0c42708562e027abc3930769) (q (ReplayFast.packedGroup 6 0xc24397914f8932079c08d815090371e4c41f912321261d1c8a283090f5a174440d90451039206e2fc882b065a171443087070d5e0f44042837f10360f6c2af842710d1451e0f383589b230afc6c882e90649206e15f85d9065a17142fc808100f601fc010807d0ab616ec27884f9096a206c1268085228e453a89fc08100f6008c0088561227d45461bf8504903720647b784491035453e6c882eb1b3545361038f8a8b5716ac895c6bd08b520fe3c9883f2256176419685c50bf2182438684950bd544ae03d807d22561cc2849c07b00fa44aa41fd093107e31748a38c5d10ba1e4c19685c50bf21c6c365901d10a5452e2ad855d0abe15e28a3c15b10b9424e3c98491228e1af4849859d0bb2116c1be87d0a127124419685c50bf2424a8a4c70d0bd5451e19685c50bf21c1a8a2c0b32287079c8a0c34d06b144ee2b2913aa27f0e2c1f946718dd219c23f1c4290fc544e603d807d227144f66f3816f1af144ee040807b086a0fc289cc1e1031944de224845c98bb020403e8c5ca26b19cc35f4c5d889a12d2307c02d00d50c9e2fc807f00fa0c9c62e860ea2371c0c73ac6e90a0937ae10690de9b4f01ec03e8d9d9b3a446c6f581731b4d36766ce8e748c5f0304317806aa267278c17151318d060c92897c44107e144b67418ea502de3702895c1db031944a60ed8358a24f01ec03e81dd0319449603d807d0319448e00f80b3026d4486306845ca14b4294390511fa176116a88ec5c50bd61c346efc6e50c12167c2834d9d9bbe05dc6ce511b82da05bc6bf4daf82e636ba88cc1fb0491445e12d904292f7013404e496b92f60dec4b551158b36169423d42018402080c2e0511383e60974124511189c2132a7f9c40506c2143c1ca4ea381ce3fca740cea302de3a02887c0790806189210ac25303da0852886c11705c5442e06d81ad0179442620e839ca20f164c207843ea20b0a0c0fa8276a2070df47c551018c161c4a87fd021010d43f62b08556a1f7038c0738d74a1f303cc0b44ff380b23fca87bc053005543d627d85e50b8143ce05890f1849243be00a807081db06c40768136a1db106c1ce50c9882a4322875c097032143a6520833713b5439e19c88e4a1cb12742fa50c783ce431a57dd06109dd237646e833515f53eae2418faaa1c71aec37490dea1c30ba471b50df89e6141a86ec4470906117286dc6ef0dc5436608982dea1af16e486ac11b05bd434e2dc82dea1a303ac0b150cf889a11a2866c4972171432e2af8600a1930dac1cf50c789de13a48308358a18b11a42db85f0871f01441c44385870a005c1c750c38e0643063058582a17f034c04e50bd87c60d941c350bb8d7a1c1a85cc44d08d542de35b86e50a0a169422d50b58d6e116a859c44d08dd42c616082e0a15f174430050ad83c20d62855c3c7095d42a636c84d8a14f0dd423450a58d721172851c6450bf9428610e9076a13f047c237509d8922117422d80f906ea06441fa81bd0842137284dc44d095d426609082e0a12f045423546818cce1a0284ac71b057a402419350939f7a17aa0efc1df017a01ec0c6504f8386413c0434e1b9c3606748494e1ba12a386c0d28e84a12b068c0cf81a71c39424e0d0819f1c85424601a805901864244094861b8c66186a848c177010d423e2e8822aa11b13e42aa508b836203b40b150898ad20fca813c267204d421e1748fdea10b0abc15a858904d9420e0798162a0f7035c023907aa10303ac0d4818102c5411e113822905860b7a293c501208d148e29185270b8141fe1b7836d0b813f6e1778fdb0c6e08d283ec1ad069141ee13580708ca707b41a08653046941e620e839ea0ef0b0416e507581be196a839c061036e02f2838c5610ab541be0088070a0db162415945918b221802835c593088141a61468600a0cf159c147506581ae010403850638516156c2de81f905be08aa830c1bb2079417e0dd8f82a0bb15e482dc4f90ab541662ba80bca0af1594300505581d204da829c053070d41460db8061201d07160e28089209f1874324504d808a01c2080c03b05ae0402825c36707154126016816f204940fe20f8578a073157c2ad500ba01607127fec41b07313dd67ba90309ff70bac7f74ff987ae0222006c12b1f1e00327f8c36307313f9e01483889f27173430041f783ee08b27bec6950bf93dd632c867b06311ca617590310c6e3fba364c6c90b551c9e3198fee8e4b0d8c1c4472381a60f9c04e471f86c60e2a1b3c36906ce170238cc06b1fce3fba181c0dd08790bee17d85b90605000e20580028e2f005c7be407380e63ff211dc05b04751c4608b8f7484e301dc138470988063fe2094c19702511bfe03290388def019481f46f580e63fc2373c2911ff51b861d98f9280d7015c03544a58bee1292284c5c70a1108d602d8234811701cc045427380ee09ca0aec07502b9021e0398086877b01e41de439580ba0e5211cc05b047108f602d823c846f016c11b412b80b204aa096c059025904be02c812e811301cc04442d98b960b6222fc5c908bd118e2e4846288c31724230445d8b921172254c5f70951129e2fb84a6864f17e419343258bf20c9222dc5c908b5142e2e3850a8a0b171c28245078b8e141a362c7110d891a8e38886a28d2f1c4437346658e3e1992320c71f0c8119e638486788c631c2431846258e2e) (ReplayFast.packedGroup 6 0x1ac30b867b063a0bac1c583a9075e3922759c2551dd1396e72d8e7d817202dc02f801d001e132c1c58d549cb720bc05c80b700ca017c1d084cb1abd33e60328cf907520ebc7004cf980ca017c67d83a119f11d9e29e85390ecd38f621587d69c5b0074007838a9c3b019402f8f47075235c242ac855105e019402f8e291ad60ea47a0476788561d9a70bc44708b521564178e290be2178c70b83b310a9385e3e483a71c2d34f62f18d948f3b1e74107880c90ab0194030805f1ad6343c23b8d5e905f2154032806300c2017c714882f1ad6343c69e8d5f05d611dc7d887c8905f21542f888551c5202e405685e10bc617d47168e3d0a7e110470e882f0fa538f63ac874f0ec60e4c70b4e2d817202b4031825520d63bea714c0b9016e132a70cc6011b2302e405684410aca10f242ace1910aa02e405b8063099638746c885931df5364642a8e19016e02e42658e1d0a7e164c032805f1ace3cf412a8d909c3b143405c80ad00ca018c22085791df63cf42878f509c3321542f680b9016e02b4032805f003a003c24d84cb1c3238742208d671e7a0e2c1d28f309c3b0074007801b0a7e14e43b187d3106221cc1c58d9506fa08ac3d8820f1d89386605c80ad00c6018400e800f105e110429c883110e60e2c1be8eef05d63942417c06300c220ba42ac49b090237141c68e1910aa1f4a70cc0b70172132c70b85ef0bc222141c988509c2f019403180611cb60bac77a4dc58bc617ba6ddcf9d08b536de15282289b2b018c03082c10601364e1c98ef690ab1f343e488550f8d36461c9875890c30df4774485d8f2e42a2364c5db0d923eda42ac4471f6e136436bc6c10dad20fe032806300be00740078ef11a720e941c58eea905f3bec1758e62904f423c147463d802a091a251c5bb0b7e08120d0c0c5034205cc2518ff90c7a057240ec1ed10370a6411b481989f215723ffc52122251fce2bb84f90a591aae143855f05650576072817302b912ae255816883ff07fc123456f877a15bc36a86aa8fdf068c07190868fd302b4055836500a200aa11ec29104791f8e0c687db832203ac0b447d9862629e20a7c06100be079c0a747d580c6092401080bc8fa31c3437285048f87113c1c447a986f614123cbc48f0f270df485b44598b4a1164284478f8df2160a3b0c33b0ec11e2e0c6818b009202723b4c3c707e51abe35786ea8ec3021438186ad07b5190e0bf864308c11d4e24c90b88e6701340504731810201fc82d4543864e150c15287870a8a17ba2a1c327054a150c19382a50e660c9c040807b00fe1da439885630ab61d84147855909e2081c2b5857f0e72141a398c731061e1f52398c17b0ea60c3c39887d08e731a5c37d47318f160cbc19587310e721e5a3c5c5c50bf209447c490de8ea70084123817b016601fc03e87528ed30084123817b016601fc03e88830fb61dc411987539dba39fc190834d1dcd1ce608983868e6722243ec830f0ed105ee19387c302f61e6c14e83070ea505ee19382a50fea05ec07c811b0fce1fcc8a287ef0fd2437435d86e90c161ccc103837d0a151cce03d807f051e15a43f1858282f70c9c3e1802105be0b8c2dc8207043a091c3a9817b1f8a0c3c3fc417b864e0a943fa87f3070e1ccc3e19123016a02ac03d802300221f9c8a287ef07161104215837d1c0632c439c817b1f150e1e03d807d03b60622193c7ff070e0c9c24e87870be11e26040807b004600443c54787816a020403f85b50bc2452a193c327111d0e1e1938387111d1e163db80ff0e851e06106877d9c520bac7594747841a142a39ccd9305d636da1c3c38710a51cd6213857c8e0b13cc2e38f6e870f1c141c3472d832a4122382c0b3069a44a21c6c5e10bdd0e1e3f09123016a02cc010807d070e131c1c685e1049a1cb4382885d02b61d1a369ce4305d63b921c6c5f1093617bc36980b501660e1c26387e1224601f41c687391056209c25d815b0e0b38741758e7c871b448c3f08387071a17bc36985f1090202d405984c70e0a1cb643884bb10b91c162ef82bf224602cc03d872d0e0a0bac174834d1dc91c1622385c90bf202ac040807f08fa38f4361827b0e0a38b4278855d04ce41b2396cd9505d636ea369c021048e14f4126438d816a02cc26382bf00fa1e1c39687810f0a0cbc0ad84490976129c70e82e922621b4a1c3c7e10bf2020403e8c5d0f2617bc2f88481096612d425c84450b7e1e3c1c387870e5a1e043be838d065e17242148fb8870f17bc2f8878f016a02ac03d8023002210f41c387350e7220ac40c8085084a37141bd882e8e6b1e3c19685f90e6a1e223c7c0b50156020403d802300220e2c1f783f30b1a11023c4c5c90902177c15f85f90f121e3c4328fb70d861c1427988608f1f02d4055808100f6008c008853908821e2e1c583ee8f13172419685f9103a0de488f438d816a008c00880210f021df43c7853f0a721e241c682470e921e2c1cf837f04660e4c77447358b9242ec39a479f884a13623c9c0b50166020403e85b7099612da39ac4470906437422d80f905be1e4c07f83790e691e4e1bc879e8e7b12742f84327864e1f82397c1e702a10c9e3c9883f2246424c40d872f18ba1714184832710aa453c3d44327857e0cb42fc807b002201f40ad85fd064e1a0c6c8832504f60b9c1748e19222e385a397d1230e7a))) (q (q (ReplayFast.packedGroup 6 0x118c22d82d708b1460e1898b64a30303e4875517f861a29328b8d171149545f60e780bca2f7166c2f5509d8e1a1c5435b86df2139439e19590e6a2f311848bbc6bd0dd5231e4638335149945d61898b42a2e703742205171861a28928b7c339066223c28b6c8c9066a29428b5c3391231428e851817ea2d313cc88d516788561c728b2c0df056d458e2f0852ca2c30c44182894ea2bf0df485b870ca2bb014c1c5515b83823eba84ac5cb21293bd677a8154a2b30a8c05e4f7d86623df41aa51578bd6175c53e515581fe43728a9c37d1f29215624180ff0382215486e514f8b9603fc852514586262d32898cb6506263002891c91501fe2ed288bc1e709d52d661898b58a22b0cac19c88de9fb7070438e4a319fb628c419788baa223444419c833111d1444645f83351489441e2158582a1ff12245cc4c6f949e28ac1868a9a98db06a40f444d798da134426b8c6ea12b0cac2fc9094a11f0cac19c833111b528ee51d832f11893f6e19a8329117133561868a2e98db31b426a8cd48f9f031c3e7456f880a15ba413c1b9026d1f362ff88268d0f095434347af852e3f6a081c4210f5d039607281028f671ecc3e64215806208527fcc0c51ff1421e06f9106a0f306bc888502781be409a138c29304e11c2602e87089c53014c714463f806a18fa835c1bb069504a602c81288dff035c37f46f581821bd207ac1b501e9416e025822ca09f10a426c409f81a2027a824c49909cd402e2e585f906561c0a800c1e709d13f360f084ea9f3b125c2f8438d8a7a0e327c8c025002608aa7a8c5bd0a653d1e2df83009e63096c7e84ef5a0aa055a777c1ed04a208d211ec1f10479237646e8329065e23a273cc903065e2c526d7c339067626e2407c80f1b5e39e276ec5db0bae301a762c0df01b613b2759c5e507353a8e068828905691ebe1d488048f3b035c15b46e18f3a35a43708d6c8f3b1ebc3ce4e7d86f62e3a72dcbb106fe2e32449cdc71aae12ae016889281eb03d4255487581ce05bc06188749c7b07b414b82349c53099c1418e1d83ea08a26ddc44d0961368606283ff00e534862e0836719f313f401540a786c63dca052c0a7014a05bc13d8037209d32ae28d90789127030487f806a895b03d4256816890ff031c0354875832e0d447e6908690e7158427f83c50aa9219e43388731152083c45948738416083446248679122227c1088892855f0abc2b382b690c7013404c4841802e0e62414c8411052122c41148418922121c420481b8a1e206a3ebc0610fae0e941d48e4c90c30e846b3485f8892116a42ac6b70db2137241ac449216920be38686b71f291c7638e84dc9043030c82748119f220e52407c17702da3682406c1a508f204aa404c37d090a3ca2402cf2b075e3cfa31fc17701860222081c03502e6040a318c6310c7d068601e81a09003347c69183a11a411fb6032805f1ac2355c1d08d688faf018402f8d070fa70e8468547cfa01601aa306c60d0bd51f3679583b11e851ece1d283ab1e6d1ec665d83af19551ebe1d583a91e991eae14890008ca7094c32947a5a0160d023cecf3f07663d0a3ccc3b90d4e1c5229ac58f0a9114c629a85b50a611e361e385548ec715a404b83f48ebb067475144c78422142a15cc78d10aa120441784c70a7a14fc15c875d09361d8c21588291082217c41888628ecf13cc7db85050dca1b0a3b1c01d001e0e2c032806300c220d443a887f10920df41c98e4905d63ba23aece3d0f990ae642a849b0f1a131c29e85ed0902018c03083010ece0ae42e5875d1052210442f88630fda111c27985f90d911d7642a849b105e1e34263853f0a7a1204215883510ea21fc42488211dba0df427986eb05ae1422263c8550f1a131c4178065003a003c00d876309361d743cc88090f8a2004402842b1a7a204429c838b101a08ac3ce880f06fa0e4c75f479990aa1d8c24d878d105e0194031805f003a003c18887670f9a1f1c3e4842b0fae14e43e987cf07160e4c1be8eb31a9d1d9e42a849b0f1a17b4240882f00c6018469e83010f561e843d282b90856172422387990f6617e429c87af0f6213cc364476390aa126c3c684c7105e0194031801d001e1d741858809100210ac40888050a72203c1c5880d072608cc430475d8f1a2154240882f0eba1d543b3875f0eb21d8c418c37d088e36ec7db482180c2017c35e86df21ba136c07c81bd0299131e42a849b098d1e363c6882e898f20bc263878d9c523872263ccf901f220bc42a8e5b10ce12042e684c70a721d9c41a8875109210941be84471042117435d86e90e8e3da43c644c790aa33e407c8e5b10ce12042638873108a3b1441644c799f203e44178e5b10ce0074007838b00ca017c00d84c71062208c41a83930a7e0a943aa82290efe083475f83af1a55131e417842510aa12041be84630d761ad437486c1098e207e2798504898f211c40f885509020df44178421017202dc02f8505222a0ea47cc84c71aa9219e42a84811052217c433837d0a72210443184471f6e3e7422f4e5b905e215467c80f9090210ac414885f06fa2104223845f0d761ad437486c10a0a44541d48e7c99f3396c417801d001e0e2c67c4edd90ce21fc4248ec5888e3edc7ce90dc9cb70d3c4178e5b1d8a20bc032806307520ebc7168ee89d8b00bc06485e900ca018400e800f04aa) (ReplayFast.packedGroup 6 0x43401552d785860b1401552d1858e4b4291fc063247d1c8e0268722a5ab06e40aa5271a4e23eda969ca07140212ec4fe52d1859200aa8fbc31323ed4aee21284dc932b265495d41cf82c2073c0c552cf90de216c25d8850a3ab123c41e518fa3aa463c4d3831116dd4b36247848914c54b2e920831324854b260c8818f039e05a2922c49324894b1e1bc8bb8a58b025c1f852c382260b8a960c5bf05f92b965728acea487490c5a3848f16bd490e2499242a57f109c7ab4b93884a2e4a95ec1af099545f60ec917ca3ab475454f5161927e45844b451b7861e254a4cac995236e2d7a95dca89126a0c5c52552b9884e430a8d1c425234548fe03080b706920bea50ec5d517a5259e50e8966a3470de42478f2e92cf259c8d14a1da47e287295bc5630c0149e693c8b48a317462c540525da4ba298a95ac48d16790f7e1ef86009a0f393468383a91c9146ce2f5831323654ace2eb8bd6a56303b40c5529fa53e2a7a957c5b708d14ab65088211152d4aae108820f12494aa62dc85f0a54f0d8c1cd4bbb8892111c5dd52a3a5462db2952c5e50a5d4a8e1898a9ca4ff49fc4fe52a1a4fa0b7294fc21114314a765a48a6f060a2b4294dc4cd086613ba929d2530e3549869308280a5331bcc3635297816213323a3c37b0e8d4a56224844b173510de21b843101794a4e1898a92a307460c54952918bae2f32947cb65061a2bba946c2a70139406608a9018a51716ec227921c99f313ec67c424189fa09042995289a3fa00aa943c48d14e54a161c0846ea5074364545528180a60e240148228a4ff175c7df527d84320884015527b953a0c2457b522f927e0c244a74cd599aa0c241898ab6a447488c9175279862629ba93bc30d169146c654f8b6f060a2be25acd1b116712a0e5ac8a82a37346e45445275a2ee217a8d8d1b114bd49ce36591fea4e31b0438549278422249a937c0930321248e107892290bb123c42e526d8d4e1baa935ca0d066e2a4a493c927137549a612e85eea4cf2f9c80e8bd6a4cb045424d846aa4c7050409e818aa4c319a4376485d8856217292fc305157d49761828ac6a4b70dfc42f9259a2ee142a1ecc42707b125861828960a4af02c42655255817610f2380c70109b11b5e36b84daa20344042c152538d96129a7d4c379084a123c7d4885e8e031b7c380525186f2447a927c30515bd49362eb860d1f29492e1bc8f94a4930c145a951ff8892129a067c18b031e033c04e51af8b3a447a528d1ff14a20ccc4dc4a1d943a0c348d74a1d92520c5c50e5247866e430a922c495174d2b962478ae4a487125459f524195922a242478a6c959312542498a64956b124c5644967956a0c141838966a47f0c4c18a8309128148f6189831512b948e620b84caa25f01ec04080ab016a44ba5cbcb97091e125491c4f53885642a25e2cf4d1d5e13547a94b97972e124c5e24b97972e12345d2523b80c2017c0a94bc5890a2f1291cc489173548de2ec85d515e548d608a849b2417482c2354fa7822a3e9c4bd818ea153407425d90a8a46717647df5231950212ec53e51a3a3462942917ca53066626ea48dc92b0666246a916c1ad031548ae06882b2a3ab4754529522980fa01ec0c74ab5929a0c4455a52278bae1764569522586121f72911c331066e27b27fbc0591fed488608a90108d1f1794347521fa3720c241898aaea43b14cc297921b883a0e6290cc30915bd485e1848ae68953056425452098936482290ac53d0bdd3e0629e8f80a427084419b8f8a8df71ae437d52118e72160a907c085187148360a38358a41716dc7e246cf88f61b143675209822a11c2903c5651f25481619b89e8a4072b9c1828b608cdf19bc2d3c5a705b1480619b88b6a3ff0cc419b89eaa3fb179427e85c0a37346e45af51fb809247e60688098a3ef0c5c49851f5949a0ccc4db51f3830a11ba66accd514a547c619c8337116547be1848315129547b608a846e9ed73dac2f549238422248a1c7c44d071d431e24c90c6871f11a485c8365071d34862f28d20a3d71134029804f08dd44ae89586eaa3d311248f3c447177946fe108820f123d22ee8df88a9066622ea8f2c33106720cdc45651e3866e1c1a8f0c30915dd477e247837d08b547761be8c78a3b7077427551d986ca45728ebc37f216d24de49b830f144d3dbe1688f6ea3ab0c5c49f51d38b5a16bc29651d1810a1c0c3338280a36b46d43754927841e249a8e7c7130de61442302c2bb0bba18128e6c2331d71472e2f28300a23f172488f51c98bc6470a8e3c2ab017914e62f285388097012c05051c58b7217ba8e1c53f0bdd14e629c85eea3830cec4dd51bf86760cd44d551bd8b6e12c28ddc67105b116a637586ed0ce61af42d482d8a3730c1457251b7862a25824cac313132916a62d48460a36b1af423151b38bae2d528d8c305158546be187892aa35b0c444b94b3786262cda4adc31512b546ae18b892ca3530ce448750bba176118a8d3c447214946961bf8e16932b0c444ca51a3927a0c2c51651a194de2d241898bb8a33f12342f5519d8bc214da8cdc40d09cd46662f591978bae176456e519589763eba221c4db088617aa84fc383213d2bf61958afc8fc707843f1519383660d22854c6cd2151464618b892ea31f0c4c18a8968a31b005c115518b86262d5a8c4c3151305461e188899ca30b)) (q (ReplayFast.packedGroup 6 0x3b227f3c0151fcd4d0e02480a0a683109c2c1533f84ae48442854d21a5a2348299ec05700b201746844195833a065468041c989aa07227cbc5d709763e5a066c04101994cee02884689f3f385c2238f9ea3cb13e48f252c1886a0fb273bc5732119366e0bb816d1b3537c62db92c09bdb103c1ce4de98a7e17d26cfcd9f02e605b46d44d9f9b3e05dc73b4ddd9bba35ea6f1cd891bc605bc6f84de19bc205bc6f64ddd9bba05bc6f453399b020e8c6c15337804e04da99ac99b127a08444924a9184160834548532fa65e289c10589c6a65f083c10689a8a65b008c1c4416589420592100c20104ed4ca630083e50b224c0606f843ea59f08447345271815e02ec21f52258932055a078c0f1026d471624c84ee864b004c8e242bf857e0c928eac1b502c547160138388859700a401382cb06cd40ce0cb90331fbd36461758d90a37b0c2c1838a4aa33707ec1235161844e410c160804f05bd40ee12f8070a01340a42bc4f6b878e12d2555c4c1233612ba521ca4315560c4c50f4a43861a0c245214eff80a608b2748d1c505b93a3696b802b02120b7a734c5c7223a166c2cc90049bf317449804dd78ac23e4a39cc57d0e7214126e9c11b05c5346e7b5850a99ef13e42974af180a64bc2445d16111160c1c1888ab69117294c1858a2e90b72bc45b38305152d20160d481628f8b15942b482b08c37036402f81bb2075080e13b82030aa904a631f861b02511d16150822c8e33018402f93368d7f17e4322c32f1f7d1456119851483031adc350417d82fa06043dd831306121afc031806100be489417d835702990606428817d030220143dd83130612191435fd23f0f89191618485d710de120405c80b709960194031806100be1f7418087fb0b7e1834996811526721d1425892cf10b6056c7468d1b075242a20bec851265e06040be80f9017202dc265880510de4b3c44687bb093620f486e86bb0d6a182c80486450fba0c1c3b985ef0a7e441c445464580c6018417d8301067a16fc25887fb02b24cc20bec88d00c2017c0a6818110de0ae424d883d0f7605f440a8305247e1f720bec1bd00ca018402f81db0e8a0ce407f90dd0d7e19140be817f0e3233dc23c8cfa8e3301940318061018200b438c8dd71ba60e4c12a8885071a1dca38cc06500c611e46fc825505d61c620c0c06100be054c0c08851100a21bc734848b1f8a2232734c1810f7602e405b84cb100a018c03091bd05723bfc734888d05d60c4c3ee8815022a0c0499c87450b7e4ca43fd8e9102b6216a8ded2cf017202dc265844d0962006408a8162830321443dd80f9017202dc265880510de018c030805f0032003c8ea883d024a437435b86d902aa06f40ed8181102a136c96784b1060a16fc18087dc900b46f44468805102a178c3dd83050fb946f6402881506261eea7d0c3bb0aa9201699a91bd1f421eec402885110b6489422585e5110a49c47e0533590de125440251bd900a46f499a8829267302dc030805f0032058c99bc1db022a053299ad1bd02b21eec40293350ba60cf43fd93310cfe1c3c2f551bd817202dc26591bca66b4894999c06300c20bea80ec15b20394cc615e832b06493e8642892cf0f7620142db886f00c6018424583090fba179417d8885067a1fec15e832b1f414cb6437806100be20f486e80f901fe05340ed87449f4312e425881591f823e84192532980c2017c0a98155210212c2770c0c909b911ee223847a9b230ba47704805a65a223499485ed0b5a01943008d911c5a1fb63f6880502060e9479953298bc602dc030805f0032003c9948ef49c8f019403180611c8e38c42878e3ea65f0ae4446532d911a21bc032806300c2178c2f087dd110a21441c9848909363bcc1758e589c730ba41738e38a65703fc231532982a6076c09250dba1b6144a993c26d053a08b297ec447224344842f54d958bca36528b7c2eb08f23ba2435c8291072120c435508f9f6a08aa518d08f146145b68b7916ca3cb157c97e5089812e422245dd1e511751da62b08768a64b178c39e40038536000a831c28320c51e9606387a49f5b0b9c71e4045808a3eb2991c5c70c11377e2e38ddea64304dc16282dea63f1264235531d86660d5298dc5f9065e1822800c49920014c660e084da831301340288188a62f155c7b68536a62b01ec04083f28f671ecc6b65313a3260bfa988c13106014c3e2f2824324390336066809ca43f052c0c85171a43e45c2986c13306914c2e0ee818901da0532984c1e103212b962f28532956b2ad45725307889a11440b45305822a48a2981c2c902d14ba69748b6e9dbb06b40c44a1d9dba28728d6d1ad14bd256e4ad8a42a6030b0487a52b589264ad297fc39317b12c762fb85f916394bf62b98556a5ef3db497b52fb82220152978c08125e14be620884caa5ef3e1c29852f5899612ca92ac0af24a93fe601c8ff8a5e706cc0b452f186ca00aa977c32d065626ea095c0e302554b1e9638b94a5db16fc16f4ab5892a2ad294bc0af252d4bae21a90bea47348e425a475d88f21d72974cb2f067e2be294ac317061a253a8f3d29523ce2e7a973c16109612c06196833316014b962f292d10b814b8e96b90d8a5c3253c4ac833f12d14b7e413814ca5bb26341888b52a47b47dc5239191862a257a522d23d2322291296dc0af06914b6613b855a821b) (ReplayFast.packedGroup 6 0x8d617492f51aee065c19e8d7b03da094414b82350f5e19646ba8f8f025e11e49becd8b036a137c97c433da5ea0cf43158d8ca5eb363497a826b01aa052c80d80711b12360400b83ad1ee6361a97ad2f51b054dee6b982f71afd07be0f7829104a608da9bcc0d719c2037c9bbc3a91b0d4dd60978d72a6e714746c651f7849e036482691f6a1e71484879839ea6e314342bc85891b194db602f80d701794da606f90f71b0d0a4e03b82930c5143de1d78d8086cf0d9c87b53679b1a4d6e1d0907b1b014d562398d73269b05046c450ef81ae43ba1fdc40707f6362a998c3a31b014bd683d8d8102960e8c6c4463d84be15b631e8070895b466c17b856d095a35ca2b6c6390daa446428680af03760adc6c5857b0ae6363c205856c895b0b94256834903661002256c2e5068a0d5c6bb84ad032e43ec7ef44019fde35d21fdc40107f636146c380810c354b7661a8600a3ef09446bc51918a1e0d742048394811b02340c84d53a322354c1d48f2ea3230e841d28d64a26344c45494b2996d22ca419f8af2a2972bbc5b2833f164d27b64f689cd067e276a89ec4f30a25434e2a385949cb7396c5fd4da187ae368285ec04d0b9e42f2837c2a1054a17342e8918ea0cf0144092502183da1eba2d9c5ad0b660c0280dc04700e13f6e026934c9f230d941c54f85866a3f6a67bc57319ed38e675c82571a7d1b4e71c86d2938b28944e2821115c13a3e10889ec92c72b44587833f169124ae58a8add067e2d5243ac92b237e258a401c3a90742355a3d1ce8f1e3e399475688751b991e6e00a802907151dee40187a28ef31dec3cd832d0ef13df608992288e8b1d147be480b8626202a412c825090e12444214825904a122c41548038626200a6f1c447090e1172407c80f1bc51fae2fb85f90fd51dee19583370ef53df603d807f20cd1d1600880210e8a08aa738c0b50166020403e92f48e63158c3984819810201fc40c4de78bc617ca6edd13d1bb5368e6d18e7102e6379a253c44b094d3d460b98da49d4716e47a84cdba1a617ba654c08100fa16dc25a4ca5815641ba649c0b5010201fc8a54c77853a0c9a630c21d2585313e2b38f92977b009c2298b53896a4754257478583b60454875409b81a2026a340c5370cff3e1c2aa412ba6b6313c16a82d7025639a45e6412b8b9a173c5cd8c61189e0b5c16a812b01f2173433f935516a606440c58359053a020c0ac833d13f62c4c1408681266119fe62785cd0cfe26341838ada8cff31843c28c4f05ae04ac9ad80f90b9a17449aa884d16a606440c58359068a03440ac833d162602f4998867f0d724da464085cd1796173c24f837d09d6130442f8bbc98c304ac07c8c4f26aa062c64982d718c20d4463b81b3069e0d22649c12b01f2313c1888c9326aa0644068834f0f0a17342e785ff13c621344c68157029a099c24f813309d63e147514c93989e0c142e68ada991316bc2d685cd0a9215041308536825b30bc0968cce98e706ec1a64c51850a2422627c5d114f9313626a819b03951bd681086f4981714dc2a0489b854a0c9a3ffc42b14f1194e2e685cf0b87079c24f412d87523312095c65326b616b42d985cd0ba2170c53d812b126247dc1878a4719ae288c1ab814105fd04ae12785cd0ba2170c53d86530ffe05040a58ccf18b630bc071802f019201ac3088633025a04ac1868ca906ae291a3ffd35b19ad170e0de935b0b9a170c16b889b189e4d543ff81dd16a60c1456d8c4d067a31446058f7c98a317342e7849e989f0c4c44d82d726b6173c6288c4d06ae2d52626c5ad0b660bfc17e814104b6320244dc5cd26ce31cc07f87ff062a076c44d47ff83b64d52329c5cd0ffe0d5c3298c4f189a31ce96e83132321313616b85ad0b6617342e7826704c231341808c7318a20bac56d4c4f8b5a16cc2e685d114f6291c8fb830d04c20c0451146538ffe0d5c06d935b0b9a17440a0813f199a30ac064802f189e29ec52391f7062e0c34133826100d6320464986130ca6193c14c821519b609e48424c4fa6b617342e882d71902099c80d9367044e259c62180ff04f20bdc255825519251ffe9ad85ad0b6617446278141027e06ac6668c2b19120b5c64082671f2204dc17e87ff26d9322665285ad0b6617446448a2305fa0984498825719021ffc0f9822b1982014c1d28cb2991317342e88a7b061e0b9c49882611925313e2d685b30b9a174417f8c8914f6288c1878c4f04c224c2644c5b30b5a0bfc2e685cf18a22b6c627830704c22632628c30906262b1c55680ff03b6234a627cc4f19120bac628536f8b1215229b6c3a91981313e17482e7189d24be510830f125d1f36010807f002201ec3e68326a6d712544bc46af87b61abc28553698512089a9b3c5cd0b9e17444bb8b9b062a298a433c17710cd4d962c98548a6c70f84069840d087d4d860f084e8a6bf1874044412b834604aa9aac5cd0ba24d529aec0ff17714a6e94d84e8a6b717342e78bd926b3124c5ce47a786261e9a9abc1bb09d14d5653d85cd0b9e2e6c07f8900a6a7241407f8ba4905320a442653519756123c5f6534f892612545d1534d8b9e1c7a9a5c1db02ad1e1607c85cd0b9e1744914878510754d260688190a33b41940ab4fd19f0e4672178c53703fe0bc42e041fd9fa2091c0fe82dc9f13171c7c45347a16e45229a2cd2d0756)))) (q (q (q (ReplayFast.packedGroup 6 0x361438493551fe508d6002829319c101e60028ce100f235ec11a8d830a1e363c149c40726ed08d628682351bda361a11ac00519c214341d792a71b01001e0038d7e818f162415b40a98ca2186203cc50d1b1a098403c90351b0d01e62868271018d001e1ab8d76800b363413592f51aee01e46c3800b015235cc0cb805901ae001c6c783ff13c601c46bc8017046a360c8798d7b05d60a640028eee846b01e4149400780f2361c00382f080f302a497a8151015235cc03c8d8b046a360c23c826b1ef635e41fd898e85e341ec7ef8d8081530bc40a180a91b110bc60a18d8905e2361c11ac2351bd90bc683d83ad1b01069e0d281a726f509c66c6826104e20bc2203cd8d082630d420382350a3633846c183a508134ca46c044079b1a104c2c3857886870b942c9826105ee45941a18d7e880711cc9a644018336443a1fec0df201d0bbe25084cc85274d6c6c342739b0e031e0638d8284e300a41cd41a387fe0a6c314419980b6002c12a82e7206240341498199034635dc6b9814107663622003c41d00064db40088006846b037c135800300be32948078d8f00e2005c83d8d811ef635e411a8d7b03da09c47b98d8284e301e46c591f70746206c6c4865d02861a346b98479232108d6001805f01be09ac652900f1b1e01e46c5840b00e2005c7bd8d790b26147c31e90f30a920b943158d830be208d46b9423b869e002c1ab8d7703363fac40841ad9afa07ac097c29504e501e620880d900f2362426f84410b26363203ccd8d00f202a66c1907b266101e67fe8017000f1bfc6c640038326000c6bd80071b0e002c1388ce125ea35dc03c8d8b037206ec0da8d731afe35d487d829705de01d47f28423047501e60038d8704e2338497a8d7709aa0ff400580031af6016c0c980791ae606dc0d88d7f1aea0a5c03a80a90c9a04ba03cc0071b0e0ff41388ce1035a360c05d8403036635fc20080788807000c6bd827119c2278c6bc81ed1aea06b46c180bb05d63fec12886390c0e08e4200c50d073909c60038d87035a360c05d83af1fe2360211dc351206504be1a881ca80f3000c6bd80071b0e002c03c8193052e06b46c182ef0476093c0974079835a360c05d80791b0a0dac1cc400b8192032c00541ad800e361c063c3a926ce3382003cd8d000e338461a80af04d6164c1598f6924e1001e0018d7b000e35fc0db81b31ae635d40638f8f1ff5031e6c680071afe06ec6c581b3035a35dc06384071b0610046ba8075000635ec02d81930c2e0d046bc82710151100620584031b1e10046c24271800635ec1488270880f001c6bf81b31aea01d40d68d77018e06ec6c581b71ae643ec6c680031af6101c406875d1f1e0a4430b8d7d068207ec6bc40079b1a000c6bd8193017602bc14b80071ae606c40dc81ab1aea362c6bb8075018e164c1a884090c8e072c26784408813000c6bd805b0326443c3128d850816101c6c78d8308030dac6554007800635ec1778297032610040038d77018e1a1a200c0031af618e43038255000635ec1778d8d1c7a40c46bc82719afa07ee1419026826b162c2204069817602bc220400b9aee4bd467040038f5e000a003c1ab035210046b940038006001c67081330015001e0348003035635dc06380570372362c0d88d75036e35fc0038193015e01ac30886150cc204d4123919b03d635f4149827108160ff413c82b31b1e162c6c341358266000a034c003016e02cc61a8031006635e46c081f30492091c2f282f5026a0d9a001c0031b1a002c0fd8d8f1ae601a419ed0ef05e3148412441fba6e202bc00a8071000735cc0018fcb1ae5000e6bb81ad1afe06bc6c581a91aea07ec124824726e214341728d8f1fde000c31c41fb9aee06b46bf81a91aea001c05d80b7016630cc61b81fb1afa0c848be81d3112e254419a90a2825f02ec057884100e1002e057856c800f02bc127800b1ae6001c097824b028636246c6901b0a424ce2097c00b026635ca005c24f025e002c003412f849e091c00a80af00e2001a005c00b049e363428e85211b1e01a66c18409015e406c6c082e50742361c30d833d1afd002e12780af21e1001e6708d8d000e444c62640079b1a338402b8193015e143428e85210a3e363c6c18409000e35cc0db81b1035635fc6ba8d77053601d406383a50c4e18b46c086630daa15c42bd800b048e466c0f58d7d04e209e4159400b816e02cc61a824504ae0bd409a83671af1001e6c6851d1b1e14846c184090a32147c670800b000e362c0d790408017338412381f31899001e6c184791b1e14340c98c3505ca04bc31d868d0e120e546c28069000e002c7f2829b052a35fc6be8345095a0bc29b8d373049141066bb8fcb837a049c0a64657836e04da001c6570daa000a315c2f725ea3f2c3158d869f9741ec6c08fcb0a423f7e1d08d829f97097c8208248989b095c6bc4811819231323d7c2611b1908d61fd82351afe4bd46bb81970f5e35ec40886591f1e04bc7ef847926fa43ea408c1ed103608e46c7841326e11ebe12f861b81b24bd46bb8197194a3f2c038861b1b0200546c5835d049211e428687ae87f708d46bf92f51aee065c1278251194a36346bd907b01ae18f40388d8107f60b9400a835d049214349ad8d870c36362c23c87af902204ba11ac23526ce361a002c659201a3e3c31480051fbd) (ReplayFast.packedGroup 6 0x33ea6c2cda70e85360e013801702492d6655b830f12d1183e10b821f00550fe65ac88f287a70304307407387a60fe40394b59867e23624adc95b062646aa47acb7501fe23d2521ca4316b128e689a82d8946f0ce41978a3681df03bc32b48c3a22a230c88a832f147103ce07981669b030cac3044d7f9f0e486c2de85b90b7e173c2aa8563040215726bec5cf20ad3486085811900552ef60988d2087870f0c5de4d7b8baa44f26bcc1e7244932ae2d78caa826b037c09a4d77850a48aa31ec0d70c79002e06f800a9aeb097c3ce4d738aca4b026adc2511f5928762f48a1c9aa7157c73b404580be01122d5c5c90b55249e16689269a9f0b1c8fe4ce186c60db423746319f0e029c1f8415d8aaa107405e40e582ba18c407243e3809a0d941f18388846b103411a4cd58b6e3d1a1cac3951aa60eac1d383a31aa10e561ca8cd507620eb46ad4cd59e4e0ecc6a74395872a3ca224bc49709cd32ae2da85bd0ad93296279848712a131be1bf8491268d31362e287211f7e1a5c2cd87a88f3f12543cf86d90db61b94387917b0f5130de37285c50f52167c3044c3589b2129421083bb07d930ce223909c95f710842c14ab3a4da3d724b7c5df072613cc119851292d71a9436e49518eca385a3e8cfbf0bd6167c3e848db848a081228ac5df07261452456c5c92149210624b846a90371d948a9481989e21412406c4971f6203c6078905508d51ffe57d90ac8fdf04540ab47d58932425a3e7c15b24a51ebe7c3901e8f570e6c7a1478d888e49423b2d1770a091d762f085f08e730cec390470989e614421cac3951e751bfe762843f09cd1b9e1c2838b009a0fc2338c42b1ead141e28386710d311b5663786d515660c4c57a46d5860a0c245b546d199aa46c209ac41302691a7e07988048c6f094417587ef0c6e38f234ec33b23a11a6e2bc85548d330af419582d88d1b4aa416e42bf82b60afa26dc0cd029905e636886cd0e0e1b640bc84da8cdb3ed483b81172085169e10886e50cda169c2834689891e0df48c2468786fa1012094cdf51d2e36cc7178ecf1daa0f4c094468586fa0dec5b9467d888e175c89045858b0a4b62331c197204919862c286008cbb122425d8fb88cb7196c45683291155196e199832d11b518e619d832f13b110162e490ba80131014004462b8c5618e44b74651805a00dc01c8d288c8f41fc1cc463b832e1f3a31cc37912d518b6028904a8c570df44b546298a7a3712313c25f049118960c680490315186e05580b303d11866390859f0a0918567a68f37075e35b2303c48d0726473c7e045878ac63e4a2b8c2c11bf24a222b6d07f073514868b891b88a3f1ffc5394323867e0c8c33e83548a3338e412a82511a61145e26192e6895b15843c64423805209da205d2610a0d1026227930e85c316f41704407870611ba201c59d0b3242921fdc4bb17ad0ef62db85bf05fd0e566a983af1ab90d7e2b38569087d0d0e279873885e3121c8d24293a5620532139c5b921b109c61999322847b16e494185e5242d08ee0dd84ca846f0f1c83841fb80563d8c94241f181a602620d3c569258906662de85b505f901e60d98edc8017162c15a400986be0ef2003c5790832156a002c3c10ac24232001c0051b064de40014005800602c40028ce11fe24da2001cd8d034e000c6bd852104e1000e0028ce104aa069c0328079000600246bc81fb1afa1eac32a8663000e002c7f48d84801700246bc81fb1afa01e43d586550cc6001c00581a700ca363400183bb017a1d9428b812f8a361572003c1f1052201dc00580071b0e069c0028ce100ae0fdc20d841d0332362c6c78d7f025e08ec34f41fb800e361c6c6800519c238a487b4009800e361c0d3806500f2001467080030011002e0038d87034e019403c8d8d000a3384001824f04ce09846bc8d7b001300243088fed03de20746be8d8f083a40ba004c00519c2002c1a04007834e019403c8d8d000a33840018c35080e164c2078d8f205e11046be8295001235ec0f88007049e099c11b8d791fda00c4308887f1aee13946c483b10811001e0018d8d034e103c0048d7b000e196a004c2610a421f52003cd8d0b26069c2078c350526101c6c7800300ca40bc6be829500f20acc0f8834f000a3384001824f04ce08dc6bc86f71fda00c403e86111aea21fc0048006834f01e46c6800519c230d46c181a704e6101c2c98d8f047a35ec14c8293204e0acc6bc824f006207b411b81fb1fda35dc308887e85273da421f423d84e6101c0d38d8d000609843ea8819205908d61ee843e83f7001467083ab088213946c441ada01a08f20d3c0791b0608d46c6800519c2069c0d682b30b1e42bc12b82271af106b60028ce125ba0a2c62641a79b060014670937700f208d41fb80b9016a36340028ce10006101c2c9903d081a363c1598d8b1b0a069c0188d7905163e4c2a441a784f2164c0d38d7b052635e40fd86e71af9069e0d386110cc21a1434c81ad0e120d0c6b941a786c20bc41ca869b0d3a198c7c78689035a0b940d3834326e906b6123919b03590d0e0d3834305ee0a6c6bf42f1800a338423c8d73080621fc6bb429384f220740f686550cc615240978f93050e35f211ac0b9016a36340028ce10006093c13382611af235ec01882351b1e207432e8fed0d1a184443f8d770752361c81e840d1b16)) (q (ReplayFast.packedGroup 6 0x378c3aa47bb840e437c4228de310591ac691f86b08ee7124c24688228d631ac440a888d061a1f72358d23f102a1ac43ee87730a7e200a3b9c7dd016e0d2c35888150172018c00e800f10f60c2c18287730f7614f42bc888504ce1fec6e9833f071620f4723837d05d63b7a401c30b0ee51d466c88e3e8d6302dc1a585ef0bc2221435887510fb91ac603286b11e360e4c3e447f18a921f063ae85448f3f459c43747618ace42ba3a8c06300c21cfe17482e71c751ac603180610cd33914773457d9b2238fc1738e348a87121c70b43db9cbe39021dec5c722d107fe8f889b506762312072c04500be35e40be40458b9e115c86a82e3029e136c0ff82211f6a3dec2df85b90b7a0b1410385f90902126424d83bd24fa01146bf8061015a02dc38c886f029a026484181bd07b61aac43b884d0b8e1c747d78f8b07420ebc25f84bb1a2a33ec0728cec87b70f6c154854287b719142f580630af60f6c80a857c8c8b175c2ec87c88afb1c4c305842b0af9150e2fc854287b717e41ed854390921cfc2eb864487b70f6c7e085eb0bae211a1edc7130c16441a1decf7b05c6088486a85bf250a0ef426d849b0932081c0a785430d561d445f68b89141624341ed837508dd0f6e042842507b61ac433482808ea3053c7bd84db09360b8c11090d50b7e4a141de86ab0bf2081c7ff8b94885f0dec21746ab865a0cbc45b454385c608847bd90d50b7e4a141de84db0932053c2fc8fb50b8a150c2eb85d9244e2b5455d89c311a610941bd87608a870b8c1108f7b21aa16fc94283bd09b612040a785f9040e3efc2a1832d065e22bc1bd88b28a8717e47df832d065e346c459452b8a5643542df811b05c6150c237469f84ee155a2a1c053208d14ae08d82e30a4b0a2c7e141ffa1aa16e47e285bd0b7e046c7da85cf004631dc1938d7f03fe150c15285490a65136e08d82f7a1aa08062df846a83430974605417b8402156a0a7c11b1f6a05ec0d090c70932053a0d0d0d50b7e046c0d0846e855f0dec68d4103855e040c4018d60855f35a479983a51e7d0686157811b1f6a05ec86a85b91f8a0b8c10382c50b7e06841ba805305ee3dec26d92850a4a2c9458384250a161b9437c82a50b062caa292c2af02360b8c7da82f71ef60dd410384950a4a12545548d1b0bae2a92292c5d9061e346c4aa44db80561f0429287f685ef046c1718053055e3ed40bd90d5058a068417b84db0fe200aa292c30f0ea1136e08d82e300a60dd486a85b91f8a0b142df928506ca2c141de89d7164a109447085c50ec217dc5a98b1885ef046c171805306ea0abc7da817b21aa16e47e28207058a16fc0d082f713b21fdc0159285077a2c1c471842f884a021435742f782360b8c7da817b21aa0b142df81a105ed0ef608d8fb5019e076c0c8833d81da136a17bc05306ea081c24a833d15e200ac94283bd084a1e7c17b86af0972426c04192c8867b0cf43e043bd95460cf62ec8d1a85ef12542e3850b1a361ba42cc85d90e0626f419d88cc855f046c7da90d50b723f1417182070b7e2a9c59082af0bb20dd458f82f71a3627541ba84812172425c58b88df0bee0cec7c542f7823643547da85b91f8a2c845538f7b236d0abe08d8253a1aa16fc23741a5840e39a20d0c2c321a904a619c842e814b13cc129403980723e1c6a9405980b2376a039d011055d00e612f803880b3368c0bb816d1b3100e6292852913c63c8419e90650c7a0b9406b8d75056601c41a7907704f20044009804300e6050c0a582f70176103c20a841b025239bc0d2819102c6068402c85550d5613ac25982ff05ae000c6f98de51bfa029401c42ffa4622a2a17bc14b00be45641a2835880e709e41cc833d0a5614a4790840f082a106c039815105ee0d62039cdc5027e0d5c0f381db05fe0ef434f846d1c3606845cb805900e53ac62e78b9719ad01ce0398f4c93a30cac4e84e6f9cde3ac46e890911c253c8602380d720753c6679b8f4307423d32217d32b01fe28e2045c08b085d1aa603a8ff680131aa40044bab81660d22311c5c70b922eaa045c623011501ce6e78f551e4638447a480c5053601ca732cf6308dd397e72f847908ea3c5a72fcf1908ee3c8270fc5e51bf30b0417f445588aa114c0154dd99bb237e4467830f11e137e6185831711ad376644a88a5061a22626cbc3711bf106867298e651b2e387c6ec8e6f0342397a039c03500e52ce68d68b389fbf121c24889849f97095c43f4fad81b60d5c15a41af89de06bc27342538dd21a943798509076e094c2894f858bc63f127c1c32f0656232267fc5f9165d06560ca8d11032e33fa13ac5630a0209d42ab4f7b843a0b8a19ec26306793ab603f8f829c4f06cc8414b8596e20df45c24ae395c60e4c56943f987f223925e2c4f3041e1422269c4ff0a0234820d2c19b034a389a268c4d31d5a13445e24e4585d6391231bce0d1cca3bf476a86371e3d134e2698bc491570cac4554f5d924e385649f8da1841a083c4dd40399c1a381c70a80391b413d1e2428bd89e4f29f42438a6e9dbb13fc1e6855c8a9f16ec2a784b49d9f037c2204e7788e611d471f4e3d87e2218c1f64e29890a3e540c083b49b4f13cc3d446c98912112c25d86c881ef0b2407b420584ea14041024d8f8b8e4c6a6c6c4290b05035606a904c9b1700449964d8988563e126c3c3b10746) (ReplayFast.packedGroup 6 0x405a51cc14d203611ba0e8c1d106b124ce2268b5301d612d2491c9231265275e0579256809b01340c849d58b9e11342e049b5933a255618a8a92921b0504180412382660bea087c123021d237e46f846b08d20e043dd48df889e149c3dd838308e1231627e88c491a7132c0da84b4918b16ec27d87bb08d5223619a865a910f07540aa4885a67611aa43dc33522b51f7608a87dc83ef11340fb47ef83ba1fba0b3c0eb02cd1f663ec8b50821f043c015487785924c421e5c4c1079612ba0fbc5cf23d607da437d14514e921ae22380ff14721172428c2c11f6a16cc16e484d96c60c4c5464849a4820c2455a4847822605423fbc37522991f2e3e580970fed20fe18692428f3f078489c879f26c120f61c28372907315dc05e482d806218ea3f9c5770fe6105484648298b8e446a029c0530a4d14ae15380bc808b046c022852a9047046c85847ff82363ed2203c40700551fee14f80bc8fef42e4235845125911fb6056855c8f9742e4235847108a2113c3e547e595f61d8a3eed09f03f51f5e6708ea28f970e2402692c8881316ec20447c9836648b207ac7d5022a12640ee84e901ea062a007c00f1cc91f1e0078eac88ab003c22a44d3801e134a307c00f0c1d1eee0078d208f43003c5de415d801e05723cfc00f0ffd1e5600791c68f23003c67c4571801e15c23c1c00f20b11dfe0078ff486cf003c1b343fd801e0ff20fdc00f03f51dce00792e48edb003c8ac475f801e4b8a3acc00f1d191d56007917c8e9f003c9784741801e4b5a21bc00f086d1cee00792d08e6f003c93e472b801e40ba38cc00f22151c4600790c683bf003c0ef46b1801e417a343c00f20c119f60078f9a8b67003c38840bd801e02f2015c00f0055149e0078f628953070419a919488870dfc65242b9801e0ff47e6417986fe05e40ba42258ad23e4a0c7c5d10582191a0bec37f18de05e62cd859d225614120bad1d7229105c604b9089031e0eec254414f89f24c5a086c4bb021a44dc7d586b502e249ca086c17502f247fa072c569012e0a3a05cc0d1056902de2e080ad801e149a032c00f2541018e8a89177234901861c0846880bf003c08e810c80330914952400f801e231400c400f801e255400c817d001e1a340a382e2801f0064462817d0032231469e805f0936003c3e4860d10de02e40568849088210ac41f82eb1c5a053a00ec3a51dd5003e00c88c500be126c00c82b91a7a17343ee8e19107a0194031801d001e0e2c43d814f06fa45ba02fc019118a21bc103875d2476136c07c8851107a221443d90e321b9006e01886628033223405b886f0032006c3ac848b0bae17ac38686b700be03e422187fa80bf223405b801900c2017c072849f02a5006e05b888d0036099c11286b10b661a1c33e45b3816e12042d984db02f91a1e343870d0b8a110c38c87368d6302dc39542258036099c358829d016e2234112872b904605f2112c86f09221a1c38686b70e1e089407c867d85c605f2112c4910b8a071c86e87830e721cea05bc01b0d6202dc33e8267044a41dc8a14719a6361f92112c88d108e1204343870d0d6219f414e822501f2213438c87a10efe0cdc2d3882c8e331c3435b846306fa21ea343c5eb0bae214233ec019111a089407c8847090221343ac867d0ea9071e2cc85a12241006e0e386b100321db414e806300be09b4007801b10ee08b438c84810d6200643b6829d0f22208c3a0833b0b8e018402f87f70bf21cac0a680f902361a1c41c472b8d6200643b6829d0f221d0419d82a9110e06f40f3879e8e331ac400c81c70eda017c15480b900ca211c76786e0838f019402f801d001e1c640e384db108e21bc24a838b0f651c660e386b10e561c648a3474b865e17e4456472b8032127c08d80e48e3312040e38fd51f6a41dc6ca80f902361eea0e3c1c702fa213471680650fd9071e358806300be003c00d9327003202e4056874b06121d3c0e386010b220d7c15946458ac242ba306c55f215d14d61ba8f8a829f0194030805f0fae341c4698e5681cb017c030815309021ac438c817d05c63ed40a782070c8a0394395832f223a1d7a072c0e50d61110e08d817c844b1ac4030805f03ce053200cc6b10032093c00e800f00360894152879110ee08a446f820d0a6a3f0c300883907164772112c24f00c6017c007801b0a921464486822a8033214400c84430d62079c187805f00c2053407c87730bae089497e87c6844b0c3c18a8225049e243483b42258f2a071c30085630449110e00c844310d6127c2eb886f247603e441e860d21b9110e00c86b100c2017c24f830f1052055200cc019109a05f4187811b1f6a1f2200cc84d10de122c2eb86b1016e018402f801902fa0c3c38c811b02c605347da81bd088612e425d87ca840304841009098921b003c00d890d215d255635880b702fa41dc8a0490d851608a2414c7c906ae4cca2d9c86b1051089612780ad00c6017c007801b056608942c78518839b159485741c780c601842d940a3839a028c0e348e1888e11f2411c6b100c2017c0ed882291bf1ac4031805f001e006c6db851891a70ebc684481b86fa13cc40d48c5893a211a426c499108f1ac4030805f03ce0552422ce5f1c851f2e6dd87ca9047044c0a642538242094a40ac49908d1200e2e491a68f7722147e0870d0dca1adc3dd47fb8eb2))) (q (q (ReplayFast.packedGroup 6 0x26f43964d5f8a9208561b882e30d1a051c83b85871ef502a60548214800f001c2ab48619aaa21846af47f19c7e2afa1b8d00d06e203bc02786450ba20e143f892b704523f5401490149da3155c2ac808101591fc6077804f09f216cc821822900523dec2f2921c8b67174495b437186e244142a480db03a616cc0a387c08b673ed416f8f310b7a16cc836855d1fa215122d9c5630446418c2ab8545010215dc3b643718fe2152488285d10bda03bc2a282db09f217041b88f751ef50dc627c85630e6216cc1b8855a9d9734bc76883a91d950146028838aa03f0b741618eed20ee16e42f78d129d0f18ac396ceab1d0e371c3968d569ddb0b7c2dc85ef01de074c0f3849f1a2103be07783589a233ed480f41cb9a763bb41d78ef8832b065433a86790c66192c0e58d10a05f401c1ce4ef19de234e41d38d369de30eac1d98ef09d273a4c69d502da05a0bac1738e40a05b438477150279a763bcc1d48ef8a01f44241b94efd93c63bf27f9c24f069e0b3417283190cf6185c801900e803b00747f9502186ae366a80fd32102a53dd67da82c122c204f41804f239e6e35b43d983af1bda3d32757c3af1ee63d32749ceed074a3bca735c24d04d9344e0f38147210204e45cb8e931cd635b476c825706ae091c79190211e01340e5cb849f1ada3abc76c8f011b36188c79186111fda356a393c3191eea19d468187271a2540360f1900d056540561cd8102923f39ac78082eb123d404612d80bd072e14c409a86e08c8f191c299500f9ada0f4c6e7500d8ba23fde14586009feb366c1ac4efd8d660b8a323d07f1f1a191a0c7c2c10ba2063c83f8f8c9def095477b83a91df93fae4f18fea9fbf34ac69683a11a5121fe7f8887f005a00c47ef4ff39a7234d41d08d3681df0b7c077814c9fe3095400ec01d075e0ea4774401d803a3bc27f4c02f005a000a767cceb19de0e846764be7871a37b47d788b91fd210ec76785f1016a10342db85b500ca2f9c1b94d1d85d634726d5c3af074a395a43fc31f0cf6185c43f83d31b55072e06181ca9fd71a340a482e29fd301a4133907705c60d349064fdf806636c26d5cdad075236aa688cd011a3a3fec688470188561c027ecc41109d13f5606f82b287f70fec5fb4fcb8b7a0dca7e0c6ef0d693ebe992849d0d1a278c6d14be787ca3e4a1fdc3fb17cd1c0638085829f570df492c91529f37172438186e906fa3e5e28285a5223d3d8e2138f629ef70d64637cc6f06993d8e1bc83931c512e3e6029341171d1f0e08a87c29eab43d43c887729ea317542eb8b4e9e93100c7df4f218bae122c7df48cf8bae467a466c8cd119d1c3e386870f1e171b9430c4ead81560ada746c5050b4a1182739c48702e905c689b885f01f205c2737c07f00f60a3a0ecc3750fc902360ec808c9ccb0dd48594b4d81560ad23eac365095d1f0e0ee8191012243ac3ea84990f8611c25a0cb41169a492c59a4e5f9666475c59e4e47897630d24d5c42514b91d8e3b1874f034d21d68df8875041a26aa722c42b16fd390e19a83331161233619a832911990db61cd836d08d1366624c879e8fdf12643f7417d892205f22d3c3370b4d07262458f968197032c0e44a1b865a366200cc4fd0031188e0188fca85e7171431140ef85e603ba4eec44f25091f3e2fc87ce8c33171c30c465d8bee19722cbc0571fb1100e2cb84028ae317442b8432386520c8a302c5cb0c0907260cd81c890b7286c42d48e98f920d32467caa1065e233a473c9df067623a2457c8af11ce0cec4ee48af86660cd44574e3f86fa2ae2581c37d06f62c0a71ac09300a938b61608e1b8bca090c17e8e19860206dc1a44dfd891a4d6239bc11b25da4c7a087c10f0e6e0b8a48fcf0b1eea3c02032c74100c9246e48d83370662247a4e8c9d1135e0cb451a49d1866e2742578caf1240a47d26eeca7906622d420b8c37502e12bf65358331168928f651e8afd149d28f6194833114790a4e0ed829280cb1d6401280649b47079c8a38d9b9dea06dc0aa4ab18bb2251a45cc221221922a68e088a9065a22e24f3c0ff1bc523be0f38156918f231c19c833111dd23b60ab80e902a906c60d88185029922ce6ee8d9b1ea239ca44cc8b313ce23b2448cda311320ccc4484a1b94360c248bf4a1b95620c4c51449bd9c4e06cc86882de93534bbc874411d823a0cb419589a8823b26f419b8a1a80bf0474110821900bd047616e82e3023a1d026f9c0af016219f202fc74100be0b7a4dfc9bf06660ca44de49bf95420cb44df4aad86262ab25acd29516b1379601387589bb724cc85c4ab58ad23f0a19ec11503b6064419e818a93cf0cec4f3483f907e2ad26dbc5a108b5368e19d8335123d21ae19c886a9b330cec19b88b89b2b0af40944d91891a124c5cc4b8786f22e1a6bfc7910a5d35d606681909a7b02c415a4d218eaa064267dc455095d33e62938b24994b079c343c35909d21a1c2774c6f815e0aca5dec31515292e267ef936a964b1eec98f4b1f883e412258bc1d5029910e621c843320e52c1e2fc8b0e82470d140914b05862a2a620e8c34503a12bee0e092ba81ab054c06a815083d302c405d81e891670ccc19a88b295e30cc48fa49cf8672453a446c31314ed196e32d888d065e0cec4e74abb80260272554c2030ab12a9e0a8815500863dda552c15102aa04440384aa38932) (ReplayFast.packedGroup 6 0x13c97480f3013622bc1108219040e196c1a3883f0b21100e04d88af0442086407985d10abe100c0ca85850b7a16d427f82df0c5a1d6403f807b0ab204d41f744038136013c58c9237115e081c079865b068e012c20185c3172e3efa2c8c385163208642e885852192164443cc9e30401170e2fc8c3b11ca2c2404289da880748dc8a58b972239026e02785c325d222bc07983471a060e1421d840301363c747878b7526a120fe27884ff163621e43ac45c3809e22bc10380f30cb60d1c4de8d030806170c5cb8ca68b8710ec1c2883f1e223c7408785c308561532681c221043206542b08be709fe44bc3ac4be784ee41c24ded14b172e39a2457c40305ba0b0c2de85b90b7e0b8c08b810901e622bc4de804f25d2045c08483470b0a0bdc3a78c0116ea2e5c7884b7586f60df45ba49bd809e196c58c861b246e2c7441f8fbe915f100c16e85bd0b7216fc1718117021203e407988af009e0bcc67f92e90cb60d1c17b83850876300404d86091e1e1be42c18684915f013c32d82f70c3620fc0b9461b96a602041e68064880703cc24f4173963a05ca17bc5d1032a15840bd41738b8a1824386810f0bd6100c5d6410f989a3e6c5bb40f3809e0d1c08d8dd305be08642df85b9058a0bdc7e292e90c36043c4ee89bd009603cc32384c51d0a37fc6e181731231186e30d8d8485ef046c16f82c50b7e374c10c804f17ce0bdc240865b115d2f9e62e89bd021d22be8cb8b1d1f7d226644c88af02f2239e72188e6915b167c2d284f3115a2eca5eec33b066623c25dac1c71e912ae61d08f12867f13cc2828da706fa2c0c55c833f16612e1e78e8d4b07523c5a16dd27104ee0b6a499c38f12651fc61bd87f09637171c8024b198a7647946a9857325ed16162af85850aa926f6013880092db02bc15a491f9a960e9478b48eda3d222b243fc5f70bf22c6a430c5f70bf22c6241ec3c31ce200aa412c825107621b4241884e90030f345a947ed963a10145dc47d389fe3b447c685788f670f14838474189fe1572393d23909611aae5d4913717b91a7e1bf8bb48d0f17e4593464797f22fa425d8bd88c73394c1d08e5c800f158400345c3970e2ea22a6cba306f22dfa298c6ab0c72238a294c3850205148e5c08b91084a2fd210ac3a51d91072e10a81ca872f02c4159420184020e5c1d283af1e2908067878d4507523c32090c61502420ec41d68d688243355c1d98f3281df109c4b6404f809e44cc077404f8226013a029c3851b163f9c090820100a611aa077c04f03b6044c077414f8ae6053a1e4cf370f663abc6b643979a8e0e846a4404f808a013a1b8c54d0a6d0c7e7c38d0285f3157c2b9868084770bac6838dab0fa6342210ec0ab056504be7f88fde809f04bc11d804f043a0b8c16e81491fd641dc0a2813b058631dc127834f059a09ac12f82770d0e2e5c48f423b853a013a10ec9e3025d065604083c500c9063e69b83a31a6904be02782a9009e22e40c7907718ee0b743a082c3058a16f417182a7053a09dc11d812f04da3a4412681951b461a7c1ca8f870a5215720cac147093e19148a382f9043904be02788b9031e0b742de82c505860a7413b823b20ee31dc3a081950a820c7c6d1869f072a3e1c097431f831e06541719077028e127c18f9146832b063c0ca868c863f19141a682f9a4e206ec2754195831e0b8c09e8147009e098414e88b9054e026416e82c304ee41dc63b8741058a16f42df824f059a2f9c1c68faf06b2389c817819504760dcc1e4857884770e143a79070832b17a41a788730aba0e141e4823b003a21fc18f8ecf10022184393819509aa0bac685418f809e0aa40c7421d89fe093405e8839072e0f2429688730b6e20f20c7c371009e22e44de8523031e079c0e98b971fe631dc032869f054e1b8480892a71e45063e027852311da0554153821d043222e41ac81b704ee063c322901705b710fc209877f016a1fb20c7c04f0a46055c16d85d102aa0d646cd82f90c5a086445c88ed031e26f41b88b970f65148e02789bd04b60a9c1b882191172174424f85c30c8a03bc1c2810905b604f46888c7700ca148c298810321da13aa298c0ad087e104c1e48d128a4702b432385b70a62040c7c385231a2744142ae4531887e49c437b84130a61344612d82a7043a086445c8123060233548e582770b6a324c03280bd07920dcc681d1090ab926f67d7804f11720dc46e28c7700ca1a7c2f785b5071a087410c89bd0c8a0e124dec10311373e1c88482770ab91a7e21d813510e50dc6133804e842b085469c83b11dd508561d983ad1a69013e77e804e81372e045c88bb523462fd2027c09b0abe0d3c2e8804f1dda045c10a9077203e0b7415283590b7e16e42de82c3113626f4156824702f61d6432280990a320d9474342158136013c7768109022e157c15282150aea162c2b9839d220a0dc481c850104510dc67c88102809f026c02782dd05c60b1416181170abe0a942c481e384ee3b42027c1e306e2074c2e18d11009e04242af82a50b1208520f1c55f03c60b742de82c3054a162434f41e38abe0dc40f181d31a26051c2f885b50f0e340a689c55f1f6a0b7c44d85bd1a071e0c882855686e3157c07782a50b12013c08482159c3a3b4204dc37120ee0d3c16e82e30586045c10a8d5f1a26091c28c8d030c8a451c1c2809b0c56)) (q (ReplayFast.packedGroup 6 0x107c34d42e180a60b040278e1b05c22c74027865b143a3efa170c04f0cb628742f5870d0b8a18242fc8b27161e0b840ba8b0883e307c41f642e18bd60f1c88e870f040e0dd47cc876903e2005402482e117cd16f61c78dda867f2f7419f89ea8b2b4324876909a867f2f7419f459188d22214392454b86fe45e48a8452d86fe45a228bc51701790c7e655831e8a3b103c980443588d616dc945436f886a0fd47c88e3c86d744246f6859485bb00a428e4253835603c2079c50101e508061298201123d09ce1ee838e84a73c346a283ab1e2105ce96a8ef480bf017c0b9420187620e8c6a340f3815a152c03f8ed0813738841758e9880bf3c1475d827b1b7d014e029809b02264b0c0ee818b01da09940a64053813616f4029805f0136318407941e396022862079c017004e00a42af81e280a7017c439809b00be014c1b5836f01e5043e2df8fca80a7017c27f805301e715542b184230e81033e13985f280a7043c02f84ff00a6033c04d836504a60f34630843b009e0d1c07981a19e362ae478f40f3963a27b458080f2821f043c04d82692585043e1b280530876017c27f80cf0136094c02783470402452c4b1892b10362ca2067c53d22c5014e1b2805f0136014c129843b0a82127c17b405386ca13fc12980cf00a614b2067c25300a6068496140538b720b7424f805280bf026c087836b019e3df402f83630b21033e04d80cf0b7b3df402f40cf821e033c20e838d0739033e04d8113002e318408780cf06c6094c011841d093e03b43aa884686d702041b5805e88b31c0c202911f0dd211622c8c561262a422402f858589fe0c0e21187b2821f19140878303013622e486c81130b7e16f4932838506e648a43af4551816215e22a5c5510a961f4a087c10f0ba21982087c09b2586043c029c43b00a6153a21eccff1f163002087c481009e026c961811318c24364181810f070a362c7d380ed087a14a6066921e887b14a421e410f8b7a16fc1b9810f1926017a294c14d0aee1d52087c04f04a6043a28ec4ff0b0910f669e85788607026c181811319b60c0c04d90d90b72470c20c853d0af10c0e04d92c30226020402f8365083214742a7843d060601bc0ab451d8136020402f836504a6127a087c43b040e0d1c28e82690402452c974896306fa346c2cc810e8a3b278c294410f840e0d1c28e8269040200748a582e7137e043a2a7c39504d20bda2a6d34f26a1079603781e502a9136e2fb8ba0867f0cd445b42f79e320bdc79983a71e550bde1d683a31e7d08ee11d801c85b7037c15a42c38292040a15fcd4d1e3e0ea478d4195a0f605520b9cd451b7e3a042554167a16e1be204dc5b30c1a026c0b387371172065489f82f700ca086427f8be682cf026c39b804f068e22e40b3914b0586127434685f50be20864134838502e6328c60e83b1193d05ce15f8ca902e50afe02783470142452c2e1865b0bfa1a0c577890f164e0afc5ef42c382ce013c9478c0082e718b4032416789b60cfc45c804f0cb6059c34685f1040e16dc2dc878705be01940848801163a22ba0b3c09b0e6e0e1426d833f11720284027865b068e15040b38207107a15342e18f1316361fb41be84f31685059e02784db0a82026c39b8385067e22e4050865b068e0b8c16e80f902120b0c30d8e6b163a059c0b9806f028a04ec07982db1e260eb43d144db81360cfc26d8f8111720e1435582190a9e186c16f81090b2201947c680ab07320b6c277814507291fb67c587ed0fe1186e2df82c50c3520f608785f9160632d22a7c207009e196c58e91030a9d1fb67c5830d16e91aae027833f1f02136c2e3865b11720b8c16e80f9021216fc30d8b1d0e421ae40b9854f09260df48f484608a9f2b44027927717711536974849312c505ce1c2865b068e05cc9748b751e210cfe027809b093a1264240865b067e081c08785f90b3233fc5818d1a821f043c268cb751f150cfe027809b093a1264240865b11720b8c16e80f9021216fc30d817316ea1fb2079d14b16523e2419f409b813603cc17b82190442340c0ca91c30b6a161217bc2e305ba045c2df85b90b7a0bda079c09b009e0d1c41e86ab1bd23e04079839b107e0864110804b0eb2170c03e807f003e324c268854f0fa503ce04d86ab1f0220f40798385009e0d1c014801709fe028444d85c310f222b4268c207013637a421d8f8101e60e140278347098a23941ca82690be616e416f8f251e260514268854c91cb196c457c5c70e421a5c7c590df1cf921e604d86ab0d1920fe17182dd0212045c2de82c3192600aa355c83d013603cc1c2804f0d5620fc10c82210eb202d43c38399238621e241fc385107d1aae04d883d01e60e1402785d1005213fc86586ab071a226c43c48ad879a114c1b9487988760d1c43c46ab809e0d1c41e80170142170c04d85d101e6432c01384810cb60b8c16e80f90b7e186c45686ab0b922eb2355c7210d722d04355890f1b122fba456c04f068e005c05085c30cb60e3445685c70e421a5c7cd87a916ed20fe17182dd0212045c0a485b90b7a0b0c7c6802b2386324c1cc843b0a7a040a41ec09b01e6013c8a5838d16520cfc37586bd12c6454c4954591804e008c2c8462d804e16461e6845516a5100e41e83c3003e1d6204dc403013622bc11082190b2206542c284ff111e1d622c8c40319fe) (ReplayFast.packedGroup 6 0x1254340ce151cd118b619d86811575153618a82f1092a265a2a5c931136237ac53b433b81b20cec487805315260ce45f78b270bf23c845e6433b86760364316854b0a9918b6029883f06721254483454b853a036419d84810a96014c41f8495140e18b4108859f1ffd22fe108920e8c5b241c19c8a070422021458d8c390bee1ccc8678bda8a9b12545c1433b8a9a439c2a6805311960cec14e89ba8a9b0a742a6870f259e27c22a6c0530e1e29822a5c54b01b217a42a6854b0c5a46a4316854b121e2eb407f8bb48c5b152c0298a928a970364922862c8a5b13cc29680ff0a951d1e2b183d88c5b1d1c45f83390c5a23da45fce690e1e2ddc16b8bb4917b0dfc3c3470f86f61c3c2f58599189922e67348211146d1d1e02980d902fb2a2c537817d14c118b60bc88fa81b303645519001082218b426680b30e2118b624c89330ea5124e8ab88cb1482363c38642f1924e39a206cc0d9092641dc178862d062a225c2f48549070a18ac65c8dfd11d918b654985a9917223042eb85c51e4e17ac3868793117d0bc606c84930b520bc418a899d092603642d482f1062a0a9431588a712b2249c6fe8d95130516a60f38aa3200212642198aa7026623941c784cc85e3124c83b8a93092641dc06c82a5127e29f44dd8a6114de0bc48bb874681b30a74154849320ee22a406c85a9171627b45d645a989260aa406c85a9053a41dc4548dfd0c5a166c2cc85d7163608444fe40d983ce2a8c8008499082203640aa8d79026624cc26645a9853a124c83b88a90b5222e679385c5117a455a316cfbf1cd2167c16b862c91630df450f45a994ce27b452c44938b5222c40228aba85e72344249831506120bcc4a189471ce62512458c04f0b5222e4458831506720c2444a48b18b522344249c92f1162124c0bc48d1a3de24da45cc5a911720c54184894313da251245cc5a9125e27b4458c8b1125916a657f85a91137079c24c8aa32002104406c81728b53014c14e85a903fe22b445c8a3502f2176444d88d0946b22e451a91488b532c0418485a9159627b455f45a996020c24568829d16020c2456288d9139a0dfc07f82110b52131a580c05314de27b45304a3ba35228ea2a5c5a10a9522f6386870f117e0dfc45e40d981b210fa57fc68115f70aa455dcabb245d1dde3bb83150f7d2aee18a830f145d0dbe279836e91b713f446d47b389fe1eca030c44f00c104362fb810c8f9f48a469046c98bee1b22354c32f0f9d06c60c181b0857344e415c419d833a1aa2558c5cd1d61256e4ad8b388c0f175c3034a5d94c2369c54c40eb851a06340c880eb25e528ce5588a5c917b22f498d8a32912f0ce419588968a2f44e41e585169573173c95b4ab1950e05f45354a37940e27c40be89f6946b1e4c4564a1f8926493250dd2971d8927b624983790f0d27ae8ba8a688eab1d3c67d418980221d540c449d581224bea026c1110099274e58a8b09257e2cb239acfd909dd0f6639a83d90ad63e824b2c965062a29324dfcf5b062620fa446cb7d178e2d5457d89028f0f17143c3870d0bd616648d747878d6e1e1a2eac5d70baa22347a849bd8bd24b2a4d6c5e9231d266612f815491c712544714727889a1c9c4ea411f8026047c964497195761f8a48fca9d06562cb2478c5d7062a263a455c1e10f1522a64548a1b067222aa476c5c50e0e3efc35e859d08b6462453748db858e236a472c49920022a8c6ed902a8a53052429448e3891a2f1a460ca37118122fe45f931b146922e624988ac91630c3c50f48af8bf22562456c8ad06720cdc45848ad935e0cec45f489b86760ce44d648798856109c5c1484784d623ba393d0830e4d20fe24a92868117031404546f58dea0f4a41ed2b506263c9a400c92b07262ca23f8c15702a606ac09b47d3878e12b434d8551082638f23c3cdb70c111d7e5db934116ed1c9602987059306121c4c74681809e014c5ac414f8abe053a32dc30b16dd110e4d0898312ea110c4c74645860204f47da457188aa15c230dc4d5218510f627c868085c326641708970880735b42558dce86df177411990db1bd50c0e44e832f12a50bce2eb8ab085c325fc4c58443133d09762258704844327ec0428b7a80cb17dc2fc89d280a701940278e2d00a5086639288f1065e2bfa032c06500a619146e2825d0f0e0192079c43707e101963e9875f00ca013c02990a10cb60b8467f843d0c8a03e430d821904420bcc1818b970e421c6c35c86cb08061fc4079883c860715941b740f391da2002032c43d0ac2014c85086450212045c0798c930606019241ec8f912024374482480197362e7c80e8ba48fe32c3458990dd164110f63e9843c8fdb464c83e818c8fa73eec02947a3884e391221ec053087a178c32287a30c3510f6170805321421d7c67f804f0cb6186c103843c8f4749a43c3c5e305820c0409e8fb0887b0bcc381843d0dd2396c86f8c008ebf046c3224741984632c41d48cac8d3f1a7c5c8473797a22ec42418bf08007367c6f080028e4b0cd419488e2879f0f3c2ad42e185c24284029468380221a0a12ec25d20ed0dbe8fc82ab06dd1aae1c98d7a8d1b0c0409d826c8d07008c1c593148cc3464c7d984b085c3014c3ff8dfd05c119167da80528c5b17e42d08b090a962c3a170c0530ffe0b8230dd07700a50b860298fbb05c118362cd8b1a8b87))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7644d644a385a62a52243c48701b1076615089ed157226f42ea85eb0e1a1c4c30584a30ad2025c31685c303b242da2e1c7130c161c3437285c306261712251c4a302f927b655c89bd00fe17a42e386650e1a127c66c8a310c1125c62f5870d0dca437c15788bc92ab09fc9914205847e085c10240f780da03da243c207090d22f659b8a5a89270624737407f917a1cc424988bd00fe23c64288d971aa51c9695a83170e491bf637e83009187175c5aa8317131d22c64588a4480ff01fc24982a5135922f62f4807f0a8d124e03f85e90a91043658e883f0b8e124c08688c28927124c4788fbe821b39e48738a6f11960434540418980420044115410f8a0a207c2d2845b16e101fe14e82a10bd2043c03f8569156a062404b85410bca090c3f688bc91832ad4135809707a2093c13c849f1ed2310c37a8c2a8fdb04cc3f682fa821f0a7403f810f0bca14ec12188c10cc20a7c41c466180a61f0c41e86650e26182c09982fb19aa198413f89550b06109c4764955a56628f47df48c1918224de02989bf0cca1c3447691d724f124be1bd88ec9183043c12185e500fe02343e488388fab090c03687c9260a04543e581430296472c17d8cd51f4a1cec7d991ed0faa4c0a3e4c11502661f2417d408d822a023241cc5630e6220e421e407f853a014c03f810f0bca090c0bc85690d0622e445ec569087a15dc3fd48b9907a199438685c7026628c417d8cd50cc222ae13f86088ccb46cc8ab417980a620f406c820711da05e4332484982660bec83e8154903320f416488ed02f305e4888466f82662c5a332c83d1cd101fe029810f0bca14ec12186370ad2101c24c80610c7201fc04080b3016a41741a48399033214da31cc49900c218e41a4907d0266090c8e5815500da1cea31cc2430d1e37c41638b24880f15a4518912f137e179443b83c304fe124c2e38fbd23650f0e2e7844d0786353c3dd8406834b014c51881a48c6f090c0298637093218e40598d8b069222f231cc0d9043e085c103805305e7149c2348375146216f4179463794620b2606c8207137e39a2087c5e90542150207bc09502320e0c02a40b7870221cc1e2900e8057149c01582c90262042c98980f68057149c2e7802b016e0e0443983c52212043a316c62d06262a1c53c8c3314d518b65ae8b4518662d422e1c7130c161c343728b430b862d122e2ca6b14d2170e0ec881e8947014c2ea89bd0bd61c341898e5f169218b459d446385ae118a243d0df118e39a21c3c053146223042e28313090d0bce7c5827f8bee462a11ec0470715062603e8023016a062498a41c5818607120c4c189071506862e1855482f705240a590ea82bf013c056c0ad053a2aea056c49502be02b4856833d03b60bcc15388ab036645020afc495015a0cf4424815e82c31c843378b1a82bf02b408eca3702fa0cdc45c40ad892a058408e8d99015904762b28f71064e37cc08a81db0552062c0768a38815b15840b08495232e04540ed818b01da054424085eb0e26182c38686cd0cca1b94910814d20ca0564041838713ba1f6c2e785e9103202ec3e481cf02be01a41cc81fb015a278c135825f023a0f8c232869b0aaa05ec2b5823d0afe499a08ec1150c6e47b40d0863909460ba4137811d04fe273240cc561011e062c2e78937260e0dd41f188190aaa05ec41c85e682c32bec0b084950f3e120485681e1228206ec7e6842124f644048cc4161892a076c0b048e98ac20f044748aa882c312543ed81610b0a0e2a0b0cafb02c123a62b083c108260fb20b0c49502c223a41ac416186b212543ed8561262a212424a8107015a401c7e98c7302c22c744d49233125d106e1cc8f7308363f3249bc93703150fae1f591f292870454910818b07d624de983846e8fb7044493744b38aee20e40ef808f09661f6a41fcb89062a2b22259c08f032201443b441618ac20f1c256816110721a6a0b0c3c702c212ca3dfc02923191afe2fc8d808bb322ac4b88168892b1254197c5e9065e2d6224ac04f092a0c242ec8f270f7e1c4441f45d9892a0c242ec8a410d7e232a24ac4951eb22aec51788d906720a744974933878e376a24acabb0fc212543888ca515a2120447b492f945e4b3c4e648498bd22122496c5cf20891816279860491f70aa48694495853a22a219dcfe71dfd036606c849500a60cec18b899c892b0cec94980d981b22d9419dc33b20ee1252316c5d71ce5125606c8a310c5a125247bc37d0f0d23b64758313166222c459948eb94aa22c452b449581b21254460cb3b062629823b9ca4b1e42291a296c8c50a7614cc2048590892b0cec29687730626208c24a8a7c917b37c4234477381b212545aa452d8a5a0cec06c907713da29122e2ca6f1e4e22f2296c0d900a620f4387448780a6121c24a8b3c890f171445e8487148e23ac2968b4e8c5b41dc19d454d89f21dca19dc0d906762d6224ac48d0e1d0c36186830915590c36523830d14450cee06c85e9065f014c36840d98c5a41dc06c89550676267406cc62d01b2125483b83150a9a0cbc520454d8c5a41dc24a83151195125631680d90676225c83b893e81b318b483b88ed062a298424a80d90c5a41dc47683150a9a230454385c525711536152854c91db0cec4ba88ed092b125438748ed81b20cec4cb48c18bf229022a6c33b01b218b42a690771516) (ReplayFast.packedGroup 6 0x140c85982411496291c52481c9149d09062e38211059e27a44f089e50d9226ca10fc22b0baa17ac38586c10e26182c07a8115062607641ba91ed2166111410f422b803205e402641c98856072210fc1f305fe3edc0d341f38fb20c4c28f858283b3013400c81790baa17ac38687130dca182c40f81a713d2084452641a786262a148838a9482f304544ee85e5011a090c1c1873b1c321a3a026c019009a05e47dd872501b2081c44c8e68834b14ec67b4179809a006441e88ed24461c3a026c019009a12640bc80531046046c940847082f3013400c817901b2126419d846908e2113c3dd81f3033337c49868cd482f3077408a8d750fdd01363ff804d01e7173c86540eb822a14ec121826d0a5210d2046c2430bca03ca026c0190bd202344df80eb009a265491e85d702f101362f2824310ee1f240cc80f3034a11940d3804d02823eb417d41a79fce3e9c08a85e50b9e1e441c48f5519c243e429b8755056a107c06887ce834b045484b81571f5a37c20ccc115019a14a40c89097027e3d9a079c11523da11c42df890d26920ad2075c8bb0591023600c85d5137e17ac38686e5090e045415a8f79269100662d9801880ff014c461401981e601fc00c829d03ce0d641518345011a17940d2819901b244e43e181a7051a0a1c075807311b6145c0888454833315a47378198834b02342f280f300320a7403f81e706b20d140c4828b03331fcc3b6408d81e6006414e807f054a079c1ac8345054602340cc80d90f3e44e43e184810eda28742f5870d0e261b9430581a701d613047e684210b060694342881e834f0e1407290650c0232dc6418c2f04ae18aa0ccc08d01e6006415281e706b20d142b48e6f0eda10dc275903f082e0fc41428558811b03cc00c81e706b20d14151829d0f7e062414582890e22025404680e58fc618042d88516812b10dc8ae83f4811b09042d440198032066403f80f3054a039404a85e9001e20fc24f81a70ad202320d3c5e9093e20fc1c2843b1e6e3d343158685062a109c475408d99ae1802007c1db224a173c3c29221022a0234048828511b6149c0078a39064a0e247aa8ce105ea3a8a00cc0f303320254072817d03121efc03f81db107e0a8c0d387db0456006412281230965069e0be807f054a17a4829843b209a127c30a417d85124882083d06500e2011c1fa40e580fe17a4072810703b20362086c2570de9041e0cc80e5107e01fc2f487bf093e45744f183c881cb039455a80d881cb173c7b481990f7e02542f285cf00fe0a2c14180e5089a47ac6a7822a81cb13e43f983ce812b02540cc807f01e60a942f4849f034e04340ed8107054605f455280e521d604ec4d291190a31043604a85e9172e01fc24f81a71db2066407982a501b228742f5870d0e261adc379810d034a087c18a82510d5629e20d3c5e9012a127c5cb819900fe1efc8ae89e31e4505f6519831505c1041e0cc80f3143a025441f85eb0e26182c0ed8583084205f42b480e5012e43ac0d38e6f031a446408381230eda0efc0b4417d82fa090618a8442843f228c49d898b13ce25fa086ca1d107e17ac389860b0e1a1b942c18421043e207c1ba8f990219087e50e883f0bd61c3435b8b051142262449c89e712f902562e780f3012a41a491040958a4a066407982a501b215a47378095134a0c5454e41a5977a267a04aca1d0ad2238c2f5870d0e261b94305857f0b0615ac21081a5103e0dd41fa827510e61eec04a800e834b2a6418a89a083330a74079417b8d7a477a030c5e509320184462921d048a237a079c0f3135905e62f587150dbe1c4c305870d0bd2256c61b92bb055e0b4c1a98d8d149d05d61c8847e81e70a8407985e5048621dc03f817502f2077489387c302f61f6c3c88ae51f0e1c7c844417b82f205d43e1838502f6087c03689d482f703cc0ba8179224e1794121887700fe1e446bf8ae5083a19843fd417982ea03cc12185e5053e05e445c883882f305e4121807f0932018431c930f01660d240cc41798c6e05e20bac0f30bca090c43b807f0bd205d40bd8569012e44bc0d281d9893e2ac47b441a58bca10248f687dd0c6209020bdc17501e601fc49b85e5048621dc2049305022a47b47f3817b0faa09b20bdc5cf0c1e1f5c1b3417581e6179412188770a1a01fc13c85e905ca26fc0ba849f034a3c04127826d1db201b40f681250472384432a864f1fb905d60ba80f30486101a0bac0f30c6e2062079c9ad0542076417980f3247a1f0c45840f383b20bcc0ee816b00fe09e412787c3107a05d42b4809721d61f6c08385c301e605ec449879b07161d3c3b1836908621a6a079c1dd0fb6093c893816b1e6e100c3cd825f0e9e1fb4079417583b20bcc3e1883d0baa24bc332870d0dca207c45e817513d50bce2ea81d900fe0bcc91e848d0bd61c3435b83870b8a0e4c3168a4506fa150a316c49900c21eaa2e2c96506260c5c49c438781b2081c4b842f38baa076403f8279049e0bcc1e88569070e01ec0408683262a0fc424c83750842153c2468dcf0bd61bd43cc454f8f4e201a1c3c2f30baa0e1c41e86650e1a1b942a785c386fa49e22a7c81f118e1f421c3c38701ef087c07b438783b2081624c806119f21cec10242f383b2036410b821f070e12641798023015602d46c5839f087e153a179c0d9040e076424c82f283b3)) (q (ReplayFast.packedGroup 6 0x1704280802a80cb28144f78d8d142901862e3921322d22a5a00cc053000e018400c808d1432126c9048f8106ea488c03285c722d2284a046c1152172126c50c4061822a014c103806114a20234323887f1bbe2c6c7c586c30b361694279837523da11c4240804d01f5023608a833b21650186029833b241101367b3812708fa2f6200cc11500a6001c2e38019090211c485c8375009a4724528887f00c1013608a90b9000e48d4262805314a2191c43f9323009a1be454d8a891b1a297a00cc053000e00648e4808d10fe2a7c2e380532392294438186e92426084486f80eb01f70dec5c6408da392014c52881150b8e42cc1ba8cff00c345a490980eb152d006691a805300321314528864710fe4c8c36c804d15362a248278a5e809b484c10883751db602342a04019822a171c85c90b309360dd45288cff24262a6c5c090c2800f0064003804d0022008411490770eed01360308019000e0134008802100a608b489c80d9227e44e4059808111c90186030924500c2001c00c8053009a0d3c12782e501f6014c03e80b50166076c0ef811c80c3001c00c8c5d0fd6014c3bc88711e42214a026c019000e014c0268011004208b489380d922762d32026c053000e07ec0e4877b0922014c0e4801903b2013403041d9800e014c0e4877b0a9e175c2f5870d0d6e378c07c92288393001c0fd8c5d260a072438681d90916153a0fdc80b0f5907662f585d70a9d072600c88bb12a9071e12191ca800f001c02781d9000e071c0e4827104e6071c0e48019000e07640fd827183ce2a8c800849908222a9c09984cc839307640e48019038e089c06c824104e209ce79383150e0909c60e481d90032071c11380d903f6090624c8932838f001c0ec8241038e120410fc1e709d2405c208821e8483001c0ec81e7038e120427484c1098614aa0e3c1d90032001c0e48241049e0d3c0e342419546400424c84110412087e0f384cd024604cc4cc42099546126486782731bb50766104821f107e0762109c21102c1076600c8209039222a40ec42098412087c9224209843e093c0e48007069e00640e3c2e501f722a473481c714de1ef43dc89bb0632232c52087870426082433b85f906ee180c07d8f48838f071c734421f91c6072400c88a91cd2081c49680d88393001c00c81c9043e1c443cf848103f508c606f80bd08660aca0fdc1fb14de29f449f837d0bae368468d41fb862a249c4c1898f06fa07ea115c3c1155105862e38160843f001c10f8481039249140ed8115233a488210fc1c9003226a40ecc2f10d01072600380190bd2076410f879f215a12041a28231163a26a411581c924fd08c615380bd0f3e0aa41e584c10b6e16ec2298fcd0572106c218840d0a5215747b6827703ea302c136421f83b2491410f422b9f3629ba10fc01903b226a4734821f038f072416b89fd13ee071c401421f951629f452085f91e41076600c800705521c440ed8115031605640ec88e3043e08ac0e489fd140e4b4c50b85d71f8d08ae5458a7d1ea62a7210fca0103922a020fdc5d71a3507ce08a81db0fb6062c0fd823f024605a20ecc1db022a062c910844d2166073c1f1909b13ae132c4bd841f07d62aa20e4c337259d069e029866c80c300644de8060809b26f418988bb009901fe37286b7230901869118e691d1e013647b8a6e800f001c026807f1f76018495a8053003217ac38681a712d101860038053009a018418b870480c3006400380531f760c5c448807f00c1069e0d3820d1cd21e4c47341a78f26277a030c8af1f7d01363ff8007800e20f4332915f24f1001e0038d7d0099001e003923d0bae072402680190bd2152424681a700c218b41c985c4834f17ac389860b117617a44ca822b10ea39a2003c019009a17a40d3849911be08fc31c854103b2013424c88df03ea07e4003804c83b309b4037c06f0569069e4df82410baa17ac38686e50bd2150400c81c91176171c0d3821f115600640e488bb0b2a07cc1088a4d1496076452341f393d227844f281d98726331c79041a7937e17542f587130c161bcc38686e5003222ec2e381f303b2081c45585e90a82069c279881f07260dd428990cf216608c40a4826c848326fc00c81c9117601342f2824310ee0f0c1208271259e09fc3b942718bd227844f289b30bee3c82120c9bf003222ec2e3827f0e063efc30585d703e5072602680190bd204544ee81c90482089c91e827110ea053c2e2854707360e4c766414f8bca354c7c3814e84e303d44df923d062e246c73485d70bd61c5436f870d0d9a03d42f489950aca0454138837523da42cc2228e47124509c648d87d0848301340e480f5137e045400c82e5049e09142ea85eb0e1a1b94138821f137e17542f587130de61c3437285e904822934523831909e60e4c30386750a260a647f68eee848308444f484f3103e3994120427181ea26fc2ea85eb0e2a1b7c38586c10e1a0a1c18980f5137e04541ba91ed21661114366856505920abc2fb8c3504e212ec4d842af94e60abc54242c994e229fc157c2ff1f6d0a1e2f5870d0dca207c57887d0848b04544ee85e5048614ec204930f10ee13f43ee41c9839226b2115c313062e441c49d41c981ea26fc00c822b0baa17ac38686e50392087e73490df15e1076686f81a6839308ac00c80f5022a17a410f81d906ea) (ReplayFast.packedGroup 6 0x25b41a4816924c60bea02ac01912da0d2417d82fd027a0b1c13b805500ca1cea05cc37d06f62dda032c2b50aa23b7202ac38500a900ae1bd8b848033006424c802b00971e7c104821e805700ac6be802b0542006401584990b9e001c025823f048603ac05c85b70b7e113422785270ada1eec036866f01ee019205cc007003200ac075804b0932164412f80b90f2a03de21986e081d7098402540b98266221a032c4cd1d8a02f2025c04b00ca12642268cd5026604e494d4065809603ac03280f5093202e2075c0f50932051409d84e909de0bec0dd84330b7a133205cc053264a45b41558849017a2aac075406589321794296404ba64a014c07a916d09324c7c3a98471089e21fc19d838900da09b429d80b880570064015804b01ee0812025c007003200ac02593250932014c3e1854122da019408c81010052085c7f392af034104062e3852708d20dd42de887f22d22e3495c8c0280cb1264029931f0ea611c4227887f06ea4a9c1c481991c1601b470883ab19f9012e24c88c50486179414f81c908d21644572907b109220e2015c01900ca126407a86390056049c025406580ca0062075c87f0171019607a84990b7a012e50d82b48057126498f8179263e113c24c8471071201b47bc8156803300ac154802b053a006201dc5411e9d006601d8019000e01947c280f90b8e03ac09380531152012a075c561021604647c285cf023e0f0c67f85310b0a03ac323871b0a9a0eec3658445094a2fa2032c01900760464050802b1f0a001c080805300ca22a405c4101834a3e1421d8523020100ee01582a9007504167c18b2e807700ac14e802b1f0a001c01d824f05ca0d3c18e867b0c2e006402981050a8206c426286471c2604c476d81b504ca35c20dac3d3200637420d8c561089a42ac1e389d71efe38f2082c5610bca090c091843d0aee14aa01dc02b053a00ac7c280190876001c291803b0202150432384c51e9d040612782e5069e0c7433a8fed0a1a090c32384c51df640c411c8f0903d609da01dc0070a4610ec12782e5069e0c7433b8fe108ae014c859833b034a15040808e0d1daa36bc16a803b020906962f2824309f2048c39341a182321eec39d823f0d1902de22780b680572ae401541998b8e3e2c8b482d7152d047e08c85cf0702119c39d87a1038d03ae0f883f2805703ac6be802a820742ac25682371ed6275c0da87c681d700ac00380190206014c45d811f033203e47c2804b90fe012c10380eb1431066600380190056047c08180530332126c235817982f2237a0ccc4c51176171c43f86470a8201843818e1306ea1ba423884810262437c4888bf110f62d9a098c20705ae03ac4dc411f8206047c093c4d30ac21f4a08fc44d00a622ec85c89dd08de126c1cd83750a820184663811da5fe301a081c5e5048621dc1e180fb00a622ec08180f910fe28641098a9e820703ec2f2824310ee0f0c02988bb0b8e21fc38186e90392286454f846f04220dd428540fb89363e02015cf850055012e2e387030dd2437c0b08a96805700640038053009600ac9a1804d01f60196032891917f228645ca8207085d03ee45d80b980c202e407d402b8096001c00c80531176013408088bb0b8e21fc01580b98b8e1c0c374806121be02e41bd89ee805700ac5f84101a1660dd419d873300c2019648c8a9f143222fc5ca404d8bca090c0d2404b8032001c02988bb009603e40268541020221fc03085c710fe1c0c30586e90876131432380651e9e02e45c08161153504062a081190876014c080833b045a07dc86780291d660b0a080c54100a622ec093806106ea433c0a482b501620e74081404d821603e402988bb0486040443f804d040e058454f404d80a6090c08e404b8876006400380531176171c08f82070676012c85984c50c8e21fc38186e9009a15042858f4f1ba2437c1eb8b8c809b014c45d90b30c8e081c2e390b310fe1c84362846f08e21114240860d0099047e00c800700a622ec2e3811f0a82049c38180610c160dd485980eb00c9049e94f8c8480c3171c03091691421047e0038019023d02e610885030f52297a02ac0b900a9047e2f2824310ee014c08ec1011176171c43f871b0d96191c262843b14322a7c1088ed3170224545fa8bd5165640745f241018bca11347e184f916a63e1c1b840e1822a126c3e540199572014c00c9221023a038482d802503f207d411b81f281c3045408e89dd00324884049873b000e093c172834f063a19dc7f082a9246a05ac08f84c50c8e07cc0708131038e150476d81011c25047e08a81db0b9e073c4a18600823b006408a81db0316488406681b1054e25ec98391ec80572f845c68bd1084a197200cc0190056001c08e8a188057001c00c802b024e066422885bf0b6e014c9118115034211c408f823f1be22434979818a839316fc7b3930d0d1d068658e87f6823f416c08f852683332c740299223040e045429a846e824f066409381790a4d066608a806d070638d20bcc23f0331049e0938245023a21fc0298a51022a11bc1ba8060824f0474029817901d5047624d926511be08fc3e483491be103ae26286470a823b6c1088a9e8057045400c8053000e42e4859849b06ea078c67f802b048a0182015c019022a42cc1c1844d02f200ac2da808d8ac242ac1e381a0805704544ee873b0b9e))) (q (q (ReplayFast.packedGroup 6 0x11ec2798f57076e11fc3848513097e10b414c80008473123c0fc423794de0c445a4417982f207ea0f9c003130504067c280031f62120408081f3174e2a2c5e3822d841e3eaa0f9c95312f224d42fc823682033ec4240810103e608b454e891f041e07d211bc32b1f3508b67d8848103f107ce7d884810b9a29bc10781f306562c3a0f9d04516ee0dec0f94101800626940018101130508a60bc911e841329941888b3e83f7447c2d2882883f30df43cb842b0d424cfc1dc41cf8b8e05a20abc1570bc6073c2f841d9814a1aea0e7c2c10bc6069c322415783b2073c7c282171f46178c2f88481000608a410481570622171c0fd8333034a29ba0abc1f916920df47d58a47169e0cdc0ab42299236171c0d28982843f25747d5895e842f000c158420984120c445398fab14c9082659f82059f562d2a0fdc9b11f5626ba0fcc9df1f5627820f9c5c702d22c1c7c541d98bc63ec42408fc503b207ca0fbc37d1f56142c93a8bbe83e7013c0f989a903eb171c0d241f3809e27445838f8b06f6375c5bb41d9809e073e0018f5c834b0df40b4411f920e03fc5d3401d84a2007208cc007039d03de8dd90de80df158405883c1086238f200cc37b1566369a001c053000600643bc829d0032014c00187790e8a001c5189127260a03dc08c837d00dd046640983310f6d006600c93250006043e003888e8033000c05580b5021e472422080070032020403d80230022014c08c81f307160fbc0d2811f1056206c421411f83b21f9c2fc842b023d06964198865005606920f9cf85021d04662e387b510d2220442587f509e617e415e86c910ae317441b837d03e1043e00180070032220c02987b70ff2213c2ed84f30b8e17e415e811910b2317441d8825021d04662ed825c803318a4447400380a6001c00193250032046414e81e28233001c0298003264a046400c413186fa171c7a38131143107c624281b48393171c7c5872105ae1a5c35c8e8c80ab13cc0e44019800e00640019325177233fc7a38f9a8007000c02a829d00a626a20f1c1cf13720cb451f41cf866e0cac4ec41b186fa073a093c447139d0156001829d0032014c02a8127036207661be81a4824f014c5378bb313ee019610890df0dd2019202ac019000e014c2e3838d172e2ee467f87210d72454c1be8a7b19fe049a026c43b070a127c02a4003800e014c026800323920a845284131842205a2026c04d06fa04c2026c003054201320e7c4f312a105ee04b88c103423d0a026c019000604c48e48007009a2fe4029817b00a6055c54f41318032000c8e4813082332a7c1988b6e80070064001811906fa014c07b41c984222c6a08cc003003204641be8ba708562c1c08f411980060df400c8bb6821f111c7b7880280db183c0364003823200640018053039218a408741c980a628f208cc003023218a40d281c9077a17e440d8b1083932f0c2428f951f36071e35d859f1ce906d622385db0b5506c60d8881b178d06c65428bc3140608447d541a58b8e05e439086b90e061ba428285a523bd06867c3863107e501b6136806d0f2235fc90e8533026a0d8c3d74119803204640d08ba708562ecc5ce881f091249b47ab41a1975e13cc0298a6b0a0a1ba48058b0a833310ac90841198c52000a032d00b161d000e00c8053000e000c032811902022a241988b5e82f7171c956873702d311642cf85a100c344ac28440038032014c003800302622fe40bc848f00c104c60038bb8800704c40018019000e05a45fc80190b8e05e438186e9172e3e5a0bcc59f0b421d948ef4169974a10ac5d285c7173619745cf84f90392040a0abc48f024e207c2d0817b0dd504c60038c08824f171c20282d708b1047e2e390c282332d1c1988a6c80cb2dac1988a9a8007006405c80650032000c037c06f0c52014c087c0f7021e206c0808bc6821f014c0808b5b06622a12080c42b0f2e1e3a07bcb49066229ba037c62900a62bf46ee84851c2e1aec3748fab103e128a001c0650032000c314843b070a03dc080806f1f15040643c8cb080df014c2e387210d721c0c30586ad0dd20ef428284f10b4a04042b1810f08c20b5c037410f87b22dc2080c50509e21d1c08740f788760e1407b8cb117262fda07bc5c70e061c8437486b9103e2f3c7ca8bae81d742dc3c740658032001c96383850876148c03285411e6501960038019093e0192030c5c70e061c8437486b9103e2ec48c28a968007001c00c800300ca02e4029922301d6379c5cb8cd900c103ae7d8854080df4b34542406588760e147c08055a58e2e5c2918f2e80070064001849f1b8a090c240805304c602e402a405f9d7e3b041d48fde80ab488c7b6831f08760e142e3874122d21c0c7cd86e914d2131c4f940038032127c6e2801900aa014c45d8481070a171c24f85ed0a7a017c0a489090296050c17d83011c4e02e40018065116a207c8b486eb0bf21a9c4e9405f8032127c2f6853d00aa099c4b6809f10ee014c45d84810b8e0d240b182fb05fa04f40a082c704ee017c01580eb01ee13cc30486e90c162c6c36c8a5d111a1d7c16b880280bf014c45d8385049e171c001806500be23cc45a835118ca45a202ac06f003201546e2849e81ef171c911870301d717e458140658a161b9437c86eb0d4e3e2c2fc89d3171d015600c8267093e17b429e887700aa) (ReplayFast.packedGroup 6 0x2eb45c58f6317f902fe2fb84a8816712ec22485db1f6e0e4c36186c51f3e1b3436d837518690086010800117dd02ae0008c0080430004549802100022f34506833718021a1c790409596ca461c5494093882a0572048c48f21fd00866e285cd0042163c300408fa0ca01ee0a4819080433ec424085e300023f14003926b0d0e00845ff8bef0e0200f630d8bfe80432fbc8b38bfe803b109c5f54011921e2a4c07f8bac800f17242e58a6680071d3c1f84001800600040874003802216cc00e85e5000e0044160800300423ed40d391cb05fa04e409e843909dd008602782b0803b00442d9807a800f0044047803d11e2004483b8fb501f2000401080071f76046c1038cff04320072047c03d029e01ee00080111f76001c010807b040e33fc19f808e807b00447dd80010022001c0488fb520ee088c10d80930212046c2b891e70c8e171c01e891881270044048907704463ed4010800302124024141828b1da102460108216811f2c6c2798c0680f741dc0084021809e004200ec5c716361c842d284f30d722ec439b845c802300040018007004201f4008801f00f61dc43db8189041e0c4440987f9003a44e40f3874300b203e4092869918ba4004335885909721b2c0ad84a7109d00760038003000200843db87710622204c0c487b70ee2083c04782a500fa1fe419580b5016601ec00e81db24422e5c0ef883b258e045a00ec2a5003a1eda047c86d016a02ac4448549088210ac76a40218002001c54f80030002463c01080010006001c0f38cff011e0a94388835905460d140498549012a0244145828901c90256152820f02d2268a049c02103ce023c1ac83450002001c67f8003020a1c441528549012602443df900305160254268409199063da40484093841e0b5c4ab88a5131a260422384850e95023e01081e7069e133c0008003000e089c9558119215a074407a823109d6023c2bd82ad0cfa1ac426084170fc617646b9809307a215941c5860111f6080c1ad8c7d190e31d428682950add023e0b58549072e0acc74b809126da02fc04780a307a234c46d98649005a4d7a08cc003000e000401081e3023204c45dc411983ce12645519001154e104409988e5099a09041c74091a58e0e147634021800600048c78001000e2a7c01080010006001c04881d1054a33fc156867d2556078c07e855f0f062aa41e084d081fb0ab40ed82a5022a48847e1818b0aca04644bd91ec812300840008003000e0a9400ec01d02ae4aac67f816116363e2c2798091258e354c8f283c11eda0ab4091872a81232ec407f8910803b055c9558227143200740a78546804300040038021153d003e0be8549001d008601080fc80470dd43b440218042008c0488007000233fc0ed8003034a268c595820f06563e2c0b091810d3d06960038001034a0cac59741a5800e000c00081db19fe05a41078f8b02c203e487592c682d3171c4c0895706561afc0e486f906ea0dfc3f289728123076c9108fa50f0a024408c81150002000c003846f0a923f9c291843b211e383416b8ed482333d9498340fd8002000c8c740238002001c0118cff0b8e041439086b90e061ba407e89050d1223e207ec001000e041400189a7041e4d740b04023800e000467f8001000e008c8b585c702c22c6c7c580f90b4a0dd448c90b30c8e00f659786a917d1008e0008003000e083c4d34021804200040038a9e8043000c15880210002008c08c8007000233fc1a7800325560b940b48ddf02d6171c0b0870316363e2c01e866709ea13dc27980fd18121be432f827d0b060a047fc83af0c3e06b412c40fd863a1dac3b789810cee03f430141698002001c50c40238042001c00080030045055e6d79200825f03fc4c04023a556171c0f18cff02c22c6c278812f22461c0c305866704fa008c137857f0ad643f447a412f93ea03fc45b4021800e000454f80070002078c001822700422862011cd8d0d3a2412010d2ab0a9200766428213242603e41ba90b3098a191c76d40018bc617c400e8001009e178c7da813d175637e200ecf85000600040c480b50156008c00880211b8a01c41cc838b02ae05a47d182490b26007409741698002371400185450e6208720abc74d0eae1d6c1be91530d761ba426387490ac6124a000d3250001045e2e3816903f608342fc89da8003178c00180011f6a41dc03f81170be241dc02782071f7612040f982050b8e055c2fd81a483e71ffc5d341579f363eac19a88fc80ff178c7d185f1027a01fa08bc5e30be2055c000907710a200a47da8117021203e43ff8fbb0bc6000c240813d00fe15c40f981f7176e2eec22e86b70db2245c1fd931883ef41dc10387ff03ee013c7dd842b0b8e237426d90c283e741dc02782070ffe2db40018b4903f2087a080c07f027a15142f940a58906260a03fc2c10df900060ab85e300063e140808fa30be2120400082a500fe02941be81f314e62a140ecd1530726176c0ec41f386fa0c445ad8b4b178a45dc8a940a59326206c4c2407f841225e2000c1f300fe000408085e30be212047d1823714fa0df48a986bb15320e4c2ed80a4846f3e8c1888b5506fa0c448a986bb0dd22f145b441f380fe00047c2823680ff0404152815680033e140808fa30bc617c424081f300060b9449f837d00fe1a8436186f1131e268422383930bb6)) (q (ReplayFast.packedGroup 6 0x90c11a80f90be216d42db875d0b960aec12081ad08d62e9c132cbad09e61b240468ba0835b090412181ad04ca2e9a0d6c0f904ae3ec43ae85f10b6e08d42fa846d254e0c940d687f1027e098c134839305ae3ad41758e2a84cb2eb400c8b7684bb2dcc00c8ba88483095c07c824084b303e49054257848608d42f885b901f20b7c2db846b0493260c1838a6e848703e412180ff0492054448142498be216e407c82df02a2115c40d8010848b111c549896f1f82477a121c5f10b7203e416f8a7d10362a4a120c8470be908fe18389a4846f419440742358be216e407c82df1f6228bc2db823511b203fc2358ad0846b03e40a8cfb12252076c0a881b7069908c651380ff11a906b67d881ad06b108866868d6b08f2357210fc29d1411007e09b8025003e004c6f2421d980e00040af80908433271c0af89ca842f009400f88df13fd04ce000813315b5084e00086d0841b000444540ad815a26b2105c001065d058e0b18a9a800b15dc002420988262c7a102c49d264a13bc27481731eee2a9c00988268407353412a8ee6818f1adc36680c683f7000429041f990362e9a0fbc1f7000225244b0893483ef00048de8aaf062228920f9c5cb23c5077e000830715e9074637d857e834b088448041a3985e067e66283a5196d05a60b489ca831b083c92d414f829e28b20bfc001148505c69978929123a08444a5416f9eba2674506820b152505a603f8aec81a7063431280d30349058e54781692545042600086d4818f11240b840a982260d1c0d380c725c23b8c0548d4b028a04ec8168e41112a04240b7816300961d84811416f9d0644b43948c511e0d02a606392e101f20d1c0d380a9037a04e4840902d1c823a0c4a088cd112a3fbc1aa8f8f0d22185c32083d302fd02a60338347034e031c9708ee3059a3a94054816f0bd237640aa908b225905be06392e1068e0b340d38ee31d4a02a46e083d30c2e19ec0b7902d063505be97083471b82422c89684ab04f2408c82a40a9a00647ec75e82790152188a063c347034e031c0d1816f03be04e40cf416f834e0d1c0d181d1018e044c0de83f903e634ec12b8eb7200605546dc908b02de39ea0f9c25105ce09545508d2f220a350c1908d19211605520d1c0c7068e069c09d819fa05a2ada063c6b3068e069c0e883510212077c09c811306a2077c40280c7033e41d4780419f84aa41d46b640c786a2077c06d819f04a209546978d191ada400c06381f319e1067e1a881df01b60c2c77c8d3b1cf638dc064805700ea067c7f78f010c6a031c0d18f0283e7067c03a830b052e09546b78d0d1aca0ffc07380c51fc9077e74f82551a49074677182551a95072632d8af8835b195c0a841a7834e07f44b341a78eba092a0d2c3e906be42fa0c5c8d3098906263a7855482fb312c300417b8002057a056c001015a23420b4c00101590586183815d80022be20abc3dd099208d421d8fe7070a0c943f490cc823300048a04023970e0464011414f91ae03fc567404d809a0f6a099c315144504c6183830f14f504964c683091261048e000830d14f6492456d40078b8e001a082c1db020a0d64000900682371cfc3344105a25206ec082411987660eac78a41179de2409a082d0930a55040625084c481fb089c64180e5a66a039454892ab137103964cd8a91141503860ab8daf119102ce24e873d0bea17842a240ab893a1e7a04bcecb268a0ecc1d38d2a812b1cac14740918002216a03fc211041a28b4029894c80db146c884404d9cee2112025c0af056d008e6a383a71a9100862098578801f1bdc29b4001801e000443e400f801e014c0108023009a14e4025404d801e014c010804b0046003c02680210bca17c4029813d1c3e4b6c15b403d933a00f4600404d9f6a003a011c00f00460084029804b80022674055803d862e2d92011c00f0046014c7da807f20ed008e00785e300a63ed408090768043013c007c0010046003c992804a801f008c000809500460084000800f009600042e68fb109023da45e6868715262c9c5d68b8b06561e32007c04d007a008c0108f8501fa003a026c0230002025401180210002012c6e282a50a8900f60118001012a013401e404b936a300201ec023000226d405585e3004200047d884811f8a001c51d8687044a1c1c35e803d01662f0201ec06d007a012c7dc406d8e3a012e3d18bfe8047000401191c900950136152802080470084000806d012e0244011800108762e5c026849f01c2175c2f5870d0d6e2eb49258b8a81c30e145e08b9923462de2059cb7f24962e8a04bc091004618a400080e4812300047c2804b809644c2011c02100460004036c29d264a44c2011c00117fe00040108105053a15a404b81a10046045c08c84891182024424f80b30bca090c299887709f601b2059c0010232045c244856902f60e4c4268bfa81232ad4010402380022f340008bef0042041400080e10c52025c2b4809108562ff45d68393016638a40118bde820b00040258105226104664378bca822f2a0c5f641058002012c7c2810517d62f245d48a8f1216024422380ff0e962c8a082c00117de243c5e68a9316ca2eb4215885480970a74010c001020a460c0108105000226d2010c001020a00840258d9124d61a1c9488fbe821f035c80d410580424c94055404b8932012a072cbcd17fe) (ReplayFast.packedGroup 6 0x12ec42e818d1bae2b020efca2114562174513406180023e8c03084bb03be28845148831144d077e0008fa300c212ec225800703be2b3456584f31f6e1b2436182d10b4e0a944e041df80023e8c030822d15dd018656a8ad714462b1c107837d09e6112403041178396127424d8481031e093c18381df1f46045c53a8a6306fa112422d86bb0dd20a942a541179f460c1c54585df0976112c18381f103ea2a341198393022e3edc7cf83bb0d8e0de43798a590a2a144c2b2856b09e215520fac5df060e0df47cf8393153107c65338a6912de4a647db41df839612741838a8b093612040c781df097607c43808a6a83e3072c24d8307093a2a2c0ef818f153a12ec42e8a9283bf29e453a823914c5072e12780ad0396073e1838a9e8397093c0d6c0ad02b9065610881ce831f063c4c8800115be06541838a80832b063c4c8804f0329063e5ef81ad17d20e345f180531502063c0d68be90032126c5df881b174106b60298a81000248620cac30b16ad063e5ab8001249d058e056894c82670aec094412f825e24f2098c16303be2692092c13302620492099c0010266251a0bdd13106fa46820b8c0530a7614fc1548090822f12ec7af844b0bb60e4c24486ce80eb045c0b887bd00a61dd403a830b102d05c608b8075060a205a0a8c3e1217d045e00087de80ef127400c4075809e1ff43de807500ee4252081c17b0415017e02f8fdf075e0852074c9fb02be27e204bc44d2055023674d8da507aa3a7200cc04f012e29f42fa8019009e14fc04b893f0032013c04b81f51f6228bc549839306de0a944dd4019809e07d404b8a7d072603a42f885b50b6e1d745498103151610ac244801914c2023417f84c51e8237b47a54103812e2a4c53e81f5032a206c53740e9809e2a7404bc10301d205c411f8bd7022e025c2428489174e090c0fc409781d2040c0b882bb022e172c0fa85f10b6a16dc3ae8151012e43b411b8ba704ca097204bc10301d2045c2fa8151175207d41c981710576025c2e585f10b6a16dc3ae8f290d0a09945d3826b03f105460fa81710576025c0c7810302a1063e279837d196a07c20b8c10301d23ec457b4117812e4312081c5f5020614fc4ce81031f620c1c57741038be216dc04b82050bea07d42da8fb1054a040c08b8deb0dd61af41838add22a6063a08bc3071399040e0b885cb0a7e0aec279898f132e006436489750206264204bc2cd0bea1d7408b853f20f64a9c62782271f2616340b78096822f045c0a8c0e917fd045e0748fb1022e2bdc152815082e314fc4a741519f6217d408b853f20f61d7495382cd044e05c42c98096822f045c2e690ca822f07d4279837501d2054408b85090dda19cc34c8b2c822f03a418389a504220a7450b40e98bea03a483d8117035a0aec0fa815104ae076c0e5848912060ce45e680f70422161c4fe41cb835a072c12b81db02a207d415d8307120e265c19c8bef01ee084414e8a0684af3ec47fa41179f62095c7fa8257039606b4074837503ea06f408b8307132e263c215867112d6137208bc1d303ea1d747d885cd042e04dc08b82610be9045e95383750af618041398271022d09ce1f2843a84e30bac72c8d0d0726143c1d483431799085e10b832484af17d483d80e884930bac1268ef283f33ec411b81e702e5072e07485f51f6208dc0f3907b02e506b67d88add01d20dd40fa8aef09e6141437586a7035a2b9c2448670835b3ec43f08ca481d307d42f885b71f6203a456e8aef1036063e2348ad081d317c42db80e90576172c0fa81510b6a1d747d8818f179a13cc2348b9d091e0df48da8504831f15ec21584890726063c79d839b073a096401380bb1df204dc1758e60831f0e4c24484cf1bda01a421d8f2925f211a47a0826509760df48558bde81d30b347d885f103ea0c1c07485b708d2063c0e5879f0486263c12488a7090a06b20e5c04304863f3a0c7cbc703f22fba074c57b03ea05443ae85f51f62095c074839b073a009c05d813702a609c40aa40e9839609cc13e818f05ce143c100865701d238046c38e0884fb09842a2427384e6063c130824a84e70bac2878e591a120ec4724418f9d26063c1d883ab1dd1095e3ae85f500da15441ca841304ae11020e5c1cb04e63d1479c83a51add09ce1398f2d07563562139c3a30762358a0e5c39b1bda0e7412c80270176072c09b82eb1caa39b41d68e6684e3076c8628d8284b30e6c014824c848709ac2fa41f58be216dc12b824304821d741388259066e2f4c5fe8bf3042212240fa8469176509c63ae89a104823ec43ae830715e5090e1218375048205443ae8fb104e609c45fe427384821d7419b8a1284e309c42638a1284e309c41088a1284e31bb433982d905762bca121c29d048509be0ed8ff4848717d43ae8c4f0a89065612185f10b6e11a42fa81e7032908162fa853f03ce0812136caf3060e268212cc29d1425095e11b8fb103ce05cc2fa826b0409090e2f885b710823ec482a81b9046d0906027875d153108de0f3875d0bea3ec427690371fe906b60f3872f11de03b411b41518eba05442f885b901f20b7c0d68a9882a309640d680f90eba054411ac91301fe2eca0d6c1ad048617c407c85b708d62e720d6c24301f206b42f885b905be16dc3ae839314de210485c846d1516131417f92a709123d020d6c2571bd2)))) (q (q (q (ReplayFast.packedGroup 6 0x4b1c1d68c2f01b214a466b406f80ba020c2e685cf0bfe1744130826b00de0fd40818c2918420eb41eb92c7185605fc06c849f020a476a081c5af0bfe1ec47c380c180da1552037c08302c217342e785ff070a0f440d083f1184a32ec63d8c8f06ca03041d980010682014466086110c26311c24f8fed0c3a18fc9858d5b18ce01bc38c8ca080bb093c04185cf0bfe0e4402e806701820e941d480e1025a32bc63f8261070a32441f883410c223fb42a9810281c305842e785ff01be05dc0708cb680bb01741c880830b9a173c2ff811b039200dc0c68c2f01c2097c65b8c9507460d740f6814399ae127c0a484df09ca050c0be8cdd18e2316c0cd80e3001b11e4006418d81be05842e785ff04d605de2c982b519120ff4209813524e2451c2a9907307e62c5c211805082370e442e785ff000609ac61483a118420e141f8836500a2303c09583930aa605c464440038b9e17fc6678c2f074232dc1c289ff0f36011c00140e18b9e1e6c13b4095810605dc00080950bfe173c1c289ff06ea09e42d785cd0ba2155c3d9855b078e1064028838b23ce1f3c02380e10fe2120443f811b223e17342e785d1242629b204ac0010bfe173c1c282790b5e17448cb85570f66156c1e3841900a21f3c24a8d9110c202520bbc0830bfe05dc0d381a1035a06320d3c5af0bfe069c0c68f870ab506b60bb80830bfe0e940d383f5039209ec64e81ad183507266418c17035b09ac0b641a787460e9413c85cd0b9e4b1c06c81a704f632042948c16834f326c2948c1a831b31ec13d8c9882ef31e413d8c9682073244081881d19a505b62e6936482c300040b08c770f99039605680e518fd041e2ff810682c317342e8821282bb077409dcd8300a1003e2e785ff01be003c05a8683087d003e2d785ad07fa003a07ec5cd0ba203f208dc5cd1801045e05680e4821f0ebc65b41039922334c2878cba819f3064612850f186100d601a8a8a812b07fc7df4075891e3e6a006c0750019010e03a8596807b13e417c402b934e001e003802b049e00040fe4007807a0c3c04a8a9f000e00ac127800100c2126c0d34007812a001c54e80cf007a02541878a9f14de006424e80431525033e04a803d0616294a039c657029900d621589aa805700ac003824f0a92001c127802b006a126c3e04035800e00d401e830b16da00d401e830b169200d4003824f016600f41858b61006a00f4185823916c9010e11c8a8a806b00d404a804f000e2a7404a804f003212745458061012a2a4c11c8a6e806b00ac003824f0a9100ae003803d00560b9c01a804300e6278c1014073800e00d4127800118dd010e1278fc90a3100d601e802b05d60944003830f012a093c01a85191c5e04fc09d80d70f3a3a5c17181430032010c8328df51b660a3c0bb80731191010e6fa8e971aee36cc0bb8191119100d6145802b04aa278c6178600805700d40338e39192a3fdc01a8067049e38e4113804f000e093c000804b069600d4033803d0236093c003804b05623ab471c830b012a00ac5294035807a0c2c04a803514a600d401e80010086033c00080ec819f00d469f803d061e000473f8103027e04ec7508dfb068e05b477392e907f2050c0674103806a00f40008043868e046a01ac04f1a7e00f41858095049e41946de80430032050c0a581491c763a846fd819701c6030c0bb80351fc5010e69f80d7049e34fc8328dbd007a0254187904d00e205740218ea1032237ec0bb88c88057000410d8223266e1d62003c007009e00ac01e830f0cb500ae01e830b16ca3e8c01e830b16d200f41858b55007a001c0f8830b169200f44b78fc122a5001e01e80950616294c003803d012a093c01585470032018424e8a8b153229f41228a6e80573e8c0e54007807a025418780071f462a7a003c24f0002092c01e830b012a294c12781030ace089c28c80d700e2010c08790650aca00f404a830f000e42cc039815d022e301c5468241136e00ac0a1878082bb146401e8357027e046a081c03d012a0c3c185824f02060a941138f9301ca47346034117849e08cc1138eb91b7a37ec4338ea0820729341198a4706d6364a04ac31502c100f601e824f00020254027820b03921cf424e81f115ba16e4568848501520b7a04ac24f000228bc0568160807b000401e85e902c228bc000803d15ce07c4568848f012a2bdc7d18af315de0df40ec8adc807b093c0ae8103049e00f2081c04f015902561278001012a013c0568161145a01840d64095849e025401ec03d0206057204ac001022e077c0fa8095031a2b845d38abd0f261be49a0418d83ea06320d6c1ad151507d608b8001145e07c686b8fc483bf00045738489039f000456e4095812a17847e2800115ce0636000818d15a106b600081ac812b093c000824b012a013c51740958af6093c2a2857b049e0004158804b205245943e2839d1dee073c83289e301ae02520e7cd611ad210ac57141ad944208e4513416182c2045e08b8307000201845778ad1045a2b720c6c23915dd045e183831100022ada030c49b0031001e003801900c20c3c0e740c79dae0b5c7074061849e001c00c81ac800f063c00084810396126c24e811715ce0004030800715aa2b6411c8ac6800f001c2fb84bb03be06345658aeb08563ea492384d9157e271c36c86b7018e08c489b418d95a2) (ReplayFast.packedGroup 6 0x27fc4678021145a0b5c0e8845e8043000400582eb05ce304c32b8c1e801f000c006800b02c216bc2d685cd0b9e1744299921d185e325420e802706c64db465b800f00420a740bd40218002002c61780d70012173415a821903a60bac1ac865718b5003e2d6803c8007002c2d785ad0006003c90e8c2f002e3f3a007c00d0b9a4dba001c00d001617348848547198a30bc83280030b160082006c00b0b9a1744007800d0a8e30bc66f80d700e2005400b862707363254662850f015a301a006c00b0072098400640398b5e17fc33f803904d6003c00485cd0ba2331466f8c950a1e024410e821e8073003c00585af0b9a17fc2aa8f87019e30bc0b88540801f16b42ff800f0072098421e40398b5a17fc21e800f0b9a15248378039007f000431e40398ba2089c00585cd01c1003e00585af0b5a14bc8e9800f185e035c03880170071003e005800d84be30ba005c00b0ba2003c14e85cd0425002e00585ff1f0e00fc0d08fdb07da3dcc041800f0ba21c5c006403f80163e1c2d785ff0182173c1c2800b0082147401f404180163e1c2ff8d5306d5003e00585af0b5a003c06f816d1ee637b42078029008210fc2c5852f0002091a020c00b001e05b42e68f870b9e029c02d8cd7093e35cc2ff81a11aee16bc2ad400f80163e1c2ff800f01ca0682007c00f0b9e0e1401fc10f199d003e0058f870b9a15246a98546801700242e685cf0ba2002c007803f19761ec41d98385198a33041e88549093e15ec8378589099e089c6648c7b012a0ffc018808a807f003c00580090b9a173c2e883a9074a333c6578549070a41bc1e88227012a043463f400f801605b4003800e801700240b085cd049e003c1338261007e31ec64780410b261504644850d07fa04d493881d507a2319c37a8623001630fc30882851fda07bc64c4041849e003c133803f18f6098464781ed0ba2000401880090b9e17fc65d87b101920e144ff806b07a2184430986f50c663fb43278c3f1ab63f7485e8ca1188e1b9c32b8d83030a315c7fd8c5e807f093c007826104ce00242e685cf0bfe17441d483ab074a00fc63f8caf19223334018838513fe000424f83d10dea133c02390bd0dce017409b8c5905d60104329814703ba44c46248495029d010662c80670b9e1744634814d008218ea02ec4cf0ba2000403385cf0326075463484eb0f4a041c020c16b1b0500fe1d283ab0752093c0078267001205842e685cf0ba2164c644856b07fa49c41e886f500160a7489881092342059c2c0400f80ce00242e7819f070a0f4409683e70dea3112004c5af0b5a173c2e8827900121c5c11389e322ba099c12d921d0736068a004c279001e0174127805f0082002c7b98f87014e37b400b850d001a303460b8c21184e42fc1e88c2f04c201b460c8c31103a002432a400d80163dcc00b80a701be093c2e685cf001a00fc02d8cd7093e137c2728c4519ba31c404c92eb033605ac16d834f2049016e1d88cb6807f3dcc0368873210d0036019803118f1002e02080df049e05842e7805b04c2164c64483fd0016104c09a81d724e20d642679073037606cc0a6858500a2003461f8c0d074a30f2006c5cf24e21614028933d032616bc9b18fd717ce05ac0f5800d184a31ec633882d18ad003603f8c17184230b46098c1506ba00fc073800c80ff0e946468c790f4a318a02dcc450e46068a020c26b04be01fc02d8c450082054202dc5cd0b9e17fc6418c45192a3314665872300b607b41b08cb7074600fc0a1407f84be09ac2d785ad0bfe3dcc7c3840f1bda00a4297858b04ee417202fc05d00fe017c1358cce80bf01fc007805d008e09e404f8c2919760eac6678ccd04c2017a03fc00f00ba011c13c80d9013e04b402e8279001e011c06c809f04c203f402fc5cf0b9a127c240805d04f2003c023809f01a21744000810323f60264431801300be041c88b84eb2262050424a823b00fd041e27092de8207017413c800f008e027c06885af0b5a17342e785d123b612e40829085234244c40918537088e0df43b3821c81fb03442e685cf0ba20e544ff886300021fc4137818709de05cc26b81fa813f03442ff8f871fb60fb404e809f002e01241cd8ffd0b9a173c8ed849f02424d2c29d82b481b317fc48480cd01b23e1c072cfdb07d9036612f826b0b5e16b42998cc504d617342e785ff0ba20e9c66b849f0292476c0be8105025601be1c98090808f173c2ff8c4100de30f41c281a107e230fc1b283a90716011c606406f875e31141358c0c80bb003c13c85cd0b9e017403780e501ae41ec8328107187a310496383ad01b214a462140e584f2003c02e80950b9a1744070c117182d02562e785ff012a31041d483af187e30f40d08384812b17342e880e50b9a17441d483af0766025408b8c7a812b03442e685cf0bfe3e1c7ed83ed1966027404f849f002e3ff48ed406f999e3114832812d185e3f6c087405d84f205b402e400f801e02542e6806f0a92151c2d68001233600f2037c279001e01762e880ad01f9003e04a827900ba020c0378103023633140708375001d046e0b085ff03423e1c37b8ded1aa649c2007c5cd0bfe09842c98541001e49c40d083f30aa63222081c1610b5e16b42ff826b04be33140d086f71bda49c42b9852e80df017404185cd0b9e17fc0378ccf198a06841c28cb7075e)) (q (ReplayFast.packedGroup 6 0x34cc0a381e905c60b7c83c85bf058a1b4c015803d02d247647c38edf074a1d4201dc005002e014c00381f1001600fc01d809b000a014c01f800703e200ec02781e9257a1b4c23a8977091e261201dc9471292120c4a2401780a6044c96180170902035200bc053000e253c01f800b000e044c00b80e321b20b142df816b059a40b4175809b029634cc03a81830076040401e8ee480eb3fa43178db4802f005c6fb4047836642048a0404580a607f2020c04f068d00fe0058005004a013c39e85e1093a00041a3800703e2014c0598047070a18ac7888d4507560ecc7868ded1e1d00f6029898f00a612ec4cb403b82da05c420b92bd25bd00ae8458805029900960298efc8017013c00080530015005e17580070002014c4a7400f80fa0202002c0050055003635086a31e150016072800d002e01bc002800f00760aa4012403b808200ec0228120807715ec072800d002e01bc002800f004b000440a8aa31b32226c1ee8024802f0034002849903ce024c8a340058182033c0068005012e02b406c842b012205640ad901901450016007800d000a00ec072801680770034007800500020034072833c800b001401e40178256025c022807f01a6020c04580a3042202141bd86ae801f005c1cd803f0ac2157c00785410876041c01d403f9f86003201ec06f02ce062c0b3805a8077043479f4017801a13fc043803f093202dc00b855500761a6c15282dc807700342098575083e041c2a0805b02ee3d3a00bc00d007e021c27f8499016e00ec2278373025a005c087855f0ac609cc0838541251a373479f922100e900ee00690ed073a37b402d803d02ee157c01d403f801a113c2348001008a179c01f4087801a113c1b28815010e0f140b1810102ee027c152803b820e00ea04fc365001a113c8f68815010e0f140b1810102ee432400b810f0142025c0838f3d00ea372a04bc2a90259021e1e2800d01e610ea03ac3930235016e037806c808b0114006c02b012e033c015832b0bf201d400682cd00b60a74043405b8bf2172c19582bd0bfa19cc03a800d05b2050407080e7013d003602d802b0042003203ac12b065617e403a80aa80b703dc02d4087800e0494073808680b70b34084805b020604ac2e587030dd2142c1be80aa80b7016c095821101c2040c166810900ea037a049d3570125047670b81811ead045e222806c81ef00ac072c007053a0392074c1a902c902d605a8ced0766372205ac3a7075633ba053c0a71d120ecc68a40a7874e0eac68b4081810205b204bc04f00fd024e04984e8812b058427340938e6a0bba048c4892151022e06c8429015900f605d80b1016a024a007c08b001e00f4029807f053a04ac087809109e6008428380ce811704b4029810f012a022c03f4095853a014c084408b853a04ac279800100b6025408e80a70116025c2054095853a008415d80f701230844041403d809e043c0958021022e437c3768673000e045c04a8091066e0b6415d815e804b13e40128be70b6e16fc037803c81cf12144014097814e0214074402180ee008404b80e700a601fc07f80a28043008405540e78042025c0278077000e048c0734097800203e498481e1012e13ac01b803907d203341494097820a03e402081852611008680080f915464c7c0108096830b00e4068828d056505fe68083a91c4905f61828a9882f701bc2354177815a12ec060402582ce2f9c0b6806d004a475205fc489017d05c6258818e82db12d40c74169896e063a0b3c3c7031d058e1e6818e82c313040c7415f8002058a054c053015102de27f80b682a3158411540fd800e03f20a7c28d0071050e000920282830844095405597a624844c38055126104c60b7877c825f24ac40089631012452a015c02b042504b600380e4801b00349a9412b801a3002015c00d0055048e006812e82430034098411d801a05a208dc00d0349043e0068c06821b003408e4109801a078a083c00d0a45040e0068cfe81fb003418e40e9801a2b0a073c00d1149039600689a681c300344fa40df801a281206cc00d1811034e0068b94819f003459740c1801a2f62056c00d17f102ae0068bb8814f00344e540a3801a246204fc00d13f5025600689248123003449e408b801a235a043c00d1301020e0068a1880ff003454f406f889a063a006c001001901b6257818e80bf36ec0c7405d9526014c4ce40379b320a740078037000e18aa01bcd99001e0e1414e80ab03c2133c13c816b069e0a942a48eab014600e4324861d051a371c0618087006e00b476389e31aad016e000805b059a084a02dc1dd228242b405d81bb036600e40698fcc8057014c015403d802a00f2001c00307bd011e00190568083000c865403f80060b2a01ec003209500e60018600801b00341054021a00206e424c872e801b00340af91e0801f000c7b4400d809e057c549400b800e4b82004c0071349000e00685cd00060024130936e8013000c005803f185d000e00680090b9a1744001800f22120084662800100720a740748393043a282201cc5cd0ba201bc0914021801a17342c48540801f000c006800b001205842e685cf001e099c135853b182e30640008021053a0a9c10c82eb05ce304c60f905120421ac488b849e80430004006856b001617342e785d1021244c48d08123088e0df42428c21105e) (ReplayFast.packedGroup 6 0x945d98065005d000e01b802500062edc0128003173a001401f842b00060094018829d0016004c4568009003212045d98f57001a2eb2001c03f006e004c0018917002610ac48180050012004c00c8481023a244a001c005000600c414e8001005e172c00c8481265604a435c85a305761ce44e64003800a00fc018829d006e0024009802f003212040058003116a118c35d86e90d4a006c1c983b50856245a00dc81f11fd000e002802f0032120499586bb0d4a1ad407f803f00620a7401b80010012010401085990b3a174c2f780030856006c5ff4003800a081c01f8037006200f400c84810772019c02b801f003a388c72681bf0c4601a421d861125f2098409a80031ca238cc72a8e4b0532100200ec005003204f400e8e02803f00c414e80010026002c012834f13fe419c0a682a704c203b432b8863003d01060208005005e0064240932b0d761a94374803f00120ed402280050d6e1b6400c848108f21362020c02f007e00c414e80370856285c1088bfe80430014017801909024cac35a86c1007e00dc01280090026002c0208043004210ac0a68d83073605fc26a88e117ad010e002802f0032120499586bb0d4a1ba435e8031053a0094004801300160ee41da8067008605345e98d83103e01444fc8c5503e50106002802f0032120499586bb0d4a1ba4018829d001204f402083b5008601165e9881f1799010e004802f0726284c1088bfc80830014017801909024cac35a86c101fe00fc01b800908562f5c021844702e900fe002803d004a2e9c0048019090200fa01bc2a9006100860028019029200c4010803705520102021c04307263012021cf9f09aa37ba020c031053a0104021837517fe00140008013005e00642408025142e2bdc5db8917042204ca021c04117fe00945db837d1c0d01060028025007a002400c848108562e9c01fcbf317de06c45e3403784d600c2010c031004210ac154802c8063001c4c78007004a260c01b8007002600c400286b50d821aec37984470066177c1728007001200bc00c848104da0e4c23f82eb227a267201bc005000e00da019c0070002253a018c005005e00642408030801300141c68fa3001200141c68025000e00cc01f803b130500fe0028007071a00de03b8996806700141c68007133900b6009802f004a2edc07f891680430084009802f004a047a00ec005003a037400c84e5005a0aa4220841308760a740a840319c2e45541be889e805b001400c801d002600bc0038897115e009427281bd0842172c240871d174e2614093889c803b001c002801d05520a947d188af0016004c4548055002600bc4538959057a001401780190902002c012816f10d6260a00ec00500ee007200fc0591b3a22cc6ad82e70cb219ec07e401d80d2046200dc211141e18144e4401383b6004c00d800b044e00141458f92803701040008359054e0a74809878a802700fc009829d030a001400c8013003a064409e803f008200dc14e816b000e00941c2843b069e006a00ec00500260a7404780188027001402080190026033403d4013800200fc1ac801318dd006e4d2862b003e006a009c03f008200f421d8359002600941c28005020a00f41c6824f02d600bc2e58019069e0004149813d003a00b40188033008631ac6d68e9509560b4c10890c317fd010e81286630336398a018c0011ace33bc6968d0b1a46066c32880c303862084325827b0cf2350407e8f6105d634e2016c001007a002c1a783af005a3fe46728ce719ea33cc671826109aa33a417589c4805b187c31086790c9a03f40168d271a02098468e402d819608bc0cb8d0e803b00bc1a7801b005a33ac6948d551a3e19440cd84d510420714108801c805b010c018802d1b61010e06483a9000201ac30986170c3a193433d80fd0086388c7538da905d6432412c808d0111010e33188111ca1006e6a88ea91c9a006c760401381a202740098049000201ca020cdd7000900fe0029207054a0004002803f225214fc7d1824b069a06dc00380250016089c1c2862b0262253a01fc0051b8a0a941939129055a401c83980051b8a44a40ed82a5055a0aa47d1824b0016089c01f8519004a18ac1c2834f029a044404e80470e5900fe00281db22523714154801920ca052403c9140805f00bc0058a92807b01dc002402f805e0aa40058007127d00be002800b00ee2a2c017803b00160094537403b800a10ac00c848106fa03aa017c00b153900ae3bf805a804b0184002401f885603ba00bcd0905d2351a005c001008200fc00b800b00d2073492a400b8056007c012800b002e02ec1ce8053057e1d842a2402b802e014c0279022803f001402780531f46012c00bc01f008a002c00b8c53005600ec01581bd007900ae002802b00a6002c02781f1002e38c403a8dd51c42001c4b4894f12b2263c4c182ed0906111c720814b1a0a00bc02186d708f9010e19484bf097a0d54191869305221b7c770804280eb0014015801700163884029800703e2013c0a380a9014a263a015c00700a600fc4cb4017802e014c00581bd00560bac645803b007b12040128154807700140de803f00a6001c0f8804f004a053407c8113007626145d38303100500ee02989690382229a015c007129d005e0298007129e001401d8017000e07c4027800b007e40b4175809b0296))) (q (q (ReplayFast.packedGroup 6 0x5c1d8804f009a00dc17484311fce3922008c00100b22bdc0028007005617dc005800115de00c451785c70021003602b801f000a02ec02c800b197e330c0008253006600340188af7145e004619890c2801b012402b801f00020014129800d022a003e1358152801b108400080bb04a600cc72c90071e2e0fdc02e8061041216dc7a2931f053605140858d5d00ea03240ce8e8a800b0164000800504a600340ea806103ca16dc234800f05de412401486fe801b012402b8005003e00e40008059001645cc95e8007001a3d04008806b17ae011c28f842b00c90046037805f212e01cc02a400d84a6007c1d48051009e0064110814504d205ec03580c6800b00e4000805700b2002c1ce800d00220054210917309c607740ea80610b6e013c0048393006600fc1be8f29076a0014350883500d900fe6618447144e273c46a40339cb20ba40208f16802b0044005805900ae000401c800d073a00540288e590492002c02c8057009200040088007007200341ce803303ba09ac01f40518726013a019caf708562e9c56981b115c1004601c805700b2002c5e9803300120df40089173000e385c35d86b90dd200b400c83310c310066545842b1529004602b8bd3001601640248001001200cc1be8039001a0e740ee81d503ca0044003803f028a09a400c8789017900661c280191c0a0b5c761403f8016054c09d839480230774005805900ae0024223803306fa00e421084e3216a1a841dc806702a6360c0288e4f1e6a11e41da400d873a04fc09c81ab026e085c1ca917303ba0034702804f1e520e4c11a8a98801b0034004837d00220e4c019c03f006500460088e088073000400580530356016a006c03906fa003202dc04f090a00dc02d800880a700040058053009e1214004803703aa01840f290490b6e0bbc007c00f0179013e027804680a7000402b8059001645cc271868b03ba01842db85b500ee00e403c8469001a0df4029816700d901e61f280050d3501de02c917300c216dc3458485001200a42344071890a0022029c5f717a600e402983bc8073011c56a830514e900a61f28038802b00a41cf8014809f2b741828a7c804f013c005839b004e360c3f840158f3601cc00a839500e20e5413582f680eb03a404a407381ae000405780db1de901ae25d802080cb0c145694043808a0df41bc80428007000c097406380062002002c1570009018639e800480bb000c0f4405b901a001202ccde90009015e7c0800480ab000c6364053800628c2027cfb10009012e24e8004809317d4002404780062d52022c0031691010e0018b348083000c1a5403b8006294a019c00316c500c60018ab6805f000c5b6401d80062d9200dc49b0009001e0038009000a009407d849b003e00bc01883050016006c53e8a9901ea0e4c00e8020806300140128007005e00040058009145e126c07d833115ba007c5798393197a3cec244802115de1cf41de85b7214d001e0178031000e002c182893f000a0e340178031060a001c02e800b006600bc0188305153a2a641be9211103d00ce0028003005e00c41828007001614fc2fa82a10902017453e922306fa111c668911e806300040058a2f039e121401d8447006615ec01780070002002c0208030807700141c681cf090a0004579803b15dd00ce00380010066251c00280010066010c29f82a115aa270c1be8cd12425010e0008ad9006700040198af705421214017833100022bbc4e6837d032901064a5892906fa0cc4114403f80022ba41828a8c80770df408e402f800600f401d802f16a900f600280030bc2002c90a820c807700143ae800300762da45b28b5507263cec953801f1e5e0df45a4403b800a000c005803b0bc23e0439e81f709122d5201dc03b000600145aa84851692122400083ab072611dc5ad873d238a06bc2db80f108d60514685403b800a000c5aa84851692007c0008037092e06bc0788e57156e000c00082e920d63c5201bc489004100c60028003001602cc0fb402f800a000c240849b16922d941be8e170d761a947ab802d80062da200dc01b119500ae05d80b1082200aa012c00300160832010c00b0006050c545401fa54e0db200dc003000a006c07d820c803b122479d401b9526000c54c8a53003606f40e08a8b0006001424d84e9264a0834872826b02e5006e001800509e629f42ed8a530936006c5459325145e1cf42db85b5072611a44428375042e141437186ed0dde1a54289851105ce15ac98e89bb04ea158c0c4401b800600142e38a7d14a6126c00d837508d202fc037401b89e6006c54e81990a09006e0028003093637a4106401994b6109c54a40139f3a0012006c00316920004005925c8013000c00580012539000e0028025007a000c0de8009174e0064240800d0856137486086dc801b009401b8bb70013001400c803d09020034004801d00260de41be8bef1716089400d401d807a2f1c01d8bcc8027385c00986ba801300f40048bf300762ff2009c6a50dd2207c7ab842b17dd003600280190006051c0a581bd006e0004018824f0012004c0178481005a245c57b8c0517fe2f5c19c82bb0bba0df42798063088e04a42d5864304221bd46084003800600341be803f00620a7400dc025002600bc0058011179a437435e8a0d0d0e07ca006c031053a00944fb8bad0012) (ReplayFast.packedGroup 4 0x13a2002c00b00b2108400184ef0002003a001c00100120dd4002800300ba0164006843b081a4224474400d80120014003800d07820042006c00d000600240098059001600d402180b924bd004e1bc8425174d00461ba856107d90026001805900160024007c02108562a7457b8305005d002600780050006003402c81bd000e138c20680090042137436c86b710be045c22d400f801a002c038804e8007001400680110006085c1c287f1086208f4273841f10e5000e0ee8049001a0024001837d06f209ac002800d00ae009c1ca84311715000e0ee80110016015c024800d009e01c400290071e22003c09f802700050046005800d02ba0514002900700ae0774013800304010036002805700b2002c00f800d0002401c1298011002616dc2358145009e018c01184e3009900460008253000a401c008800d0092002c00a817b02a60404131804f205a11cc3694015822a0172008c0010016003402b805115e5003602b801f000a0fdc058800b001a004421083b3002a0004027900704a600dc00981dd041216dc2358469110a085c0a28075004634246b180a70536067406280b5029e026200ac049001a00441d98057003e0014172900704a615f41318016802300340248057003e001402c800b000e138c00882e5200e094c2be8263049a)) (q (ReplayFast.packedGroup 2 0x3c57781b115a1003e003830500170024001848100162a4c00d8a6f036229f2006c37d02f10026003803d001605f45794007808e00f40018481001600c4016803b003a0aec279801b008a111c1be845b038e06d2002c04b00070094000800304d60122001c005000e000c02c800900d23bd2004c00302e6) (ReplayFast.packedGroup 1 0x800700160cc4002800300122f340108481003600345ce40098006006c00480030902))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27601 : (runProg 6 (evenMask 217) (s27601,get4 s27601 0) p27601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h87 h88 h93 h94 h100 h107 h110 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27601 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4430,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z5291 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7145,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4700,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z5396 u63 63) u127 127),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2242,Z6386,Z2242,Z2242⟩,⟨Z3594,Z7362,Z3594,Z3594⟩⟩,⟨⟨(R Z461 u12 12),(R Z5027 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1391 u92 92),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6749,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3831,(R Z7628 u52 52),Z3831,Z3831⟩⟩,⟨⟨Z679,Z5155,Z679,Z679⟩,⟨Z1743,Z5736,Z1743,Z1743⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),Z6893,(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4542,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z904,Z5317,Z904,Z904⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨Z3376,Z7193,Z3376,Z3376⟩⟩,⟨⟨Z298,Z4916,Z298,Z298⟩,⟨(R u88 Z1221 88),(R Z5418 u93 93),(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨Z2295,Z6574,Z2295,Z2295⟩,⟨Z3653,(R Z7421 u52 52),Z3653,Z3653⟩⟩,⟨⟨Z485,(R Z5064 u107 107),Z485,Z485⟩,⟨Z1461,(R Z5570 u93 93),Z1461,Z1461⟩,⟨Z2649,Z6786,Z2649,Z2649⟩,⟨Z3876,Z7791,Z3876,Z3876⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5186 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1819 36),(R (R Z5767 u63 63) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u57 Z2943 57),Z6928,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4594 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z947,(R (R (R Z5339 u63 63) u93 93) u127 127),Z947,Z947⟩,⟨(R Z2081 u100 100),Z6082,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3452,Z7261,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z335 7),(R Z4943 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),Z5461,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2429,Z6638,Z2429,Z2429⟩,⟨Z3716,Z7541,Z3716,Z3716⟩⟩,⟨⟨(R u76 Z579 76),Z5089,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1574,(R Z5611 u114 114),Z1574,Z1574⟩,⟨(R (R Z2713 u100 100) u114 114),Z6824,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z4114,Z7827,Z4114,Z4114⟩⟩,⟨⟨Z774,Z5212,Z774,Z774⟩,⟨(R u117 Z1900 117),(R (R Z5796 u107 107) u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7005,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4652 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 Z1003 88),(R (R Z5372 u63 63) u127 127),(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨(R Z2161 u46 46),Z6294,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3517,Z7283,Z3517,Z3517⟩⟩,⟨⟨Z387,(R (R Z4973 u93 93) u114 114),Z387,Z387⟩,⟨(R Z1339 u94 94),(R Z5488 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2487,Z6713,Z2487,Z2487⟩,⟨Z3763,Z7598,Z3763,Z3763⟩⟩,⟨⟨Z629,Z5120,Z629,Z629⟩,⟨(R u1 Z1672 1),(R (R Z5637 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6867 u52 52),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R Z4168 u114 114)⟩,⟨⟨Z800,(R Z5238 u107 107),Z800,Z800⟩,⟨Z1954,Z5830,Z1954,Z1954⟩,⟨(R u121 Z3046 121),Z7060,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4368 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4442,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z871,(R Z5298 u114 114),Z871,Z871⟩,⟨(R u7 Z1996 7),(R (R Z5872 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3331,Z7154,Z3331,Z3331⟩⟩,⟨⟨Z269,Z4724,Z269,Z269⟩,⟨(R u88 Z1114 88),Z5401,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u36 Z2247 36),Z6414,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3610,Z7378,Z3610,Z3610⟩⟩,⟨⟨(R u76 Z469 76),(R Z5042 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1398 28),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2585 u54 54),Z6757,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3854,Z7679,Z3854,Z3854⟩⟩,⟨⟨(R Z699 u94 94),(R Z5160 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5741 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u88 Z2911 88),Z6897,(R u88 Z2911 88),(R u88 Z2911 88)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4562,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u114 114),Z5322,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2044,Z6010,Z2044,Z2044⟩,⟨Z3385,Z7207,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z317 7),Z4921,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u88 Z1226 88),(R (R Z5425 u93 93) u114 114),(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨(R Z2320 u46 46),(R Z6594 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3663,Z7463,Z3663,Z3663⟩⟩,⟨⟨(R Z514 u12 12),Z5073,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1504 62),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2658,Z6798,Z2658,Z2658⟩,⟨Z3881,Z7799,Z3881,Z3881⟩⟩,⟨⟨(R u71 Z733 71),Z5193,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1825 36),(R Z5776 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u57 Z2947 57),Z6938,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4610 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u87 87),Z5344,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u57 Z2089 57),Z6150,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3470,Z7265,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z341 7),Z4950,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z5466,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6650,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3722,Z7547,Z3722,Z3722⟩⟩,⟨⟨(R u76 Z587 76),Z5095,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5616 u63 63) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6851,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z4124,(R Z7838 u52 52),Z4124,Z4124⟩⟩,⟨⟨Z782,Z5219,Z782,Z782⟩,⟨(R u117 Z1909 117),(R (R Z5804 u107 107) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7017,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4664,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1012,Z5377,Z1012,Z1012⟩,⟨(R Z2183 u110 110),Z6330,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3534,Z7287,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z415 65),Z4981,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1347 28),(R Z5494 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6718,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3780,Z7605,Z3780,Z3780⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5126 u63 63) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),(R (R Z5646 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2818 126),(R Z6876 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4180⟩,⟨⟨Z808,Z5242,Z808,Z808⟩,⟨Z1966,(R (R Z5837 u63 63) u127 127),Z1966,Z1966⟩,⟨Z3071,Z7069,Z3071,Z3071⟩,(R (R Z4388 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4458,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,Z5305,Z882,Z882⟩,⟨(R u71 Z2012 71),Z5959,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3351,(R Z7168 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z290,Z4904,Z290,Z290⟩,⟨(R u7 Z1141 7),(R Z5406 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,Z6430,Z2254,Z2254⟩,⟨Z3615,Z7392,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z477 76),Z5049,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1405 28),(R (R Z5552 u93 93) u107 107),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2634 u52 52),Z6764,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3861,Z7772,Z3861,Z3861⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5171 u63 63) u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1765,Z5750,Z1765,Z1765⟩,⟨(R u88 Z2920 88),Z6901,(R u88 Z2920 88),(R u88 Z2920 88)⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5327 u93 93),Z917,Z917⟩,⟨Z2058,Z6026,Z2058,Z2058⟩,⟨Z3415,Z7218,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z322 71),Z4927,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u88 (R Z1230 u87 87) 88),Z5438,(R u88 (R Z1230 u87 87) 88),(R u88 (R Z1230 u87 87) 88)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6611,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3679,(R Z7486 u52 52),Z3679,Z3679⟩⟩,⟨⟨(R u76 Z522 76),(R Z5079 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1513 62),Z5598,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2662,(R Z6804 u52 52),Z2662,Z2662⟩,⟨Z4064,Z7809,Z4064,Z4064⟩⟩,⟨⟨(R u71 Z742 71),(R Z5199 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1833 36),Z5781,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z2952 121),Z6951,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z972 28),Z5350,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2119 121),Z6198,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3495,Z7269,Z3495,Z3495⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4955,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u28 Z1291 28),(R (R Z5472 u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2459,(R Z6683 u52 52),Z2459,Z2459⟩,⟨Z3739,Z7557,Z3739,Z3739⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5102 u93 93),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1612 28),(R Z5622 u107 107),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u117 Z2758 117),Z6858,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨(R Z4134 u93 93),Z7847,(R Z4134 u93 93),(R Z4134 u93 93)⟩⟩,⟨⟨Z787,(R Z5225 u93 93),Z787,Z787⟩,⟨Z1924,(R Z5809 u107 107),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7034 u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4672 u63 63) u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1044,(R Z5382 u107 107),Z1044,Z1044⟩,⟨(R Z2188 u110 110),(R Z6342 u52 52),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3568,Z7293,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z428 65),Z4989,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,Z5501,Z1378,Z1378⟩,⟨Z2507,Z6727,Z2507,Z2507⟩,⟨Z3786,Z7613,Z3786,Z3786⟩⟩,⟨⟨Z655,Z5145,Z655,Z655⟩,⟨(R u65 Z1703 65),Z5712,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2850 u63 63),(R Z6881 u52 52),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4184⟩,⟨⟨(R u1 Z823 1),(R (R Z5267 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1974 u110 110),Z5845,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7078,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R (R Z4398 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4516,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,(R (R Z5312 u63 63) u127 127),Z892,Z892⟩,⟨(R u71 Z2019 71),Z5978,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,Z7175,Z3357,Z3357⟩⟩,⟨⟨Z294,Z4908,Z294,Z294⟩,⟨(R u7 Z1148 7),(R (R Z5411 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2281 76),Z6466,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3642,Z7414,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5056 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z5560 u93 93) u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2643,Z6775,Z2643,Z2643⟩,⟨Z3868,Z7779,Z3868,Z3868⟩⟩,⟨⟨(R u7 Z713 7),(R Z5180 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5755 u107 107) u114 114),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2938 57),Z6918,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4258 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4582,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R Z5333 u93 93),Z941,Z941⟩,⟨Z2076,Z6047,Z2076,Z2076⟩,⟨Z3428,Z7224,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z329 71),(R Z4938 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5454,Z1235,Z1235⟩,⟨Z2401,(R Z6623 u52 52),Z2401,Z2401⟩,⟨Z3710,(R Z7499 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R u76 Z573 76),Z5083,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 Z1519 62),Z5606,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2697,Z6813,Z2697,Z2697⟩,⟨Z4084,Z7814,Z4084,Z4084⟩⟩,⟨⟨(R u71 Z749 71),Z5206,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R Z5788 u63 63) u127 127),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u121 Z2957 121),Z6967,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z993 u24 24) u52 52),(R Z5367 u114 114),(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨Z2145,Z6214,Z2145,Z2145⟩,⟨Z3503,Z7274,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4965 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1313,(R Z5478 u107 107),Z1313,Z1313⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6695 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3759,(R Z7562 u52 52),Z3759,Z3759⟩⟩,⟨⟨Z599,(R (R (R Z5114 u63 63) u93 93) u127 127),Z599,Z599⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5632 u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6862,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R Z4154 u107 107)⟩,⟨⟨(R u76 Z795 76),(R Z5233 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R Z7051 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4360⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4688 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5387 u107 107),Z1076,Z1076⟩,⟨Z2207,Z6370,Z2207,Z2207⟩,⟨Z3583,Z7303,Z3583,Z3583⟩⟩,⟨⟨Z440,Z5019,Z440,Z440⟩,⟨Z1386,(R (R Z5508 u63 63) u127 127),Z1386,Z1386⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6740,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3827,Z7623,Z3827,Z3827⟩⟩,⟨⟨Z664,Z5150,Z664,Z664⟩,⟨(R u36 Z1723 36),(R (R Z5719 u107 107) u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6887,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4192⟩,⟨⟨(R u65 Z847 65),(R (R Z5279 u107 107) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7100,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4416 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4432,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z5293,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z5866,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,Z7147,Z3319,Z3319⟩⟩,⟨⟨Z247,Z4704,Z247,Z247⟩,⟨(R u88 Z1103 88),(R Z5397 u114 114),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2243,(R Z6394 u52 52),Z2243,Z2243⟩,⟨Z3596,Z7366,Z3596,Z3596⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1392 u92 92),(R Z5532 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2570,Z6752,Z2570,Z2570⟩,⟨Z3833,Z7629,Z3833,Z3833⟩⟩,⟨⟨Z680,(R (R Z5156 u63 63) u127 127),Z680,Z680⟩,⟨Z1756,(R (R Z5737 u63 63) u127 127),Z1756,Z1756⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z6894,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4554 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,(R Z5318 u107 107),Z907,Z907⟩,⟨(R u36 Z2035 36),Z5999,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3380,Z7194,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z304 7),Z4918,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u88 Z1222 88),(R Z5420 u93 93),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2310,Z6585,Z2310,Z2310⟩,⟨Z3654,Z7453,Z3654,Z3654⟩⟩,⟨⟨Z486,Z5065,Z486,Z486⟩,⟨Z1469,(R (R Z5574 u93 93) u114 114),Z1469,Z1469⟩,⟨Z2651,Z6788,Z2651,Z2651⟩,⟨Z3877,(R Z7792 u52 52),Z3877,Z3877⟩⟩,⟨⟨(R u7 Z722 7),Z5190,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1820 36),(R Z5768 u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u57 Z2944 57),Z6932,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4596 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z952,Z5341,Z952,Z952⟩,⟨(R Z2082 u100 100),Z6086,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3454,Z7262,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z336 7),Z4945,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),Z5462,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2431,Z6639,Z2431,Z2431⟩,⟨Z3718,Z7542,Z3718,Z3718⟩⟩,⟨⟨(R u76 Z581 76),Z5091,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1578 u63 63),Z5612,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2714 u114 114),Z6825,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z4116,(R Z7828 u52 52),Z4116,Z4116⟩⟩,⟨⟨(R Z779 u12 12),(R Z5213 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1902,(R Z5797 u107 107),Z1902,Z1902⟩,⟨Z2965,Z7006,Z2965,Z2965⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4654,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1006,(R Z5373 u107 107),Z1006,Z1006⟩,⟨(R Z2162 u46 46),Z6318,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3519,Z7284,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z389 1),(R Z4977 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5489,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2489,Z6714,Z2489,Z2489⟩,⟨Z3775,Z7601,Z3775,Z3775⟩⟩,⟨⟨(R Z646 u93 93),(R Z5121 u114 114),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1689 65),(R Z5638 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6868,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z4170⟩,⟨⟨(R u76 Z801 76),Z5239,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1957,(R (R Z5831 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u121 Z3048 121),Z7064,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4444,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,(R Z5301 u114 114),Z875,Z875⟩,⟨(R u7 Z1997 7),Z5939,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3335,(R Z7156 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z270,(R (R Z4726 u63 63) u127 127),Z270,Z270⟩,⟨(R u88 Z1115 88),(R (R Z5402 u63 63) u127 127),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨Z2248,Z6415,Z2248,Z2248⟩,⟨Z3611,Z7379,Z3611,Z3611⟩⟩,⟨⟨(R u76 Z470 76),(R Z5044 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1399 28),(R Z5548 u93 93),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6759,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3858,(R Z7683 u52 52),Z3858,Z3858⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5162 u107 107),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R (R Z5742 u63 63) u114 114) u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u88 Z2914 88),Z6898,(R u88 Z2914 88),(R u88 Z2914 88)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4564,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z914 u114 114),Z5324,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z2047 36),Z6014,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3386,Z7208,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z318 71),(R Z4923 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u88 Z1227 88),Z5432,(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨Z2334,Z6602,Z2334,Z2334⟩,⟨Z3668,(R Z7466 u52 52),Z3668,Z3668⟩⟩,⟨⟨(R Z515 u12 12),Z5075,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1507 62),(R Z5584 u93 93),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2659,Z6799,Z2659,Z2659⟩,⟨Z4050,(R Z7801 u52 52),Z4050,Z4050⟩⟩,⟨⟨(R u71 Z736 71),Z5195,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1827 36),(R Z5777 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u57 Z2948 57),Z6939,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4612 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z968 u87 87),Z5345,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u57 Z2095 57),(R Z6162 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3471,Z7266,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4951 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1282 u93 93),(R Z5467 u114 114),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6666 u52 52),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3733,Z7548,Z3733,Z3733⟩⟩,⟨⟨(R u76 Z590 76),(R Z5096 u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5618 u107 107),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u117 Z2746 117),Z6852,(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z4126,Z7843,Z4126,Z4126⟩⟩,⟨⟨(R Z783 u12 12),Z5220,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u117 Z1911 117),(R (R Z5805 u107 107) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7028,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4338⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4666,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1015 88),Z5379,(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨(R Z2185 u110 110),Z6331,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3563,(R Z7288 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z418 65),(R Z4982 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1349 28),(R Z5496 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6723,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3782,Z7607,Z3782,Z3782⟩⟩,⟨⟨Z652,Z5138,Z652,Z652⟩,⟨(R u65 Z1698 65),Z5650,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,Z6878,Z2825,Z2825⟩,Z4181⟩,⟨⟨Z811,Z5245,Z811,Z811⟩,⟨Z1969,(R Z5840 u114 114),Z1969,Z1969⟩,⟨(R (R Z3092 u52 52) u64 64),Z7073,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R (R Z5306 u63 63) u127 127),Z883,Z883⟩,⟨(R u71 Z2013 71),Z5962,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3352,(R Z7170 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z291,Z4905,Z291,Z291⟩,⟨(R u7 Z1143 7),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2256 36),Z6434,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3618,(R Z7393 u52 52),Z3618,Z3618⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5050 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1407 28),(R (R Z5557 u93 93) u107 107),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2637 u52 52),Z6767,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3862,(R Z7774 u52 52),Z3862,Z3862⟩⟩,⟨⟨Z705,Z5173,Z705,Z705⟩,⟨(R u36 Z1773 36),(R (R Z5751 u63 63) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u88 Z2923 88),Z6909,(R u88 Z2923 88),(R u88 Z2923 88)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,(R Z5329 u93 93),Z926,Z926⟩,⟨Z2064,Z6029,Z2064,Z2064⟩,⟨Z3422,Z7219,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z324 71),(R Z4931 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u88 (R Z1231 u87 87) 88),Z5440,(R u88 (R Z1231 u87 87) 88),(R u88 (R Z1231 u87 87) 88)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6614,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3696,Z7493,Z3696,Z3696⟩⟩,⟨⟨(R u76 Z525 76),Z5080,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1515 62),(R Z5599 u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2663,Z6809,Z2663,Z2663⟩,⟨(R Z4068 u93 93),(R Z7810 u52 52),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u71 Z745 71),Z5200,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1836 36),(R (R Z5782 u63 63) u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u121 Z2953 121),(R Z6957 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4302⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,(R (R Z5351 u63 63) u127 127),Z973,Z973⟩,⟨(R u121 Z2126 121),Z6199,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3498,(R Z7270 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z364 71),(R Z4957 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1299 28),(R Z5474 u107 107),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2461,Z6686,Z2461,Z2461⟩,⟨Z3741,Z7558,Z3741,Z3741⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5108 u93 93),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1618 28),(R Z5623 u107 107),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u117 Z2761 117),Z6859,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨(R Z4136 u93 93),(R Z7849 u52 52),(R Z4136 u93 93),(R Z4136 u93 93)⟩⟩,⟨⟨(R u76 Z790 76),(R Z5227 u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1928,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1928,Z1928⟩,⟨Z3018,Z7040,Z3018,Z3018⟩,Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4674 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5383 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2194,Z6350,Z2194,Z2194⟩,⟨Z3570,Z7294,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4990 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R (R Z5502 u63 63) u127 127),Z1379,Z1379⟩,⟨(R u57 Z2509 57),Z6728,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3789,Z7614,Z3789,Z3789⟩⟩,⟨⟨Z657,Z5146,Z657,Z657⟩,⟨Z1706,Z5714,Z1706,Z1706⟩,⟨(R u117 Z2852 117),Z6884,(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),Z5272,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1975 u110 110),(R (R Z5846 u63 63) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3121 u92 92),(R Z7080 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R (R Z4400 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z895,(R Z5313 u93 93),Z895,Z895⟩,⟨(R u71 Z2021 71),Z5982,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3372,Z7179,Z3372,Z3372⟩⟩,⟨⟨Z295,(R Z4912 u107 107),Z295,Z295⟩,⟨(R u7 Z1149 7),Z5415,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2284 76),Z6478,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3644,Z7415,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z482 76),Z5057,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5564 u93 93),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2645,Z6776,Z2645,Z2645⟩,⟨Z3873,(R Z7780 u52 52),Z3873,Z3873⟩⟩,⟨⟨(R u7 Z714 7),(R Z5181 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5759 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2939 57),Z6919,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4584,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z942,(R (R Z5334 u93 93) u114 114),Z942,Z942⟩,⟨(R Z2077 u100 100),Z6067,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3430,(R Z7225 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z331 71),Z4939,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R Z5455 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,Z6634,Z2402,Z2402⟩,⟨Z3712,Z7531,Z3712,Z3712⟩⟩,⟨⟨(R u76 Z574 76),Z5085,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 Z1520 62),(R (R Z5607 u63 63) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2699,Z6814,Z2699,Z2699⟩,⟨(R Z4086 u107 107),Z7823,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5207 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R Z5793 u107 107),Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z6968,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4646 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 Z997 88),Z5368,(R u88 Z997 88),(R u88 Z997 88)⟩,⟨(R Z2157 u46 46),(R Z6226 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3505,Z7275,Z3505,Z3505⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4966 u93 93),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1322,(R Z5479 u107 107),Z1322,Z1322⟩,⟨(R (R Z2477 u46 46) u64 64),Z6698,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3760,(R Z7564 u52 52),Z3760,Z3760⟩⟩,⟨⟨Z609,Z5116,Z609,Z609⟩,⟨Z1659,Z5633,Z1659,Z1659⟩,⟨(R (R u117 Z2770 117) u125 125),Z6864,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4156 u107 107)⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5822 u63 63) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),Z7054,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5388 u107 107),Z1082,Z1082⟩,⟨Z2210,Z6374,Z2210,Z2210⟩,⟨Z3585,Z7328,Z3585,Z3585⟩⟩,⟨⟨Z447,(R (R Z5020 u63 63) u127 127),Z447,Z447⟩,⟨(R Z1388 u92 92),(R Z5511 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2547 121),Z6741,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3828,Z7624,Z3828,Z3828⟩⟩,⟨⟨Z669,(R Z5151 u114 114),Z669,Z669⟩,⟨(R u36 Z1724 36),(R Z5723 u107 107),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2878,Z6888,Z2878,Z2878⟩,(R Z4200 u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z5283 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),(R Z5855 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z3183 62),(R Z7105 u52 52),(R u62 Z3183 62),(R u62 Z3183 62)⟩,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4434 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,Z5296,Z859,Z859⟩,⟨(R u7 Z1993 7),(R (R Z5867 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3323,Z7148,Z3323,Z3323⟩⟩,⟨⟨Z267,(R (R Z4706 u63 63) u127 127),Z267,Z267⟩,⟨(R u88 Z1105 88),Z5398,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u36 Z2244 36),(R Z6395 u52 52),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3606,Z7367,Z3606,Z3606⟩⟩,⟨⟨(R Z466 u12 12),Z5040,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u28 Z1395 28),(R (R Z5536 u93 93) u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6755,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3835,Z7652,Z3835,Z3835⟩⟩,⟨⟨Z683,(R Z5158 u107 107),Z683,Z683⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5738 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u88 Z2908 88),Z6895,(R u88 Z2908 88),(R u88 Z2908 88)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4556 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z5320,Z911,Z911⟩,⟨(R u36 Z2041 36),Z6002,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3382,Z7195,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z305 7),Z4919,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u88 Z1223 88),(R (R Z5422 u93 93) u107 107),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R Z2316 u46 46),Z6586,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3656,Z7457,Z3656,Z3656⟩⟩,⟨⟨Z491,Z5071,Z491,Z491⟩,⟨Z1470,(R (R Z5575 u93 93) u114 114),Z1470,Z1470⟩,⟨Z2655,Z6789,Z2655,Z2655⟩,⟨Z3878,(R Z7794 u52 52),Z3878,Z3878⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5191 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1822 36),Z5772,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u57 Z2945 57),Z6933,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4598 u107 107) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,Z5342,Z958,Z958⟩,⟨Z2083,(R Z6094 u52 52),Z2083,Z2083⟩,⟨Z3458,(R Z7263 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z338 7),(R Z4946 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6646 u52 52),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3719,Z7543,Z3719,Z3719⟩⟩,⟨⟨(R u76 Z583 76),Z5092,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1585,Z5614,Z1585,Z1585⟩,⟨(R (R Z2715 u100 100) u114 114),Z6848,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨(R (R Z4118 u63 63) u127 127),Z7829,(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨(R Z780 u12 12),Z5215,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u117 Z1903 117),(R Z5800 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7011,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4318⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4656,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 Z1008 88),Z5375,(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨Z2164,Z6319,Z2164,Z2164⟩,⟨Z3528,(R Z7285 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z5492,Z1341,Z1341⟩,⟨Z2498,Z6716,Z2498,Z2498⟩,⟨Z3776,Z7602,Z3776,Z3776⟩⟩,⟨⟨Z647,Z5122,Z647,Z647⟩,⟨(R u65 Z1692 65),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2812 126),Z6874,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4172⟩,⟨⟨(R u76 Z802 76),Z5240,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1962,Z5835,Z1962,Z1962⟩,⟨(R u121 Z3059 121),(R Z7066 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4446 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,(R (R (R Z5302 u63 63) u114 114) u127 127),Z877,Z877⟩,⟨(R u71 Z2007 71),Z5954,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3337,(R Z7165 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z287,(R (R Z4730 u63 63) u127 127),Z287,Z287⟩,⟨(R u88 Z1118 88),(R Z5403 u114 114),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u36 Z2250 36),Z6418,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3613,Z7380,Z3613,Z3613⟩⟩,⟨⟨Z472,(R Z5045 u114 114),Z472,Z472⟩,⟨(R u28 Z1401 28),(R Z5549 u93 93),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2613,Z6760,Z2613,Z2613⟩,⟨Z3859,Z7769,Z3859,Z3859⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5163 u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1763 u114 114),Z5745,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2916,(R Z6899 u52 52),Z2916,Z2916⟩,Z4242⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4566 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z915 u114 114),Z5325,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u36 Z2048 36),Z6018,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3388,Z7212,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z319 71),Z4924,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u88 Z1228 88),(R Z5434 u107 107),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2339,Z6603,Z2339,Z2339⟩,⟨Z3675,(R Z7481 u52 52),Z3675,Z3675⟩⟩,⟨⟨(R Z517 u12 12),Z5077,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 Z1509 62),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2660,Z6801,Z2660,Z2660⟩,⟨Z4056,Z7802,Z4056,Z4056⟩⟩,⟨⟨(R u71 Z739 71),Z5197,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1829 36),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u121 Z2949 121),Z6941,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4614 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u87 87),Z5347,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u121 Z2115 121),Z6178,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3472,Z7267,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z361 71),(R Z4952 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z5468,Z1288,Z1288⟩,⟨(R (R Z2453 u107 107) u127 127),Z6674,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3735,(R Z7550 u52 52),Z3735,Z3735⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5100,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5619 u107 107) u114 114),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u117 Z2748 117),(R Z6854 u52 52),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z4128,(R Z7844 u52 52),Z4128,Z4128⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5221 u63 63) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u117 Z1914 117),(R (R (R (R Z5806 u63 63) u107 107) u114 114) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7029 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4342⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4668,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1020 u92 92),Z5380,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2186,Z6334,Z2186,Z2186⟩,⟨Z3564,Z7289,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z424 65),(R Z4985 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1350 28),(R Z5497 u114 114),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2505 u128 128),Z6724,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3783,Z7608,Z3783,Z3783⟩⟩,⟨⟨Z653,Z5141,Z653,Z653⟩,⟨(R u65 Z1700 65),(R (R Z5651 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2846 u53 53) u63 63),(R Z6879 u52 52),(R (R Z2846 u53 53) u63 63),(R (R Z2846 u53 53) u63 63)⟩,Z4182⟩,⟨⟨(R u1 Z814 1),(R (R Z5246 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1971 u110 110),(R Z5841 u114 114),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3105,Z7074,Z3105,Z3105⟩,(R Z4394 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4466 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,Z5310,Z885,Z885⟩,⟨(R u71 Z2016 71),Z5966,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,(R Z7172 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z292,Z4906,Z292,Z292⟩,⟨(R u7 Z1145 7),Z5409,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2259 36),(R Z6442 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3619,Z7406,Z3619,Z3619⟩⟩,⟨⟨(R u76 Z479 76),Z5054,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1409 28),(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2638 u52 52),Z6772,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3863,Z7777,Z3863,Z3863⟩⟩,⟨⟨(R u7 Z707 7),Z5176,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,(R (R Z5752 u63 63) u127 127),Z1791,Z1791⟩,⟨(R Z2925 u128 128),Z6914,(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4578,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,(R Z5330 u93 93),Z938,Z938⟩,⟨Z2070,Z6030,Z2070,Z2070⟩,⟨Z3425,Z7220,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z326 71),Z4932,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u88 (R Z1232 u87 87) 88),Z5441,(R u88 (R Z1232 u87 87) 88),(R u88 (R Z1232 u87 87) 88)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6615,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3707,Z7494,Z3707,Z3707⟩⟩,⟨⟨Z531,Z5081,Z531,Z531⟩,⟨(R u62 Z1516 62),(R Z5602 u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2664,Z6810,Z2664,Z2664⟩,⟨Z4080,Z7812,Z4080,Z4080⟩⟩,⟨⟨(R u71 Z746 71),(R Z5202 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5786,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u121 Z2955 121),Z6962,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4304⟩⟩,⟨⟨⟨Z87,Z4624,Z87,Z87⟩,⟨(R u28 Z978 28),Z5363,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2128 121),Z6203,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3500,Z7271,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z365 71),(R Z4960 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1300 28),(R (R Z5475 u107 107) u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2463,Z6690,Z2463,Z2463⟩,⟨Z3756,(R Z7559 u52 52),Z3756,Z3756⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5109 u93 93) u114 114),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6860,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z4150,(R Z7851 u52 52),Z4150,Z4150⟩⟩,⟨⟨(R u76 Z791 76),(R Z5228 u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1931,(R Z5814 u107 107),Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z7044,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4352⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4682 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1056 117),(R (R Z5384 u107 107) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2196,Z6354,Z2196,Z2196⟩,⟨Z3581,Z7298,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z431 65),Z5010,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,Z5506,Z1381,Z1381⟩,⟨(R u57 Z2515 57),(R Z6729 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3823,Z7615,Z3823,Z3823⟩⟩,⟨⟨Z658,(R (R Z5147 u63 63) u127 127),Z658,Z658⟩,⟨Z1712,Z5715,Z1712,Z1712⟩,⟨(R u117 Z2854 117),Z6885,(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),Z5275,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1976 u110 110),Z5850,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7093 u52 52),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4528,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z901,Z5314,Z901,Z901⟩,⟨(R u71 Z2022 71),Z5993,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3373,Z7185,Z3373,Z3373⟩⟩,⟨⟨Z296,Z4914,Z296,Z296⟩,⟨(R u88 Z1219 88),(R (R Z5416 u63 63) u127 127),(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨(R u76 Z2287 76),(R Z6486 u52 52),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3647,Z7417,Z3647,Z3647⟩⟩,⟨⟨Z483,Z5058,Z483,Z483⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2646,Z6780,Z2646,Z2646⟩,⟨Z3874,Z7787,Z3874,Z3874⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5760 u63 63) u107 107) u127 127),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2940 57),Z6923,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4586 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5337 u93 93),Z943,Z943⟩,⟨(R Z2078 u100 100),Z6070,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3441,Z7235,Z3441,Z3441⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4941,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 Z1242 57),Z5457,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2406,Z6635,Z2406,Z2406⟩,⟨Z3713,Z7535,Z3713,Z3713⟩⟩,⟨⟨(R u76 Z576 76),Z5086,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1553,(R Z5608 u107 107),Z1553,Z1553⟩,⟨Z2701,Z6815,Z2701,Z2701⟩,⟨Z4096,Z7824,Z4096,Z4096⟩⟩,⟨⟨Z758,(R Z5208 u93 93),Z758,Z758⟩,⟨(R Z1894 u53 53),(R Z5794 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2962 121),(R Z6969 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4648 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1000,Z5370,Z1000,Z1000⟩,⟨(R Z2159 u46 46),Z6245,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3506,(R Z7276 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z369 71),(R Z4969 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5480 u63 63) u107 107) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6702 u52 52),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3761,(R Z7576 u52 52),Z3761,Z3761⟩⟩,⟨⟨Z621,Z5117,Z621,Z621⟩,⟨(R u1 Z1663 1),Z5635,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6865,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4162⟩,⟨⟨(R u76 Z797 76),Z5236,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1951,(R Z5825 u114 114),Z1951,Z1951⟩,⟨(R u57 Z3033 57),Z7055,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R (R Z5389 u63 63) u107 107) u127 127),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2212,Z6378,Z2212,Z2212⟩,⟨Z3589,Z7329,Z3589,Z3589⟩⟩,⟨⟨Z450,(R Z5022 u107 107),Z450,Z450⟩,⟨(R Z1389 u92 92),(R Z5518 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2548 121),(R Z6746 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3829,(R Z7625 u52 52),Z3829,Z3829⟩⟩,⟨⟨(R Z675 u46 46),Z5152,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u36 Z1726 36),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6889,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4212⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z7116 u52 52),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4436 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R (R Z5297 u63 63) u127 127),Z864,Z864⟩,⟨(R u7 Z1995 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,(R Z7150 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z268,Z4722,Z268,Z268⟩,⟨(R u88 Z1106 88),Z5400,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2245,Z6398,Z2245,Z2245⟩,⟨Z3609,(R Z7375 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5041 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1396 28),(R Z5540 u93 93),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6756,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3840,Z7656,Z3840,Z3840⟩⟩,⟨⟨Z689,(R (R Z5159 u107 107) u114 114),Z689,Z689⟩,⟨(R Z1760 u100 100),(R Z5740 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2910,Z6896,Z2910,Z2910⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4560,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z912 u114 114),(R Z5321 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z2042 36),Z6006,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3384,(R Z7200 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4920 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u88 Z1225 88),(R Z5424 u93 93),(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨(R Z2318 u46 46),Z6587,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3658,Z7461,Z3658,Z3658⟩⟩,⟨⟨Z493,(R (R Z5072 u63 63) u127 127),Z493,Z493⟩,⟨Z1472,(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),Z1472,Z1472⟩,⟨Z2656,(R Z6791 u52 52),Z2656,Z2656⟩,⟨Z3879,Z7798,Z3879,Z3879⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5192 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1823 36),(R (R Z5773 u63 63) u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u57 Z2946 57),Z6937,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4280 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4602 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z964 u87 87),(R Z5343 u107 107),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u57 Z2086 57),Z6142,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3469,Z7264,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z339 7),Z4947,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R Z5464 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2449 u107 107),(R Z6647 u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3721,(R Z7544 u52 52),Z3721,Z3721⟩⟩,⟨⟨(R u76 Z585 76),(R Z5093 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5615,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6849,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨(R (R Z4120 u63 63) u127 127),(R Z7830 u52 52),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨(R Z781 u12 12),(R Z5216 u114 114),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u117 Z1905 117),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7014 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4330⟩⟩,⟨⟨⟨Z141,Z4662,Z141,Z141⟩,⟨(R u88 Z1009 88),(R Z5376 u114 114),(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨Z2171,Z6322,Z2171,Z2171⟩,⟨Z3531,Z7286,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z398 1),Z4980,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1346 28),(R (R Z5493 u63 63) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6717,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3778,(R Z7603 u52 52),Z3778,Z3778⟩⟩,⟨⟨(R Z650 u93 93),Z5125,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1694 65),Z5645,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2813 126),Z6875,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4178⟩,⟨⟨(R u76 Z803 76),(R Z5241 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1963,(R (R Z5836 u63 63) u127 127),Z1963,Z1963⟩,⟨(R (R Z3069 u107 107) u127 127),Z7068,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4384 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4450,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z879,Z5304,Z879,Z879⟩,⟨(R u71 Z2010 71),Z5958,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3341,Z7167,Z3341,Z3341⟩⟩,⟨⟨Z288,(R (R Z4732 u63 63) u127 127),Z288,Z288⟩,⟨(R Z1127 u94 94),(R Z5405 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2253 36),Z6422,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3614,(R Z7390 u52 52),Z3614,Z3614⟩⟩,⟨⟨Z476,(R (R (R Z5046 u63 63) u114 114) u127 127),Z476,Z476⟩,⟨(R u28 Z1403 28),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2632,Z6761,Z2632,Z2632⟩,⟨Z3860,Z7771,Z3860,Z3860⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5164 u63 63) u107 107) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5746 u63 63) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u88 Z2917 88),Z6900,(R u88 Z2917 88),(R u88 Z2917 88)⟩,Z4244⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4568 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z916 u114 114),(R (R Z5326 u63 63) u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2054,(R Z6022 u52 52),Z2054,Z2054⟩,⟨Z3413,(R Z7213 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z320 71),Z4926,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u88 (R Z1229 u87 87) 88),Z5436,(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6610,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3677,(R Z7484 u52 52),Z3677,Z3677⟩⟩,⟨⟨(R Z518 u12 12),Z5078,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1510 62),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2661,Z6802,Z2661,Z2661⟩,⟨Z4060,Z7808,Z4060,Z4060⟩⟩,⟨⟨(R u71 Z740 71),Z5198,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1831 36),Z5780,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u121 Z2951 121),Z6942,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4616 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,Z5349,Z970,Z970⟩,⟨(R u121 Z2117 121),Z6182,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3489,Z7268,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z362 71),Z4953,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1290 28),Z5471,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2454,(R Z6682 u52 52),Z2454,Z2454⟩,⟨Z3737,(R Z7555 u52 52),Z3737,Z3737⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5101 u63 63) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1606,(R Z5620 u107 107),Z1606,Z1606⟩,⟨(R u117 Z2751 117),Z6856,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z4130,(R Z7846 u52 52),Z4130,Z4130⟩⟩,⟨⟨(R u76 Z785 76),(R Z5222 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1919,(R Z5808 u107 107),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7032 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4670 u63 63) u127 127),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1023,(R (R Z5381 u63 63) u127 127),Z1023,Z1023⟩,⟨(R Z2187 u110 110),Z6338,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3566,(R Z7290 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z427 65),Z4986,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R (R (R Z5498 u63 63) u114 114) u127 127),Z1358,Z1358⟩,⟨(R (R Z2506 u110 110) u128 128),Z6726,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3784,Z7609,Z3784,Z3784⟩⟩,⟨⟨Z654,(R Z5142 u114 114),Z654,Z654⟩,⟨(R u65 Z1701 65),(R (R Z5652 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2848 u53 53),Z6880,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4183⟩,⟨⟨(R u1 Z817 1),Z5266,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1972 u110 110),(R (R (R Z5842 u63 63) u114 114) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7075,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4467 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z891,(R (R Z5311 u63 63) u127 127),Z891,Z891⟩,⟨(R u71 Z2018 71),Z5974,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,Z7174,Z3355,Z3355⟩⟩,⟨⟨Z293,(R Z4907 u93 93),Z293,Z293⟩,⟨(R u7 Z1146 7),Z5410,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2280,Z6462,Z2280,Z2280⟩,⟨Z3620,(R Z7409 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5055 u63 63) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1412 28),(R Z5559 u93 93),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2642,Z6774,Z2642,Z2642⟩,⟨Z3866,Z7778,Z3866,Z3866⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5177 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1803,(R Z5754 u107 107),Z1803,Z1803⟩,⟨(R u57 Z2933 57),(R Z6915 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4256⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4580,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,(R (R Z5331 u93 93) u107 107),Z940,Z940⟩,⟨Z2071,Z6031,Z2071,Z2071⟩,⟨Z3427,Z7223,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z327 71),Z4935,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u88 (R Z1233 u87 87) 88),(R (R Z5442 u63 63) u127 127),(R u88 (R Z1233 u87 87) 88),(R u88 (R Z1233 u87 87) 88)⟩,⟨(R Z2347 u125 125),(R Z6622 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3708,Z7497,Z3708,Z3708⟩⟩,⟨⟨(R Z545 u107 107),(R Z5082 u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 Z1518 62),Z5603,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2665,Z6811,Z2665,Z2665⟩,⟨Z4082,(R Z7813 u52 52),Z4082,Z4082⟩⟩,⟨⟨(R u71 Z748 71),Z5203,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u36 Z1842 36) u52 52),(R (R Z5787 u63 63) u127 127),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u121 Z2956 121),Z6963,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4308⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4640,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z984 28),(R Z5364 u107 107),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2136,Z6206,Z2136,Z2136⟩,⟨Z3501,Z7273,Z3501,Z3501⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4964,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u28 Z1302 28),(R Z5476 u107 107),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2472,(R Z6694 u52 52),Z2472,Z2472⟩,⟨Z3758,Z7561,Z3758,Z3758⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5113 u93 93),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u88 Z1640 88),(R (R Z5631 u63 63) u127 127),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6861 u52 52),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4152⟩,⟨⟨Z794,(R (R Z5229 u93 93) u114 114),Z794,Z794⟩,⟨Z1937,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1937,Z1937⟩,⟨(R u57 Z3021 57),Z7046,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4358⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4686 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5385 u107 107),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2198,Z6366,Z2198,Z2198⟩,⟨Z3582,Z7299,Z3582,Z3582⟩⟩,⟨⟨Z436,(R (R Z5011 u63 63) u127 127),Z436,Z436⟩,⟨Z1384,(R (R Z5507 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u57 Z2516 57),Z6731,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3824,(R Z7616 u52 52),Z3824,Z3824⟩⟩,⟨⟨Z663,(R Z5148 u107 107),Z663,Z663⟩,⟨Z1720,(R (R Z5716 u63 63) u127 127),Z1720,Z1720⟩,⟨(R u117 Z2863 117),Z6886,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z5276 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,(R (R Z5851 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7098,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4414 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4534,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z902,Z5316,Z902,Z902⟩,⟨(R u71 Z2023 71),Z5994,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3375,(R Z7186 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z297,(R Z4915 u114 114),Z297,Z297⟩,⟨(R u88 Z1220 88),(R (R Z5417 u63 63) u127 127),(R u88 Z1220 88),(R u88 Z1220 88)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6569,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3651,Z7419,Z3651,Z3651⟩⟩,⟨⟨Z484,Z5060,Z484,Z484⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5566 u93 93) u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2648,Z6785,Z2648,Z2648⟩,⟨Z3875,(R Z7789 u52 52),Z3875,Z3875⟩⟩,⟨⟨(R u7 Z719 7),Z5184,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u107 107),Z5766,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2942 57),Z6924,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4272⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4588 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z945,(R Z5338 u93 93),Z945,Z945⟩,⟨(R Z2079 u100 100),Z6074,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3445,Z7258,Z3445,Z3445⟩⟩,⟨⟨Z334,Z4942,Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5458 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2408,Z6637,Z2408,Z2408⟩,⟨Z3715,Z7539,Z3715,Z3715⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5087 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1554,Z5610,Z1554,Z1554⟩,⟨Z2710,(R Z6816 u52 52),Z2710,Z2710⟩,⟨Z4110,(R Z7825 u52 52),Z4110,Z4110⟩⟩,⟨⟨Z773,Z5209,Z773,Z773⟩,⟨Z1899,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1899,Z1899⟩,⟨(R u121 Z2963 121),Z7001,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4650 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 Z1002 88),Z5371,(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨Z2160,Z6266,Z2160,Z2160⟩,⟨Z3509,(R Z7281 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z4972 u93 93),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5487 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2485,(R Z6710 u52 52),Z2485,Z2485⟩,⟨Z3762,Z7597,Z3762,Z3762⟩⟩,⟨⟨Z626,(R Z5118 u107 107),Z626,Z626⟩,⟨(R u1 Z1666 1),Z5636,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6866,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,(R Z4166 u114 114)⟩,⟨⟨Z798,Z5237,Z798,Z798⟩,⟨Z1953,(R (R (R Z5827 u63 63) u114 114) u127 127),Z1953,Z1953⟩,⟨(R u57 Z3034 57),Z7059,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4698,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5392,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2213,Z6382,Z2213,Z2213⟩,⟨Z3593,(R Z7330 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z459,(R (R Z5023 u107 107) u114 114),Z459,Z459⟩,⟨(R Z1390 u92 92),(R Z5519 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6748,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3830,Z7627,Z3830,Z3830⟩⟩,⟨⟨(R Z678 u46 46),Z5154,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1729,(R Z5732 u114 114),Z1729,Z1729⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z6892,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,Z4214⟩,⟨⟨(R u65 Z853 65),Z5290,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3204 126),Z7142,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R (R Z4420 u63 63) u93 93) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27601 ok27601)
