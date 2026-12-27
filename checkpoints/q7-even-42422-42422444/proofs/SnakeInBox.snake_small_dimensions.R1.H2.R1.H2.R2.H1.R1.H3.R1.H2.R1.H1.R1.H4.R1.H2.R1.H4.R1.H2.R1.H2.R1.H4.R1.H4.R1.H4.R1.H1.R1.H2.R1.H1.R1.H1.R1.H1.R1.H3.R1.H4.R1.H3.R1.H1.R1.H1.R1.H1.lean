import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s34965 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987274916986924) (lf 7969876249829001691198) (lf 57349)) (node (lf 99517413499013) (lf 98967589650476) (lf 99517413499013) (lf 99517413499013)) (node (lf 729169) (lf 1080969471202115648) (lf 729169) (lf 729169)) (node (lf 132507124990160) (lf 1130517866820010022) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1155211) (lf 1035940071326973963) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 1080958476085919788) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353741) (lf 1008923970986836054) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449862207) (lf 999910175803162698) (lf 7449862207) (lf 7449862207))) (node (node (lf 12013756563) (lf 9150359765465805717532) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 1008905279289163828) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 1130494775062216712) (lf 15101272277) (lf 15101272277)) (node (lf 3375405) (lf 8191291192222633558024) (lf 3375405) (lf 3375405))) (node (node (lf 10478020867438799962124) (lf 1116978477548732444) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819316894) (lf 15033253984) (lf 12819316894) (lf 12819316894)) (node (lf 127008828350631) (lf 1103489670912180246) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506533) (lf 7674593214670058078230) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335431) (lf 12886040640) (lf 8781650092559614853200) (lf 1335431)) (node (lf 1384489) (lf 117659287601196) (lf 1384489) (lf 1384489)) (node (lf 13691871370) (lf 8486457149184428113996) (lf 13691871370) (lf 13691871370)) (node (lf 2056437) (lf 1130525563669954602) (lf 2056437) (lf 2056437))) (node (node (lf 112711552966797) (lf 6711623691) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 131953475846196) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 126450683117658) (lf 14430134419) (lf 14430134419)) (node (lf 3383707) (lf 8781280757807751200776) (lf 3383707) (lf 3383707))) (node (node (lf 14295670933) (lf 10469720092) (lf 14295670933) (lf 14295670933)) (node (lf 8120705077) (lf 112162668904506) (lf 8120705077) (lf 8120705077)) (node (lf 14832803997) (lf 1130522262853320712) (lf 14832803997) (lf 14832803997)) (node (lf 3277113) (lf 909804095509102604) (lf 3277113) (lf 3277113))) (node (node (lf 6375612447) (lf 9150395800859894513704) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 864793389076840506) (lf 5033746499) (lf 5033746499)) (node (lf 7584145449) (lf 1130511268944838682) (lf 7584145449) (lf 7584145449)) (node (lf 3187075) (lf 7305658335394219212826) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 16107266160) (lf 4630618117) (lf 4630618117)) (node (lf 3288670217) (lf 864785692495446060) (lf 3288670217) (lf 3288670217)) (node (lf 121509793849485) (lf 8855473095452583051340) (lf 121509793849485) (lf 121509793849485)) (node (lf 991349) (lf 1103489673596534846) (lf 991349) (lf 991349))) (node (node (lf 1302667) (lf 1117015860944044043) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 864790091213045812) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 9150666047623862812768) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 1071931485487104008) (lf 3195157) (lf 3195157))) (node (node (lf 14563860617) (lf 864776896402423836) (lf 14563860617) (lf 14563860617)) (node (lf 11584834534455803985946) (lf 136352327729216) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1843297) (lf 1130511268005314572) (lf 1843297) (lf 1843297)) (node (lf 3260747) (lf 7231979437793722482700) (lf 3260747) (lf 3260747))) (node (node (lf 10625756950164884652048) (lf 8264979106917989695528) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6778691653) (lf 1008908577555562554) (lf 6778691653) (lf 6778691653)) (node (lf 1630363545429098570) (lf 138001863180320) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1138695) (lf 891820483057057824) (lf 1138695) (lf 1138695)))) (node (node (node (lf 581639) (lf 1116994971498381370) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 8265105209906579554348) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 8855446078252865290324) (lf 6376005711) (lf 6376005711)) (node (lf 991321) (lf 1130522266879852612) (lf 991321) (lf 991321))) (node (node (lf 14026940557) (lf 7822176177757792567324) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833297) (lf 8486457135990288580660) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 138000118751274) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522845) (lf 7305766411889671651336) (lf 3522845) (lf 3522845))) (node (node (lf 102815008792731) (lf 8855401011470265925660) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362575901) (lf 136353669906516) (lf 4362575901) (lf 4362575901)) (node (lf 123709823844560) (lf 1103478675661520916) (lf 123709823844560) (lf 123709823844560)) (node (lf 3391835) (lf 792714901499150356) (lf 3391835) (lf 3391835))) (node (node (lf 12013887651) (lf 963862685274521640) (lf 12013887651) (lf 12013887651)) (node (lf 126458200121478) (lf 7896161332227578953792) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449960495) (lf 1130514568150859812) (lf 7449960495) (lf 7449960495)) (node (lf 11543085067) (lf 7453277330577507614758) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 155659) (lf 954862082686615563) (lf 7674737355146901635140) (lf 155659)) (node (lf 810742502000967812) (lf 7896017206044386557996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (node (lf 132506990543024) (lf 1103512761730449446) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1155085) (lf 963886874261880843) (lf 1155085) (lf 1155085)) (node (lf 11068316686594672508964) (lf 1116987273641803820) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 131956429430988) (lf 1035945568885309526) (lf 131956429430988) (lf 131956429430988)) (node (lf 210014103650366) (lf 1130525566220091472) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 46732801187861) (lf 7822230220953321111580) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187605) (lf 9150593965840568942644) (lf 3557187605) (lf 3557187605)) (node (lf 52232909905995) (lf 1130500272620437512) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522861) (lf 7453160222693544607756) (lf 3522861) (lf 3522861))) (node (node (lf 121506572230805) (lf 1116978477548781596) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592305) (lf 868452) (lf 4362592305) (lf 4362592305)) (node (lf 1108016365720846534) (lf 1130514567211335702) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3441003) (lf 7674737329858134196246) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1597579) (lf 14362435670) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 11543593004) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 963882477557563468) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056439) (lf 1103489672657010736) (lf 2056439) (lf 2056439))) (node (node (lf 7527046286980976582794) (lf 126453166162010) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 7822257255745224917044) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308436063486623812) (lf 126450951569498) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260681) (lf 7674521149379438624776) (lf 3260681) (lf 3260681))) (node (node (lf 7822230220957683957892) (lf 131951865233436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 171531867521064) (lf 126456320278586) (lf 171531867521064) (lf 171531867521064)) (node (lf 53332690034775) (lf 1130534357481406472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506491) (lf 7453223273088327909388) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 116559507521576) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 9150449853951027707962) (lf 13624713411) (lf 13624713411)) (node (lf 925797) (lf 1130522264061280282) (lf 925797) (lf 925797)) (node (lf 3416479) (lf 7674611231267590848538) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 864793387331960839) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824421) (lf 864785693569187884) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724033677) (lf 963886874530332756) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 1130514569895690302) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 131950724382820) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672361) (lf 9150449850652492824628) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 131948912394340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277079) (lf 6272640657369000624136) (lf 3277079) (lf 3277079))) (node (node (lf 14496743572) (lf 8855301932278463594524) (lf 14496743572) (lf 14496743572)) (node (lf 105015911211163) (lf 123158993305676) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 1103496267310956556) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490125) (lf 7453367388276404027404) (lf 3490125) (lf 3490125))) (node (node (lf 2617548835) (lf 8265006128515753967656) (lf 2617548835) (lf 2617548835)) (node (lf 116561924366530) (lf 1116994970223067194) (lf 116561924366530) (lf 116561924366530)) (node (lf 16175177933) (lf 134704670638112) (lf 16175177933) (lf 16175177933)) (node (lf 10469212171) (lf 936859778536783904) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1630343) (lf 105559827677195) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1008900880974168108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1080980466318475348) (lf 7449731147) (lf 7449731147)) (node (lf 16712106200) (lf 1130534361507938372) (lf 16712106200) (lf 16712106200))) (node (node (lf 1204243) (lf 8855193845887406506012) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 963869282344288308) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769431) (lf 138004682154094) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277089) (lf 7453367386077380771848) (lf 3277089) (lf 3277089))) (node (node (lf 837756402579759242) (lf 1035913683048022044) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564735) (lf 126458199326806) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1130512368053829652) (lf 7181492323) (lf 7181492323)) (node (lf 3539291) (lf 936830091722489876) (lf 3539291) (lf 3539291))) (node (node (lf 29140078370853) (lf 92365688356904) (lf 29140078370853) (lf 29140078370853)) (node (lf 581701) (lf 8486457142587358347328) (lf 581701) (lf 581701)) (node (lf 1966319) (lf 1103503965503078436) (lf 1966319) (lf 1966319)) (node (lf 864785690750451723) (lf 8781650069469870669862) (lf 864785690750451723) (lf 864785690750451723))))) (node (node (node (node (lf 548899) (lf 98963160465419) (lf 7969930296323065118788) (lf 548899)) (node (lf 10847144904496058220550) (lf 8486313016404165951532) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 58829979623499) (lf 1080969471202197568) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 1130507971483648042) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 1117009264881107028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 112162266251316) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 1035945569153761366) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 1103512765488545886) (lf 3227907) (lf 3227907))) (node (node (lf 14295408787) (lf 8486313007608072929308) (lf 14295408787) (lf 14295408787)) (node (lf 33538661720085) (lf 1116991671688265780) (lf 33538661720085) (lf 33538661720085)) (node (lf 1558297154224275482) (lf 1130511267736879112) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260721) (lf 7010456379322219577356) (lf 3260721) (lf 3260721))) (node (node (lf 120956816408724) (lf 774711500924616744) (lf 120956816408724) (lf 120956816408724)) (node (lf 4362477601) (lf 131956831289446) (lf 4362477601) (lf 4362477601)) (node (lf 1108016365720617126) (lf 1130534358420930582) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3285391) (lf 765696601867157530) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 15033524320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 7822257251347178405932) (lf 2751782921) (lf 2751782921)) (node (lf 12248998395249496195084) (lf 1035940071327088716) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056419) (lf 1103492971191943216) (lf 2056419) (lf 2056419))) (node (node (lf 253963) (lf 9329000538) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 837768493448773684) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 136347495776346) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 7231817306008113594376) (lf 3244301) (lf 3244301))) (node (node (lf 1252047977422446610) (lf 7822257242551085383708) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 34638710399003) (lf 116561118134336) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087631) (lf 137998104789004) (lf 6376087631) (lf 6376087631)) (node (lf 3309887) (lf 7010528436916257636364) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 11275108392) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 9150503897146556252218) (lf 14161600707) (lf 14161600707)) (node (lf 827433) (lf 137999715434528) (lf 827433) (lf 827433)) (node (lf 3539325) (lf 7305793443383040573466) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074117765) (lf 102260621656071) (lf 11074117765) (lf 11074117765)) (node (lf 96768366002340) (lf 8486421102795223040044) (lf 96768366002340) (lf 96768366002340)) (node (lf 8707854109071898132676) (lf 9150548947436481200212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 991351) (lf 1130525565012131902) (lf 991351) (lf 991351))) (node (node (lf 2214731785) (lf 1117019159478976523) (lf 2214731785) (lf 2214731785)) (node (lf 91882494582086001678942224) (lf 918833286741590068) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415303) (lf 9150666050922397696102) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244315) (lf 8191102041038283653128) (lf 3244315) (lf 3244315))) (node (node (lf 50029725442067) (lf 954848888949997596) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998013082) (lf 136353133035596) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12986944728738332016672) (lf 1130525561656688652) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424597) (lf 7674737324360576057356) (lf 3424597) (lf 3424597))) (node (node (lf 6644129827) (lf 918826689000734760) (lf 6644129827) (lf 6644129827)) (node (lf 954875284410613892) (lf 8855473085556978401338) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1957999) (lf 1130494776941264932) (lf 1957999) (lf 1957999)) (node (lf 1035913683047514123) (lf 7453250307880231714852) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 11342520453) (lf 1080969471201902599) (lf 11342520453) (lf 11342520453)) (node (lf 94569476931722) (lf 1080958476085837868) (lf 94569476931722) (lf 94569476931722)) (node (lf 1712209) (lf 1080980466318524500) (lf 1712209) (lf 1712209)) (node (lf 2056413) (lf 1103500669249847366) (lf 2056413) (lf 2056413))) (node (node (lf 3422773267) (lf 7084324429206577840156) (lf 3422773267) (lf 3422773267)) (node (lf 1080969475564830864) (lf 8855401024664405458996) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8120901717) (lf 1130484879457419272) (lf 8120901717) (lf 8120901717)) (node (lf 3211559) (lf 8781532959386884407304) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236565) (lf 1008892085149630492) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592303) (lf 15033172058) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 1130534358286712852) (lf 6778560549) (lf 6778560549)) (node (lf 3408225) (lf 7453250299084138692628) (lf 3408225) (lf 3408225))) (node (node (lf 55528894275589) (lf 1035920280117870632) (lf 55528894275589) (lf 55528894275589)) (node (lf 729159) (lf 8265105220901695832128) (lf 729159) (lf 729159)) (node (lf 7584211025) (lf 1130500274633703462) (lf 7584211025) (lf 7584211025)) (node (lf 94564040146955) (lf 8191210146121038413866) (lf 94564040146955) (lf 94564040146955))))) (node (node (node (node (lf 1335429) (lf 12482723847) (lf 7969930297422576746566) (lf 1335429)) (node (lf 92370185240710) (lf 102266124582956) (lf 92370185240710) (lf 92370185240710)) (node (lf 99740291179273090748661770) (lf 1080969471202246720) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 1130512369530224682) (lf 811059) (lf 811059))) (node (node (lf 112710479126669) (lf 1035945568885194763) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125925) (lf 123157382692916) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430150867) (lf 123152013983834) (lf 14430150867) (lf 14430150867)) (node (lf 3293443) (lf 6272523563778688778248) (lf 3293443) (lf 3293443))) (node (node (lf 12147990677) (lf 102265050841116) (lf 12147990677) (lf 12147990677)) (node (lf 134152566751380) (lf 1080962874132480052) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101305045) (lf 1130514566271811592) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 7969687071156861091852) (lf 3506485) (lf 3506485))) (node (node (lf 1302559) (lf 7084360464600666636328) (lf 1302559) (lf 1302559)) (node (lf 12953567408) (lf 136355548954736) (lf 12953567408) (lf 12953567408)) (node (lf 843877) (lf 1130496975293464602) (lf 843877) (lf 843877)) (node (lf 3359091) (lf 972862187813208090) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483101701) (lf 15436144742) (lf 2483101701) (lf 2483101701)) (node (lf 3288670245) (lf 837764095804915756) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 9150593979034708475980) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 1130522265537675312) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 123152013983755) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 7822284277342989189172) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 1080987063388242016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244303) (lf 882780298318970888) (lf 3244303) (lf 3244303))) (node (node (lf 14429708439) (lf 837755299711893532) (lf 14429708439) (lf 14429708439)) (node (lf 34638576050203) (lf 12885721152) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269340830) (lf 1130496974353940492) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260743) (lf 7674611223571009454092) (lf 3260743) (lf 3260743))) (node (node (lf 14966841503) (lf 136350717116456) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 963872580879171642) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 991273) (lf 138000520839200) (lf 991273) (lf 991273)) (node (lf 3441023) (lf 909820588183601184) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221798021) (lf 1008908580441292858) (lf 13221798021) (lf 13221798021)) (node (lf 96768365985928) (lf 954857685714108460) (lf 96768365985928) (lf 96768365985928)) (node (lf 8707854107422429315212) (lf 1080980466318393428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130791) (lf 1130514570298343492) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436088337) (lf 6641584557038233780252) (lf 5436088337) (lf 5436088337)) (node (lf 97318390276241) (lf 9150503893848021368884) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798002144061571222) (lf 137998776573974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3391773) (lf 7453250292487068925960) (lf 3391773) (lf 3391773))) (node (node (lf 85231410240267290920763402) (lf 8855392004271011168284) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124077) (lf 14227898452) (lf 4094124077) (lf 4094124077)) (node (lf 1013431976714764496) (lf 134700106776596) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408215) (lf 693635708623208468) (lf 3408215) (lf 3408215))) (node (node (lf 15235063971) (lf 954855486019764264) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 918839883140268096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 1103489671851704356) (lf 7584211023) (lf 7584211023)) (node (lf 11275427880) (lf 8191210142822503530532) (lf 11275427880) (lf 11275427880)))) (node (node (node (lf 106507) (lf 112159514902604) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 1008900881645305900) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1035945568885227606) (lf 62128917192781) (lf 62128917192781)) (node (lf 137455329968348) (lf 1103512763877933126) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 12013707411) (lf 8264916049926136627228) (lf 12013707411) (lf 12013707411)) (node (lf 3959840787) (lf 1035926877187555380) (lf 3959840787) (lf 3959840787)) (node (lf 14564384981) (lf 134699301470216) (lf 14564384981) (lf 14564384981)) (node (lf 3195179) (lf 8191246156226359771144) (lf 3195179) (lf 3195179))) (node (node (lf 33537051025429) (lf 9150593952646429409308) (lf 33537051025429) (lf 33537051025429)) (node (lf 105565935583390) (lf 16107044954) (lf 105565935583390) (lf 105565935583390)) (node (lf 7449927719) (lf 1130494776001740822) (lf 7449927719) (lf 7449927719)) (node (lf 3375461) (lf 8191291198819703324692) (lf 3375461) (lf 3375461))) (node (node (lf 99517413499043) (lf 9150620980841263448104) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436383241) (lf 9150548936441364922432) (lf 5436383241) (lf 5436383241)) (node (lf 1657386792661942320) (lf 1103490771497566246) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 1035922479140667403) (lf 8191264189316566958122) (lf 1035922479140667403) (lf 1035922479140667403)))))) (node (node (node (node (node (lf 90117) (lf 12080021515) (lf 7674737351848366751806) (lf 90117)) (node (lf 810742502202319010) (lf 6862999537914772619308) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5973352457) (lf 1116998268757950528) (lf 5973352457) (lf 5973352457)) (node (lf 132507124990128) (lf 1103500667102363686) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1269899) (lf 112157300195339) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 1116987273641754668) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556881) (lf 1008923971389489238) (lf 123709085556881) (lf 123709085556881)) (node (lf 210014640652382) (lf 1130525565817438282) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14161240211) (lf 98966515908636) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 8486511179185817124916) (lf 12550824083) (lf 12550824083)) (node (lf 16711885013) (lf 1103475376321282056) (lf 16711885013) (lf 16711885013)) (node (lf 3440941) (lf 8781587002582412951560) (lf 3440941) (lf 3440941))) (node (node (lf 10478020865789331144716) (lf 1035913683316555804) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1581121) (lf 131956428636256) (lf 1581121) (lf 1581121)) (node (lf 135805726941383) (lf 1130511268676403222) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539301) (lf 7305793441184017317910) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597575) (lf 13691347020) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 11543461932) (lf 26940786663461) (lf 26940786663461)) (node (lf 13624688778) (lf 9150539935839179931724) (lf 13624688778) (lf 13624688778)) (node (lf 2007267) (lf 1130534359763107882) (lf 2007267) (lf 2007267))) (node (node (lf 6346382602072256233604) (lf 9328951386) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 136351522422836) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 7114358874) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 5682272789415183171592) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626117) (lf 10469802012) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120606761) (lf 12482986042) (lf 8120606761) (lf 8120606761)) (node (lf 14832738461) (lf 1103503963624030216) (lf 14832738461) (lf 14832738461)) (node (lf 3309881) (lf 936825693675978764) (lf 3309881) (lf 3309881))) (node (node (lf 2080595991) (lf 102265856147496) (lf 2080595991) (lf 2080595991)) (node (lf 5570650179) (lf 8265006138411358617658) (lf 5570650179) (lf 5570650179)) (node (lf 991335) (lf 1130512368456482842) (lf 991335) (lf 991335)) (node (lf 3219847) (lf 7453232287984164061210) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 16644104312) (lf 2483200005) (lf 2483200005)) (node (lf 401449) (lf 8265006130714777223212) (lf 401449) (lf 401449)) (node (lf 130305886871693) (lf 9150621000632472748108) (lf 130305886871693) (lf 130305886871693)) (node (lf 958565) (lf 1130511271360757822) (lf 958565) (lf 958565))) (node (node (lf 1302663) (lf 126450683117579) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 8486367063997741006900) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 126450951569508) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 6125057697579801018376) (lf 3162391) (lf 3162391))) (node (node (lf 14563844233) (lf 8265006121918684200988) (lf 14563844233) (lf 14563844233)) (node (lf 11584825526706189451290) (lf 116561923440716) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332690018385) (lf 1103490769752735756) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375437) (lf 7453340366678639755276) (lf 3375437) (lf 3375437))) (node (node (lf 87046201075363972919820304) (lf 9150422822457658785832) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 1035930175722438714) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098538) (lf 138001997414432) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 102263909990407) (lf 936856480001851424) (lf 102263909990407) (lf 102263909990407)))) (node (node (node (lf 1122439) (lf 963875879145439243) (lf 1122439) (lf 1122439)) (node (lf 32438747488291) (lf 963864884968865836) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449747535) (lf 9150593983432754987092) (lf 7449747535) (lf 7449747535)) (node (lf 136905708437720) (lf 1103503967650562116) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 11879456905) (lf 7895963154052764991516) (lf 11879456905) (lf 11879456905)) (node (lf 106114751733905) (lf 954862084163272756) (lf 106114751733905) (lf 106114751733905)) (node (lf 5973401685) (lf 138000521404464) (lf 5973401685) (lf 5973401685)) (node (lf 3178785) (lf 7674701293364533772296) (lf 3178785) (lf 3178785))) (node (node (lf 102814874558611) (lf 9150548916650155622428) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074925) (lf 14362034262) (lf 4094074925) (lf 4094074925)) (node (lf 1859683) (lf 1130500273425743892) (lf 1859683) (lf 1859683)) (node (lf 3440987) (lf 855765297221861396) (lf 3440987) (lf 3440987))) (node (node (lf 15235113123) (lf 8265105207707556298792) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575395639430) (lf 954868680159297600) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927727) (lf 1103496268921569316) (lf 7449927727) (lf 7449927727)) (node (lf 11543863340) (lf 7231979452087373643814) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 286731) (lf 963869282075574283) (lf 7969885260326791331908) (lf 286731)) (node (lf 810742502202318980) (lf 810742496966901804) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 50033081294923) (lf 9150593972437638709312) (lf 50033081294923) (lf 50033081294923)) (node (lf 974965) (lf 1130534359494672422) (lf 974965) (lf 974965))) (node (node (lf 24740152582149) (lf 116554273030155) (lf 24740152582149) (lf 24740152582149)) (node (lf 11068316686594672508940) (lf 9150666019036560490540) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 123159329734800) (lf 117654858530902) (lf 123159329734800) (lf 123159329734800)) (node (lf 3187075) (lf 1130534362313244752) (lf 3187075) (lf 3187075))) (node (node (lf 10182836931262867980292) (lf 810733700873879580) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094074917) (lf 1035926877187637300) (lf 4094074917) (lf 4094074917)) (node (lf 52232909840411) (lf 1103486371437723656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 7674521151578461880332) (lf 3178801) (lf 3178801))) (node (node (lf 121506572230797) (lf 9150666010240467468316) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592289) (lf 16107044964) (lf 4362592289) (lf 4362592289)) (node (lf 1108016365720846502) (lf 1130517865746268182) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 8781541974282720559126) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335443) (lf 737291) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 131952938975276) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 9150548943038434689100) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 1130511270421233712) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980775231620) (lf 7114276871) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 7896044232040197341236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623764) (lf 1080990361923141722) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293449) (lf 693629111553441800) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 136349911810076) (lf 1237015) (lf 1237015)) (node (lf 1405189058732654632) (lf 12483117114) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 6510338139) (lf 1130484879725854732) (lf 6510338139) (lf 6510338139)) (node (lf 3522875) (lf 7305658327697637818380) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 117659019165736) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 918836584605384762) (lf 14161584323) (lf 14161584323)) (node (lf 7584129065) (lf 999883787524096026) (lf 7584129065) (lf 7584129065)) (node (lf 3441021) (lf 8191120065332397817882) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074084997) (lf 918836583665713159) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 8855301941074556616748) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510062301325) (lf 8265105231896812109908) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007253) (lf 1130517868430622782) (lf 2007253) (lf 2007253))) (node (node (lf 2214731789) (lf 136348770959460) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446957) (lf 7822338320538517733428) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748167) (lf 136347495776356) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293463) (lf 7305658325498614562824) (lf 3293463) (lf 3293463))) (node (node (lf 14496743560) (lf 9150449837458353291292) (lf 14496743560) (lf 14496743560)) (node (lf 102816351084699) (lf 13691027532) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457315920) (lf 1130517865075179532) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178833) (lf 7674728317161321299980) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 864783494545932328) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 8855446063959214129210) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175177901) (lf 138003205521440) (lf 16175177901) (lf 16175177901)) (node (lf 10470121500) (lf 999913472794427424) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1122313) (lf 1035933474257109003) (lf 1122313) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 94564711612460) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 1117009263874310228) (lf 6375989319) (lf 6375989319)) (node (lf 2056379) (lf 1130514570432561222) (lf 2056379) (lf 2056379))) (node (node (lf 1543675923) (lf 9150341751067296202780) (lf 1543675923) (lf 1543675923)) (node (lf 864788446778294416) (lf 8265105214304626065460) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8120901719) (lf 1103458883646619656) (lf 8120901719) (lf 8120901719)) (node (lf 3178789) (lf 7674728314962298044424) (lf 3178789) (lf 3178789))) (node (node (lf 837755303000948874) (lf 85769021243420) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 35738356244527) (lf 14362165334) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 1130514567077117972) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 999880487445200916) (lf 3277151) (lf 3277151))) (node (node (lf 55528357437477) (lf 1116985074618417192) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294601) (lf 954868681233039424) (lf 4765294601) (lf 4765294601)) (node (lf 16108085478) (lf 1130525563267301412) (lf 16108085478) (lf 16108085478)) (node (lf 918828887084204043) (lf 7231979454286396899370) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080962874132037643) (lf 8191291225207982391364) (lf 77978150488493595035746308)) (node (lf 10847144907794660253702) (lf 810742498040643628) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 58829979639883) (lf 1116998268758032448) (lf 58829979639883) (lf 58829979639883)) (node (lf 974931) (lf 1103489672254357546) (lf 974931) (lf 974931))) (node (node (lf 81000833945388945089052676) (lf 117653784674315) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 116560312827956) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 1080981565830152278) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 1130534363252768862) (lf 3252619) (lf 3252619))) (node (node (lf 99516339626131) (lf 810733701947621404) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025196665124454420) (lf 1035926877456089140) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1558297154224209946) (lf 1103490769484300296) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309873) (lf 7305604284502109274124) (lf 3309873) (lf 3309873))) (node (node (lf 120956816408716) (lf 9150359772062875484200) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953567408) (lf 136354877866086) (lf 12953567408) (lf 12953567408)) (node (lf 9076870067985174806694) (lf 137999044313114) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 855768595756744730) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1089541) (lf 1106020) (lf 1089541) (lf 1089541)) (node (lf 335911) (lf 7896044227642150830124) (lf 335911) (lf 335911)) (node (lf 1495239061920104460) (lf 112157300310092) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056403) (lf 1130514568956166192) (lf 2056403) (lf 2056403))) (node (node (lf 385035) (lf 131948912263179) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 8855274923874838855732) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 1117024657037197402) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260685) (lf 7305604282303086018568) (lf 3260685) (lf 3260685))) (node (node (lf 1252047976952643590) (lf 7896044218846057807900) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 33539064422427) (lf 117660629778496) (lf 33539064422427) (lf 33539064422427)) (node (lf 105784551419033653416149022) (lf 1103472078054785036) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3547567) (lf 7231889365801174908940) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 126455112319016) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 954865382295502906) (lf 15235342531) (lf 15235342531)) (node (lf 991345) (lf 137999849668640) (lf 991345) (lf 991345)) (node (lf 3359103) (lf 7674728324857902694426) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221601413) (lf 102263641817146) (lf 13221601413) (lf 13221601413)) (node (lf 792726454291169416) (lf 918828889097732140) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8117504253868195217548) (lf 116554944168020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974951) (lf 1130534361105285182) (lf 974951) (lf 974951))) (node (node (lf 3288473609) (lf 131948912394251) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491191824) (lf 8486421107193269551156) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311441649815) (lf 1117024657037197418) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277083) (lf 8781397851398063046664) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 8265096193911231774748) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126002723126591642) (lf 117661971955796) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401054597152) (lf 1130534357749841932) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473749) (lf 7674755338759085572108) (lf 3473749) (lf 3473749))) (node (node (lf 11208532131) (lf 8265060171711282511912) (lf 11208532131) (lf 11208532131)) (node (lf 116561924366468) (lf 1080966172667363386) (lf 116561924366468) (lf 116561924366468)) (node (lf 62129856929895) (lf 1130496975964553252) (lf 62129856929895) (lf 62129856929895)) (node (lf 1116978478823964700) (lf 8191120070829955956772) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 11342585993) (lf 1116998268757737479) (lf 11342585993) (lf 11342585993)) (node (lf 102266125508746) (lf 1116987273641672748) (lf 102266125508746) (lf 102266125508746)) (node (lf 6510223439) (lf 1117009263874359380) (lf 6510223439) (lf 6510223439)) (node (lf 2007277) (lf 1130522267014070342) (lf 2007277) (lf 2007277))) (node (node (lf 5570256915) (lf 7822194192156302082076) (lf 5570256915) (lf 5570256915)) (node (lf 1466419) (lf 9150548929844295155764) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 1103464381204840456) (lf 8120967257) (lf 8120967257)) (node (lf 3227943) (lf 7453376393276635529224) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236557) (lf 8486511165991677591580) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341807) (lf 819290) (lf 4228341807) (lf 4228341807)) (node (lf 13134604253569890156580) (lf 1130488178931875862) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440993) (lf 8191210134026410508308) (lf 3440993) (lf 3440993))) (node (node (lf 88253503491431971867082756) (lf 1080956277062664232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973270537) (lf 963875880085143616) (lf 5973270537) (lf 5973270537)) (node (lf 7584210993) (lf 1130507971215212582) (lf 7584210993) (lf 7584210993)) (node (lf 94567328858156) (lf 7453367404769078444074) (lf 94567328858156) (lf 94567328858156))))) (node (node (node (node (lf 1597573) (lf 12482723851) (lf 8191291226307494019142) (lf 1597573)) (node (lf 1035920284480454790) (lf 105564659515436) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99740291233317385855918090) (lf 1116998268758081600) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 1130514568553513002) (lf 679987) (lf 679987))) (node (node (lf 112711552868493) (lf 123151745499147) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 12080414772) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916739) (lf 123152416637018) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 7231754255613330292744) (lf 3318163) (lf 3318163))) (node (node (lf 14295474325) (lf 105563585773596) (lf 14295474325) (lf 14295474325)) (node (lf 1098977826827436180) (lf 1116991671688314932) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305037) (lf 1103496267042521096) (lf 15101305037) (lf 15101305037)) (node (lf 3522869) (lf 855760899175350284) (lf 3522869) (lf 3522869))) (node (node (lf 2214846491) (lf 7527082322370501181480) (lf 2214846491) (lf 2214846491)) (node (lf 1581232) (lf 7527136375461634375738) (lf 1581232) (lf 1581232)) (node (lf 6913040425) (lf 1103478676064174106) (lf 6913040425) (lf 6913040425)) (node (lf 3424627) (lf 999883785980084250) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630585349) (lf 15436177510) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 9150422824656682041388) (lf 2751766537) (lf 2751766537)) (node (lf 121510062301387) (lf 1035940071327170636) (lf 121510062301387) (lf 121510062301387)) (node (lf 1728691) (lf 1103503966308384816) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 1035951066443415563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 7896071253637961613364) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 1117015860944076896) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260687) (lf 891787497707929608) (lf 3260687) (lf 3260687))) (node (node (lf 963857191810515078) (lf 8855274910680699322396) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 32439015923739) (lf 126456722931776) (lf 32439015923739) (lf 32439015923739)) (node (lf 15034212510) (lf 1130500272888872972) (lf 15034212510) (lf 15034212510)) (node (lf 3293511) (lf 8191120057635816423436) (lf 3293511) (lf 3293511))) (node (node (lf 999903581552459926) (lf 7822257249148155150376) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 8265105217603160948794) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 134702925594656) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473791) (lf 972874282441244704) (lf 3473791) (lf 3473791)))) (node (node (node (lf 73735) (lf 102261292744715) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 954857686116761644) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898083468) (lf 1117009263874228308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712130775) (lf 1103496271069052996) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436219409) (lf 92369446043676) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833321) (lf 954862083089530932) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076770979996205891734) (lf 137999045009434) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3440925) (lf 7674611221371986198536) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 9150539909450900865052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124061) (lf 126458065109076) (lf 4094124061) (lf 4094124061)) (node (lf 123709958095064) (lf 137998641659924) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424599) (lf 7010456383720266088468) (lf 3424599) (lf 3424599))) (node (node (lf 11476983971) (lf 954855486690852904) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 918839883811356736) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449960551) (lf 1130511269615927332) (lf 7449960551) (lf 7449960551)) (node (lf 92365687947275) (lf 7305793448880598712356) (lf 92365687947275) (lf 92365687947275)))) (node (node (node (lf 221195) (lf 1008918473160097803) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 9150593961442522431532) (lf 26941055131685) (lf 26941055131685)) (node (lf 7584096337) (lf 117654858448982) (lf 7584096337) (lf 7584096337)) (node (lf 7986864223) (lf 1130534361642156102) (lf 7986864223) (lf 7986864223))) (node (node (lf 14161191059) (lf 774704904525938716) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 98963160776756) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930391) (lf 137997836353544) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244331) (lf 8781541966586139164680) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 1035913683048103964) (lf 18143888187405) (lf 18143888187405)) (node (lf 12886466746) (lf 16643981402) (lf 12886466746) (lf 12886466746)) (node (lf 6912794663) (lf 1130496975025029142) (lf 6912794663) (lf 6912794663)) (node (lf 3391845) (lf 8781587009179482718228) (lf 3391845) (lf 3391845))) (node (node (lf 99517413531813) (lf 1080956277062713384) (lf 99517413531813) (lf 99517413531813)) (node (lf 729157) (lf 1008911876090445888) (lf 729157) (lf 729157)) (node (lf 132507192107185) (lf 1130512369261789222) (lf 132507192107185) (lf 132507192107185)) (node (lf 94565113888779) (lf 7969849220534656024624) (lf 94565113888779) (lf 94565113888779)))))) (node (node (node (node (node (lf 155653) (lf 12080734260) (lf 7969885257028256448574) (lf 155653)) (node (lf 774711505958748292) (lf 7527082324569524437036) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 663561) (lf 1008911876358930496) (lf 663561) (lf 663561)) (node (lf 1085498367919390896) (lf 1130522264866586662) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1400971) (lf 1080976068271767563) (lf 1400971) (lf 1400971)) (node (lf 33538124849165) (lf 8855473077860397006892) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178579089) (lf 8855446079352376918102) (lf 132505178579089) (lf 132505178579089)) (node (lf 210014640652350) (lf 1130534361910591562) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1220629) (lf 6862999529118679597084) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1008905279691817012) (lf 1482805) (lf 1482805)) (node (lf 16711950553) (lf 1130496974085505032) (lf 16711950553) (lf 16711950553)) (node (lf 3457325) (lf 7010429357724455305228) (lf 3457325) (lf 3457325))) (node (node (lf 10478020867438799912972) (lf 8855473069064303984668) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362592317) (lf 136354475212896) (lf 4362592317) (lf 4362592317)) (node (lf 131407143297191) (lf 1103490770423824406) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359083) (lf 7674728322658879438870) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204363) (lf 14228217940) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 123156845821996) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 963882476483821644) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 1103486374122078256) (lf 2007251) (lf 2007251))) (node (node (lf 7526974222789667537028) (lf 126452897726554) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 7084387492795500675124) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 131948912345178) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211529) (lf 675614713043927048) (lf 3211529) (lf 3211529))) (node (node (lf 117110136348821) (lf 126454307012636) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705065) (lf 123157785346106) (lf 8120705065) (lf 8120705065)) (node (lf 1008927826794610844) (lf 1130525561388253192) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3359035) (lf 999876089398689804) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 105564391079976) (lf 4228112411) (lf 4228112411)) (node (lf 6644392003) (lf 864793390150582330) (lf 6644392003) (lf 6644392003)) (node (lf 843817) (lf 1130514567479771162) (lf 843817) (lf 843817)) (node (lf 3375485) (lf 7010528444612839030810) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630814725) (lf 16643981323) (lf 4630814725) (lf 4630814725)) (node (lf 3288670217) (lf 864785693166534700) (lf 3288670217) (lf 3288670217)) (node (lf 121510062301381) (lf 1117004865827848268) (lf 121510062301381) (lf 121510062301381)) (node (lf 958549) (lf 1130512370872401982) (lf 958549) (lf 958549))) (node (node (lf 86871083401350) (lf 7114358795) (lf 86871083401350) (lf 86871083401350)) (node (lf 35737416622121) (lf 864790091615698996) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 1080990361923141732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 7231862342004387381256) (lf 3211543) (lf 3211543))) (node (node (lf 10067542152) (lf 864776897073512476) (lf 10067542152) (lf 10067542152)) (node (lf 105015911276715) (lf 117661435084876) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018337) (lf 1130512367516958732) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440973) (lf 8191210129628363997196) (lf 3440973) (lf 3440973))) (node (node (lf 10625756967207516225552) (lf 7822284270745919422504) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747289283) (lf 102261695660090) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545428901930) (lf 138002265882656) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 126452897726475) (lf 972885277557686304) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1237127) (lf 105559156588555) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 963864885371519020) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 1035944469373681748) (lf 5302214727) (lf 5302214727)) (node (lf 16712122612) (lf 1130525565414785092) (lf 16712122612) (lf 16712122612))) (node (node (lf 14026940553) (lf 756690505345335324) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607913) (lf 8855392017465150701620) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526426882133) (lf 138001460928574) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211553) (lf 7969849198544423469064) (lf 3211553) (lf 3211553))) (node (node (lf 6862900449933387776138) (lf 1008892084881145884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094074909) (lf 123159664394326) (lf 4094074909) (lf 4094074909)) (node (lf 6913040483) (lf 1130507970007253012) (lf 6913040483) (lf 6913040483)) (node (lf 3473755) (lf 882786895388737556) (lf 3473755) (lf 3473755))) (node (node (lf 1351717) (lf 9150548923247225389096) (lf 1351717) (lf 1351717)) (node (lf 5436399685) (lf 8265096213702441074752) (lf 5436399685) (lf 5436399685)) (node (lf 16108085478) (lf 1130517866685792292) (lf 16108085478) (lf 16108085478)) (node (lf 837764097751072812) (lf 7453340380972290916390) (lf 837764097751072812) (lf 837764097751072812))))) (node (node (node (node (lf 286739) (lf 98962757812235) (lf 8191246189211708604484) (lf 286739)) (node (lf 10846892702916925472774) (lf 8264952087519248678956) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 58829174317131) (lf 1035933474257403968) (lf 58829174317131) (lf 58829174317131)) (node (lf 958563) (lf 1130500274902138922) (lf 958563) (lf 958563))) (node (node (lf 24740957921293) (lf 1035944469373550603) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068316684945203691532) (lf 102266661453876) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 131955422757008) (lf 1080981565830103126) (lf 131955422757008) (lf 131955422757008)) (node (lf 3195139) (lf 1103503968992739416) (lf 3195139) (lf 3195139))) (node (node (lf 10537312403) (lf 8264952078723155656732) (lf 10537312403) (lf 10537312403)) (node (lf 4094074901) (lf 98963160858676) (lf 4094074901) (lf 4094074901)) (node (lf 50033349713947) (lf 1130507969201946632) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211569) (lf 693631310576697356) (lf 3211569) (lf 3211569))) (node (node (lf 121506572181645) (lf 6641602578033813061672) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356162593) (lf 16643981412) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071983720075411622) (lf 1103500666028621846) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506539) (lf 8191291199919214952470) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597587) (lf 1138778) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 136350985551916) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 1008918473160212556) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 1103490772168654896) (lf 2023635) (lf 2023635))) (node (node (lf 139275) (lf 9060565082) (lf 139275) (lf 139275)) (node (lf 1062946280693858444) (lf 837768492777685044) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308434414017740820) (lf 1117019159478976602) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178765) (lf 6125012661583527231496) (lf 3178765) (lf 3178765))) (node (node (lf 1252017190627065862) (lf 7084387479601361141788) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (node (lf 6510338135) (lf 1130485979237498892) (lf 6510338135) (lf 6510338135)) (node (lf 3244351) (lf 7453232280287582666764) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 11275026472) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 8486421110491804434490) (lf 15235326147) (lf 15235326147)) (node (lf 991333) (lf 1130525562596212762) (lf 991333) (lf 991333)) (node (lf 3473789) (lf 8781415875692177211418) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221568645) (lf 954865381221548043) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824393) (lf 9150449846254446313516) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323533) (lf 963886875604074580) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007221) (lf 1130522266477199422) (lf 2007221) (lf 2007221))) (node (node (lf 3288473613) (lf 126450951569419) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446953) (lf 918833286070501428) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610110881991) (lf 1117024657037197412) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162395) (lf 7453232278088559411208) (lf 3162395) (lf 3162395))) (node (node (lf 14496727176) (lf 918820093004709916) (lf 14496727176) (lf 14496727176)) (node (lf 1126004372998078634) (lf 126457528238156) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401457315872) (lf 1103500665357533196) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375445) (lf 8781532961585907662860) (lf 3375445) (lf 3375445))) (node (node (lf 2886000675) (lf 9150449844055423057960) (lf 2886000675) (lf 2886000675)) (node (lf 112163408068740) (lf 1116994970223149114) (lf 112163408068740) (lf 112163408068740)) (node (lf 15906480301) (lf 138003608223776) (lf 15906480301) (lf 15906480301)) (node (lf 963856087935844363) (lf 1071978764487606304) (lf 963856087935844363) (lf 963856087935844363)))) (node (node (node (lf 2751537157) (lf 105560230330375) (lf 2751537157) (lf 2751537157)) (node (lf 90068884532267569981440010) (lf 1035922479141044268) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 1035944469642133588) (lf 7449731143) (lf 7449731143)) (node (lf 25502318652) (lf 1103496271203270726) (lf 25502318652) (lf 25502318652))) (node (node (lf 1812111379) (lf 6641602571436743295004) (lf 1812111379) (lf 1812111379)) (node (lf 1080961228892078224) (lf 963869283015376948) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6510288981) (lf 1130480481410842632) (lf 6510288981) (lf 6510288981)) (node (lf 3195173) (lf 7969876220142187741192) (lf 3195173) (lf 3195173))) (node (node (lf 837756402512576650) (lf 1080949679992815644) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356244511) (lf 131955757547606) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007331) (lf 1130517865612050452) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 8191093040436098662420) (lf 3318163) (lf 3318163))) (node (node (lf 55528894308389) (lf 1008898682219397160) (lf 55528894308389) (lf 55528894308389)) (node (lf 663623) (lf 9150539929242110165056) (lf 663623) (lf 663623)) (node (lf 1958118) (lf 1130534359360454692) (lf 1958118) (lf 1958118)) (node (lf 954857684640038923) (lf 7674701312056231444522) (lf 954857684640038923) (lf 954857684640038923))))) (node (node (node (node (lf 1138821) (lf 1116991671687872523) (lf 8191327254005001420868) (lf 1138821)) (node (lf 10847144907794593103878) (lf 8855247897879028072492) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979607107) (lf 1035933474525855808) (lf 58829979607107) (lf 58829979607107)) (node (lf 974899) (lf 1130511270018580522) (lf 974899) (lf 974899))) (node (node (lf 81000834017446539126980612) (lf 1008923970718318603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 117659824472116) (lf 130304007577771) (lf 130304007577771)) (node (lf 6107603027) (lf 1117010363385987158) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 5534653800828964536328) (lf 3260675) (lf 3260675))) (node (node (lf 117110136283283) (lf 8855247889082935050268) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 8855473082258443518004) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558295504352788506) (lf 1130512367248523272) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424565) (lf 7453178237092054122508) (lf 3424565) (lf 3424565))) (node (node (lf 990878240020267148) (lf 98967321215016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953567408) (lf 16107044970) (lf 12953567408) (lf 12953567408)) (node (lf 7584145509) (lf 1130493676758532122) (lf 7584145509) (lf 7584145509)) (node (lf 3457393) (lf 909811792090497050) (lf 3457393) (lf 3457393)))) (node (node (node (lf 872488965) (lf 819211) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 837764094731173932) (lf 2751782921) (lf 2751782921)) (node (lf 1495237412451287052) (lf 1080976068271882316) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056371) (lf 1130517867491098672) (lf 2056371) (lf 2056371))) (node (node (lf 647179) (lf 136348502523994) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 9150422829054728552500) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 1035951066443448416) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162383) (lf 7674539163777948139528) (lf 3162383) (lf 3162383))) (node (node (lf 1252047977422446598) (lf 837755298638151708) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 34638576115755) (lf 12885639232) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025162911) (lf 1130493675819008012) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211591) (lf 7305676342096147333132) (lf 3211591) (lf 3211591))) (node (node (lf 12819095703) (lf 11275157544) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 8855392020763685584954) (lf 14161633475) (lf 14161633475)) (node (lf 8121098281) (lf 138000118136864) (lf 8121098281) (lf 8121098281)) (node (lf 3383707) (lf 909818389160312864) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 102263910252602) (lf 11074183301) (lf 11074183301)) (node (lf 92919873962120) (lf 9150503889449974857772) (lf 92919873962120) (lf 92919873962120)) (node (lf 8707800064226900869260) (lf 1035944469373599828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974935) (lf 1103490773510832196) (lf 974935) (lf 974935))) (node (node (lf 5435957257) (lf 136348502524010) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645491159056) (lf 918833287144243252) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122609976533143) (lf 137997837049864) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293467) (lf 7231889363602151653384) (lf 3293467) (lf 3293467))) (node (node (lf 50031738740763) (lf 954848889621086236) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575931) (lf 14227816532) (lf 4362575931) (lf 4362575931)) (node (lf 123710025179345) (lf 1130485979774369812) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490133) (lf 8191264172823892541452) (lf 3490133) (lf 3490133))) (node (node (lf 11476967587) (lf 918826689671823400) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 9150666026733141884986) (lf 1630279) (lf 1630279)) (node (lf 7584211051) (lf 1130500274499485732) (lf 7584211051) (lf 7584211051)) (node (lf 774711497837576203) (lf 7453277329477995986980) (lf 774711497837576203) (lf 774711497837576203)))) (node (node (node (lf 756683911430455428) (lf 963882476215304203) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 837764100167843978) (lf 1008900881242652716) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6510223437) (lf 9150666041026793046100) (lf 6510223437) (lf 6510223437)) (node (lf 2007261) (lf 1103503967784779846) (lf 2007261) (lf 2007261))) (node (node (lf 10134659219) (lf 7895981168451274506268) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 1008905279020679220) (lf 3959857203) (lf 3959857203)) (node (lf 123709622509781) (lf 1130485978969063432) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260711) (lf 7674737322161552801800) (lf 3260711) (lf 3260711))) (node (node (lf 33537319477275) (lf 1008892085552283676) (lf 33537319477275) (lf 33537319477275)) (node (lf 11732417495893935505438) (lf 15435874394) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1892455) (lf 137998775877654) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 7305793440084505690132) (lf 3490145) (lf 3490145))) (node (node (lf 95119098552483) (lf 1116985074618499112) (lf 95119098552483) (lf 95119098552483)) (node (lf 581641) (lf 963875880487796800) (lf 581641) (lf 581641)) (node (lf 62129856716849) (lf 1103489671985922086) (lf 62129856716849) (lf 62129856716849)) (node (lf 1008900880973791243) (lf 8781541985277836836906) (lf 1008900880973791243) (lf 1008900880973791243))))) (node (node (node (node (lf 1138823) (lf 12483387450) (lf 8781587036667273412678) (lf 1138823)) (node (lf 126455112851590) (lf 112161729380396) (lf 126455112851590) (lf 126455112851590)) (node (lf 99740291233317385788735498) (lf 9150666030031676768320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13651122103079349665842) (lf 1130517867088445482) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 95118293049477) (lf 123154631229530) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 126455917625396) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1080987063388209242) (lf 14295916691) (lf 14295916691)) (node (lf 3416479) (lf 7453115184498247565320) (lf 3416479) (lf 3416479))) (node (node (lf 12147925125) (lf 112160655638556) (lf 12147925125) (lf 12147925125)) (node (lf 134152566636692) (lf 9150666023434607001652) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101304989) (lf 1130517864806744072) (lf 15101304989) (lf 15101304989)) (node (lf 3178809) (lf 882782497342226444) (lf 3178809) (lf 3178809))) (node (node (lf 2214846487) (lf 810740297943646248) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 7822284280641524072506) (lf 1597507) (lf 1597507)) (node (lf 8121098343) (lf 1130500273828397082) (lf 8121098343) (lf 8121098343)) (node (lf 3252619) (lf 7453223280784909303834) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 1106026) (lf 1409392645) (lf 1409392645)) (node (lf 335909) (lf 7527136367765052981292) (lf 335909) (lf 335909)) (node (lf 114912724082829) (lf 1080976068271964236) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224480056518695862450) (lf 1130525564072607792) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187979) (lf 123152416636939) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 864790090541957172) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 1080987063388291168) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 909801896485847048) (lf 3293455) (lf 3293455))) (node (node (lf 10134659209) (lf 9150422815860589019164) (lf 10134659209) (lf 10134659209)) (node (lf 11584834534455804051498) (lf 12885770304) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123160269340830) (lf 1130507969470382092) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162443) (lf 8781415867995595816972) (lf 3162443) (lf 3162443))) (node (node (lf 53330676293661) (lf 7896044225443127574568) (lf 53330676293661) (lf 53330676293661)) (node (lf 5704884293) (lf 963872581550260282) (lf 5704884293) (lf 5704884293)) (node (lf 61030076604459) (lf 138001460477984) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506559) (lf 882809985133166624) (lf 3506559) (lf 3506559)))) (node (node (node (lf 188423) (lf 102261695397895) (lf 188423) (lf 188423)) (node (lf 32438747504683) (lf 9150539918246993887276) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 1008922871475208276) (lf 5436465227) (lf 5436465227)) (node (lf 16577781975) (lf 1130517868833275972) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 7084306414808068325404) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 8265096207105371308084) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798001593970114710) (lf 16845283360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3473693) (lf 7453277314084833198088) (lf 3473693) (lf 3473693))) (node (node (lf 85232590957989897477251082) (lf 963856088204754972) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362575925) (lf 14227947604) (lf 4362575925) (lf 4362575925)) (node (lf 123709958095056) (lf 1130494775867523092) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490135) (lf 7969687075554907602964) (lf 3490135) (lf 3490135))) (node (node (lf 12013854883) (lf 8486457129393218813992) (lf 12013854883) (lf 12013854883)) (node (lf 117661100425350) (lf 918839884214009920) (lf 117661100425350) (lf 117661100425350)) (node (lf 61030076833871) (lf 1103490771363348516) (lf 61030076833871) (lf 61030076833871)) (node (lf 92368305684520) (lf 7674728330355460833316) (lf 92368305684520) (lf 92368305684520)))) (node (node (node (lf 352267) (lf 1008918476045942860) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 1035922479141126188) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223377) (lf 1080981565830021206) (lf 6510223377) (lf 6510223377)) (node (lf 7986864191) (lf 1130517869235929162) (lf 7986864191) (lf 7986864191))) (node (node (lf 10403111059) (lf 8486276978811053899804) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 1080962874132348980) (lf 12148170915) (lf 12148170915)) (node (lf 15101272279) (lf 1103472077786349576) (lf 15101272279) (lf 15101272279)) (node (lf 3260715) (lf 7674755336560062316552) (lf 3260715) (lf 3260715))) (node (node (lf 33537319477269) (lf 85769021325340) (lf 33537319477269) (lf 33537319477269)) (node (lf 105565935583390) (lf 15033204832) (lf 105565935583390) (lf 105565935583390)) (node (lf 56631493189671) (lf 1130500273559961622) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424613) (lf 8781650059574266019860) (lf 3424613) (lf 3424613))) (node (node (lf 95119098552453) (lf 1116985074618548264) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973254153) (lf 105559827890240) (lf 5973254153) (lf 5973254153)) (node (lf 132507191877809) (lf 1130514568285077542) (lf 132507191877809) (lf 132507191877809)) (node (lf 94567328989228) (lf 7305793463174249873470) (lf 94567328989228) (lf 94567328989228)))))) (node (node (node (node (node (lf 286725) (lf 918833285130780683) (lf 8191327250706466537534) (lf 286725)) (node (lf 810740302977712260) (lf 7822230229749414133804) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 729097) (lf 1008911876761583680) (lf 729097) (lf 729097)) (node (lf 132507124760752) (lf 1130525563401519142) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1663115) (lf 1117004867103031372) (lf 1663115) (lf 1663115)) (node (lf 90671650296583557193433100) (lf 1080958476085968940) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 132506252353681) (lf 9150593984532266614870) (lf 132506252353681) (lf 132506252353681)) (node (lf 210014640521278) (lf 1103500669920936016) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 46731190509573) (lf 7084360458003596869660) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094074931) (lf 8855446060660679245876) (lf 4094074931) (lf 4094074931)) (node (lf 1117015867454570708) (lf 1103478674856214536) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3506477) (lf 6272568601973985820684) (lf 3506477) (lf 3506477))) (node (node (lf 86322065875085) (lf 1080949679992946716) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356260897) (lf 15435874404) (lf 35738356260897) (lf 35738356260897)) (node (lf 135805189808295) (lf 1130512368188047382) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391851) (lf 8191237156723686408214) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335435) (lf 14362001419) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 11543543852) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 8486466156383682871372) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 1130507971886301232) (lf 2007219) (lf 2007219))) (node (node (lf 7527046280383705464964) (lf 126450683035659) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 7527109350565335220276) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 136347495727194) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 6272568599774962565128) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283269) (lf 10469851164) (lf 117110136283269) (lf 117110136283269)) (node (lf 171528109326376) (lf 12483067962) (lf 171528109326376) (lf 171528109326376)) (node (lf 1826911) (lf 1103512759717183496) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 7231862344203410636812) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 112161460944936) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 8855301948771138011194) (lf 13356277955) (lf 13356277955)) (node (lf 8121098341) (lf 1130517866014703642) (lf 8121098341) (lf 8121098341)) (node (lf 3391869) (lf 7453250302382673575962) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9463472261) (lf 16644137080) (lf 9463472261) (lf 9463472261)) (node (lf 335881) (lf 8486367059599694495788) (lf 335881) (lf 335881)) (node (lf 130306155323589) (lf 9150666036628746534988) (lf 130306155323589) (lf 130306155323589)) (node (lf 958517) (lf 909831586185822270) (lf 958517) (lf 958517))) (node (node (lf 1187857) (lf 131948912345099) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 8855301945472603127860) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 1117019159478976612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227927) (lf 7453223270889304653832) (lf 3227927) (lf 3227927))) (node (node (lf 118757323341960) (lf 864776897476165660) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015911276699) (lf 13690945612) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332689952801) (lf 1130514566540247052) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457357) (lf 7305793435686459179020) (lf 3457357) (lf 3457357))) (node (node (lf 1335331) (lf 864783493472190504) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1080966172667232314) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630361895557480490) (lf 138002668584992) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 810733698323546123) (lf 999906875724562464) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1368199) (lf 1008911876090232843) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 9150548925446248644652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 116555346903124) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437720) (lf 1103512763743715396) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14027202705) (lf 8264898035527627112476) (lf 14027202705) (lf 14027202705)) (node (lf 132503030800529) (lf 9150539922645040398388) (lf 132503030800529) (lf 132503030800529)) (node (lf 6510288983) (lf 138003608412254) (lf 6510288983) (lf 6510288983)) (node (lf 3244321) (lf 7305793433487435923464) (lf 3244321) (lf 3244321))) (node (node (lf 711654513434574986) (lf 85768618590236) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4094009373) (lf 14362116182) (lf 4094009373) (lf 4094009373)) (node (lf 7181475939) (lf 1103489670777962516) (lf 7181475939) (lf 7181475939)) (node (lf 3490139) (lf 891794094777696276) (lf 3490139) (lf 3490139))) (node (node (lf 55528894275619) (lf 1008898681950912552) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973270597) (lf 954868680830386240) (lf 5973270597) (lf 5973270597)) (node (lf 16108085478) (lf 1103500666968145956) (lf 16108085478) (lf 16108085478)) (node (lf 837764098019508268) (lf 8191246172719034187814) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 548883) (lf 1035926877187244043) (lf 7674755369545411149892) (lf 548883)) (node (lf 88859811084653856798556166) (lf 810742497637990444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50032947060803) (lf 105560230625344) (lf 50032947060803) (lf 50032947060803)) (node (lf 958547) (lf 855777395541000234) (lf 958547) (lf 958547))) (node (node (lf 42334217805837) (lf 116555346771979) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068316686594672459788) (lf 105565196386356) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 131956429430928) (lf 1117010363385938006) (lf 131956429430928) (lf 131956429430928)) (node (lf 3219847) (lf 1130534362850115672) (lf 3219847) (lf 3219847))) (node (node (lf 12147925139) (lf 810733701544968220) (lf 12147925139) (lf 12147925139)) (node (lf 3557072917) (lf 1080962874132430900) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275530) (lf 1103489669972656136) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244337) (lf 6272586616372495335436) (lf 3244337) (lf 3244337))) (node (node (lf 86321998758028) (lf 7084324435803647606824) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362575905) (lf 15435907174) (lf 4362575905) (lf 4362575905)) (node (lf 1108012517094375590) (lf 1130525562327777302) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539307) (lf 8781587010278994346006) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597603) (lf 15033171979) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 7084387488397454164012) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104516) (lf 112156897656908) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023603) (lf 1130512369932877872) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 7114276875) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 8264979113515059462196) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486509076) (lf 131948912394330) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195149) (lf 6272586614173472079880) (lf 3195149) (lf 3195149))) (node (node (lf 10256777031044682629126) (lf 7527109337371195686940) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638710399019) (lf 112163071557696) (lf 34638710399019) (lf 34638710399019)) (node (lf 6376087639) (lf 1130488178260787212) (lf 6376087639) (lf 6376087639)) (node (lf 3277119) (lf 7674593209172499939340) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 123156577386536) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 918836585679126586) (lf 13624729795) (lf 13624729795)) (node (lf 8120999977) (lf 1130534358689366042) (lf 8120999977) (lf 8120999977)) (node (lf 3506557) (lf 8191210137324945391642) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10000375941) (lf 963872580610506763) (lf 10000375941) (lf 10000375941)) (node (lf 97318121808009) (lf 918828888695078956) (lf 97318121808009) (lf 97318121808009)) (node (lf 130305886822541) (lf 8855401042256591503444) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 999903578733396030) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 1080990361923141643) (lf 5435957261) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 8265060178308352278580) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110881943) (lf 1117019159479009382) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195163) (lf 7674593206973476683784) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 9150503880653881835548) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 13691076684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457250336) (lf 1103503963892465676) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391829) (lf 7453376395475658784780) (lf 3391829) (lf 3391829))) (node (node (lf 3422904355) (lf 7822338313941447966760) (lf 3422904355) (lf 3422904355)) (node (lf 116561454579844) (lf 1035930175990972474) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957301805228) (lf 138004682096672) (lf 131957301805228) (lf 131957301805228)) (node (lf 85767946993671) (lf 7453232293481722200100) (lf 85767946993671) (lf 85767946993671)))) (node (node (node (lf 9740061023700435124228) (lf 105560230330379) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102815948431523) (lf 94565114265644) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 8855473099850629562452) (lf 7449862223) (lf 7449862223)) (node (lf 2056429) (lf 1130517868967493702) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 6862963500321660567580) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564863632) (lf 963869283418030132) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526963769429) (lf 1103463281693196296) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 8191237149027105013768) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 1116978477548650524) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 136353804124246) (lf 4362592315) (lf 4362592315)) (node (lf 6778806341) (lf 1130525562193559572) (lf 6778806341) (lf 6778806341)) (node (lf 3375457) (lf 7453232284685629177876) (lf 3375457) (lf 3375457))) (node (node (lf 55528894341157) (lf 9150593959243499175976) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436399625) (lf 963875879414054976) (lf 5436399625) (lf 5436399625)) (node (lf 1974385) (lf 1130496976098770982) (lf 1974385) (lf 1974385)) (node (lf 94564040146951) (lf 7969849217236121141290) (lf 94564040146951) (lf 94564040146951))))) (node (node (node (node (lf 1204357) (lf 1116991672963498036) (lf 8781650085962545086532) (lf 1204357)) (node (lf 127004935774371) (lf 9150395803058917769260) (lf 127004935774371) (lf 127004935774371)) (node (lf 99739700883462732043010058) (lf 8855473088855513284672) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 1103490771766001706) (lf 811091) (lf 811091))) (node (node (lf 86321394720901) (lf 117654455762955) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 12080332852) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 9150666042126304673878) (lf 6107619411) (lf 6107619411)) (node (lf 3285391) (lf 5682227753418909384712) (lf 3285391) (lf 3285391))) (node (node (lf 10537312389) (lf 9150395794262824747036) (lf 10537312389) (lf 10537312389)) (node (lf 134152566751396) (lf 9150620987438333214772) (lf 134152566751396) (lf 134152566751396)) (node (lf 12765570287405265141786) (lf 1103492968507588616) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3473717) (lf 7674539165976971395084) (lf 3473717) (lf 3473717))) (node (node (lf 120956816359564) (lf 6862999535715749363752) (lf 120956816359564) (lf 120956816359564)) (node (lf 1581246) (lf 16643981418) (lf 1581246) (lf 1581246)) (node (lf 8121016421) (lf 1130494776270176282) (lf 8121016421) (lf 8121016421)) (node (lf 3482023) (lf 936833390257373210) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 1138788) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 8264979109117012951084) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495239061920055308) (lf 1117004865827717196) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1859795) (lf 1103500667773452336) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 136348770959450) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 7527136372163099492404) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 123152416669792) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211535) (lf 765686706262507528) (lf 3211535) (lf 3211535))) (node (node (lf 10256777031044682629126) (lf 8264979100320919928860) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576115739) (lf 123158187999296) (lf 34638576115739) (lf 34638576115739)) (node (lf 15034212566) (lf 1130494775330652172) (lf 15034212566) (lf 15034212566)) (node (lf 3227975) (lf 7453250294686092181516) (lf 3227975) (lf 3227975))) (node (node (lf 14966579351) (lf 131952670539816) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 9150539925943575281722) (lf 15235375299) (lf 15235375299)) (node (lf 925737) (lf 134701985955872) (lf 925737) (lf 925737)) (node (lf 3408255) (lf 855777391849848864) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221666949) (lf 1008908577555300359) (lf 13221666949) (lf 13221666949)) (node (lf 96768366002312) (lf 8265096202707324796972) (lf 96768366002312) (lf 96768366002312)) (node (lf 8707854109071898132620) (lf 116555346821204) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986798679) (lf 1130512371275055172) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288604689) (lf 136348770959466) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766697) (lf 8855355988668131672116) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002144061571270) (lf 137998105485324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3375389) (lf 7305676339897124077576) (lf 3375389) (lf 3375389))) (node (node (lf 50031738707987) (lf 954848890023739420) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094124085) (lf 123159530176596) (lf 4094124085) (lf 4094124085)) (node (lf 123709890961617) (lf 1130488178797658132) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359063) (lf 8781559983183671934988) (lf 3359063) (lf 3359063))) (node (node (lf 12013838499) (lf 9150503887250951602216) (lf 12013838499) (lf 12013838499)) (node (lf 6912925767) (lf 7896125303430559924288) (lf 6912925767) (lf 6912925767)) (node (lf 7584211047) (lf 1130507971080994852) (lf 7584211047) (lf 7584211047)) (node (lf 11274616843) (lf 7231979450987862016036) (lf 11274616843) (lf 11274616843)))) (node (node (node (lf 1138699) (lf 112156226453515) (lf 1138699) (lf 1138699)) (node (lf 102266058326154) (lf 8486511174787770613804) (lf 102266058326154) (lf 102266058326154)) (node (lf 7583965261) (lf 117654455795798) (lf 7583965261) (lf 7583965261)) (node (lf 1941725) (lf 1130525565549002822) (lf 1941725) (lf 1941725))) (node (node (lf 10403094675) (lf 774704903854850076) (lf 10403094675) (lf 10403094675)) (node (lf 3557187603) (lf 98962758123572) (lf 3557187603) (lf 3557187603)) (node (lf 136903762043093) (lf 1130488177992351752) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309863) (lf 7969885227341442498568) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 8855446047466539712540) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405471) (lf 868442) (lf 106115691405471) (lf 106115691405471)) (node (lf 7449927751) (lf 1130493676490096662) (lf 7449927751) (lf 7449927751)) (node (lf 3514795) (lf 8191237155624174780436) (lf 3514795) (lf 3514795))) (node (node (lf 99517145063587) (lf 8855473075661373751336) (lf 99517145063587) (lf 99517145063587)) (node (lf 663621) (lf 8855401031261475225664) (lf 663621) (lf 663621)) (node (lf 7583965233) (lf 1130511269750145062) (lf 7583965233) (lf 7583965233)) (node (lf 94564711235595) (lf 7674755355251759988778) (lf 94564711235595) (lf 94564711235595))))) (node (node (node (node (lf 1204359) (lf 12885426187) (lf 8781650087062056714310) (lf 1204359)) (node (lf 126455045701766) (lf 116559775957036) (lf 126455045701766) (lf 126455045701766)) (node (lf 112163810721930) (lf 954875277229064268) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023669) (lf 1130522265135022122) (lf 2023669) (lf 2023669))) (node (node (lf 112710479093893) (lf 6711623687) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 12080463924) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134467) (lf 1117015860944044122) (lf 14430134467) (lf 14430134467)) (node (lf 3482023) (lf 7674476113383164837896) (lf 3482023) (lf 3482023))) (node (node (lf 14295408773) (lf 116558702215196) (lf 14295408773) (lf 14295408773)) (node (lf 4362510377) (lf 105565599039546) (lf 4362510377) (lf 4362510377)) (node (lf 14832804045) (lf 1103500665089097736) (lf 14832804045) (lf 14832804045)) (node (lf 3227961) (lf 891789696731185164) (lf 3227961) (lf 3227961))) (node (node (lf 4228128799) (lf 8264952085320225423400) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 7896071256936496496698) (lf 5033730115) (lf 5033730115)) (node (lf 925799) (lf 1130507970409906202) (lf 925799) (lf 925799)) (node (lf 3449251) (lf 7231871359099246788634) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 1138794) (lf 2483134469) (lf 2483134469)) (node (lf 2751766537) (lf 7896071249239915102252) (lf 2751766537) (lf 2751766537)) (node (lf 112713566560397) (lf 1117004865827799116) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 1130534360165761072) (lf 2007157) (lf 2007157))) (node (node (lf 1302673) (lf 1080987063388209163) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 8265006135112823734324) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 1117015860944126048) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178773) (lf 936823494652723208) (lf 3178773) (lf 3178773))) (node (node (lf 14563860629) (lf 7822284264148849655836) (lf 14563860629) (lf 14563860629)) (node (lf 11584834534455804051482) (lf 131954281152576) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967029918) (lf 1103489670241091596) (lf 14967029918) (lf 14967029918)) (node (lf 3195211) (lf 7453277316283856453644) (lf 3195211) (lf 3195211))) (node (node (lf 10625612834976808796176) (lf 837761895707918376) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6778626117) (lf 8855401027962940342330) (lf 6778626117) (lf 6778626117)) (node (lf 58830516477995) (lf 134703328296992) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539327) (lf 972881979022753824) (lf 3539327) (lf 3539327)))) (node (node (node (lf 319495) (lf 102263910383674) (lf 319495) (lf 319495)) (node (lf 58827026571307) (lf 963864884297777196) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465223) (lf 1008922871877861460) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 1103500669115629636) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 7527028272577902870556) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607917) (lf 954862083760619572) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 137999716098084) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 7231979435594699227144) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897410068490) (lf 963856089278496796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575917) (lf 131955623329876) (lf 4362575917) (lf 4362575917)) (node (lf 123709958062288) (lf 1130496974890811412) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359067) (lf 738671705165398036) (lf 3359067) (lf 3359067))) (node (node (lf 15235080355) (lf 9150539916047970631720) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 9150503900445091135552) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449960527) (lf 1130512369127571492) (lf 7449960527) (lf 7449960527)) (node (lf 1080956278874701864) (lf 8191264186018032074788) (lf 1080956278874701864) (lf 1080956278874701864)))) (node (node (node (lf 614411) (lf 112156897542155) (lf 614411) (lf 614411)) (node (lf 33538124898341) (lf 94565114347564) (lf 33538124898341) (lf 33538124898341)) (node (lf 101553901350691461298487312) (lf 1117010363385856086) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986733119) (lf 1130522267282505802) (lf 7986733119) (lf 7986733119))) (node (node (lf 12013723795) (lf 774704904928591900) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 1116991671688183860) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 1130493675550572552) (lf 16711885015) (lf 16711885015)) (node (lf 3309867) (lf 7969930263337716285448) (lf 3309867) (lf 3309867))) (node (node (lf 10478020867438799962132) (lf 1080949679992897564) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12886466718) (lf 126458870415456) (lf 12886466718) (lf 12886466718)) (node (lf 61029808136231) (lf 1130507970141470742) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 7305658333195195957270) (lf 3457381) (lf 3457381))) (node (node (lf 99517145063557) (lf 9150666016837537234984) (lf 99517145063557) (lf 99517145063557)) (node (lf 565257) (lf 105560230543424) (lf 565257) (lf 565257)) (node (lf 132507057660081) (lf 1103496269055787046) (lf 132507057660081) (lf 132507057660081)) (node (lf 1080958476085461003) (lf 7674728344649111994430) (lf 1080958476085461003) (lf 1080958476085461003)))))))
set_option maxRecDepth 524288 in
private def p34965 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec03e8d98a25701741878327025a1c74894c7a10d85440602e9100a24f017401c80d121a301bc05d90d10d4544962628136a24702ec890c6b90d264476363812c9bb719ac05f90ba8da7376c67f83eb1bbd1a5e1cd837a8d1f19ac88e40018cde19ac34b800101021a3c10586d3054e44760ed82768da7082c033800101021a5c33586d306f60e0416b81b9036208647498daf005e108c742850b135901160e5807d089210f47348e85008a0e7c00946d38d1e082c0338ded00021b4c110823b220e34a2105c68f1bda382c112820b2239447e83682cea23b382c00080810da6447471f911f221e1a5c00082931c460adc03e805f03723a4c86480bb0d721a4c37990d8a23f1a5c000911d1c7e373c369866b01a234a4031804706f60b5c03a511d8d1e37b470581c90002020434b866f0cd60b0c1538277005643f46d7807b223a446c06b8dcea23b19ac000808104ee008436990c9018a06e4749511b8562017c874d0e901751a3e347819900021a5c14b8e2300fa0a7471f82af03723a4c86481b51b2201746e780d701761ae434986c7036236bc88cc0ef0259445e0d1812ca22b00dc03750dd849601d2362c7a10ddd1a3e0008697053a1a2e33590ba8003354c6e780cb00f200040dc81b503623a4c6c88daf02e603bc02e90dd025a1b0c362868b0d1e1b8c36781c10a56056a000c6971b9e354c13c866b06fa0e0c000816f02e644146d740018196437403c81bf0dc61b94345868f0d861abc0488001000a00f401a812d1ae234a409e8d90a22702143a050ff855a1d060ea82768da71a5c33580bf06fa0b741cd46cd8f461ada34bc69721ee388c03e8dcf21ba43bc05f80c1037206d40d88e931b2236bc86490cd01de1b3406580d101b2354c6948e8b008e029c212843d08923a14734850b073e056c20b86d30f221d02366c0ef00ba01f433590ff0176097412f8159178a1b34295868b0dc6070287fc0ef00ba43fa888c07d055e0e4406b910ca1d343a435e510fa18a0312886c1bf221702ec86886e2a21304f40c85107808e01d2882c66b2207020c0b450cda19a05cc0408d52a20303bc05d90ff8d6a1adc35c868b0d1e1a4c37186cf0d8e07040ad8529025d43f60d890b2a1f7083487cc6c921cf1e4437a47f3825a01bc3f7c6c30f421a8a34bd0e721de1fcc3f7820b21ee388c3198629017e06e40da81b11d2636446d780ef0d2e3a146218e7b09ba131452f50f78cd643d60428272a1e7036474550f1887a1082873d0e721df19ac1c050ed810e108a875c05d025943a6106869b0ded439e33886330c5202fc06081b9036a06c47498daf1b9e14bc295850b219a3a14621842109ba23d45308193087a1572872c7b70f0f1ea43c350e38dee438605d869b0d79435e33590d6a1bf19ac139420ba1ba373a101c2030032082a86ec1990cd6066c0ce8daf1b22436e04190d6a1b3073410650d781fa05b286ac2cf21a702ec38590d18f421ad2867c0db059e1c2c34586b50176117422f90c68d2f36bc6e790cd219201ec338866b0a1629bc51a826511ee056c0c981910d9e1b4c02780a70d1e1a5c21286b70e82105c05d839f01b239a42248e8aa19b05bc0b881731ae2354c865c04f014543262358467218f39ec6218e84a18b19ac0618380a18719ac860c0bf070142fe03390bd83a608623cac06321791a7e34f8794a17b19ac03a80bf01c642ee1cd837ca173013403a50b7809a413285ac0dd00e942ce33590b1810605b2857c6290c42199a27bc6310c52162a0efc64b09ee199a0eec1dd03be18f2856c503211542ae3258678a153194434350a78c921992350c6a1214b1e943365097a142152a3d3c65707ae131a2a7c66d0a9e425c3d350a38a9a42863b8869d8d3a1e9c336509fa1321532832d0650061427608c909a8a7b06e429e509b8c920bec18c50998e9e425e3d48770a12b046c0c850938c96126427c8521023612d2848c4710c01423e32582fb02420c6280ec5d707ae4072846c65b09fe422e32486668f371e6c30e50898db61d463cf87508ebf1d7c3da86d6a10f192432c86648e531d9c3bb8728a10b1d34841c7b50ebd420630e87630f3e1e6a83fc4c70e9a1d5e3da8756a0fb19ac1a78351060209c238ac79f0e2941ee17480c4a0f318c43119044a0ef191427184930951075e0eb81d506a541d61a99073810a07541385071875e107a621c087075e108a620c64d062d16762ce8c410b2a169c6214c41988e165c620459d987e30f42ce8c3aa0df41bc77f83ed1ded41be20083f11de941b637787a10e150d4e3358352a0d71e44364506985f60c5a833c66d0efa1e7c3d5506583ae076431e506380d20f7a830c06907b9417e32d8536a0bb146c22b447f88ba11fa82dc52b0a9d416628d845aa0af173433c46698c9219a282ac06301c6093c03a441f810e107a829c48f017e14ea828cd190a163492823c0870752411a827c069074e0f7a826c0632097039403a504980c60f7a823c439083d41162918678a0871044820c50f207f19b43af903d8f6a1e923bdc7a90ef540ee14490398cda1c143cb87aca06f18cc31285cd206b146c33c503388221452818c7b50f6540be24d849d006140b61aa833ca05714a424b850ea05340a419289af09d226aa814cb3309d22cda813cbf909ce302a812c2cb0511408e23b847b1871) (ReplayFast.packedGroup 6 0x70a8fdc7910d7536a68f691e7107b0da41cb47bf8bfa17a217cc66b16560be441e81330442188431a86290cd618cc3df8a9f062e0c648df90bd1b2e08c467b8381028604f40dc8da909b235cc6d684c116d51efe099835705ea0cfc39587330f7e0c8c5cb86210c52199c27f850516d61afc5c042f9a3f60be28fec5110f6e1d863d48760a3f704cc335838306f618843148325172e2ddc33384ff0a0a2dac29b852f1ca147de35e80baa3d7367c86b8d7e8ffb1d743bb87bc8e9f1ea43a746f189fa156a12ec35705ea0cfa099c9b5021719ac08591e302661ff412e90d723d6389c6bf805d1b7a06748fd81b31ca21bc470882770d1e00bc6f984230562392403f8467226d1bc606b807d055e47dc72985e90bda17bc2ba90d30de211ac6f985851c8947de23791f6a3f7435c8f58d7f1b7a067402e8e270ffa19c4335816d02d200ac00f802d01ee065c8f88e1123ea394c8fb846923f3108c72451f7855e01f489b51f58cde03142f491f381c218228f8c66b04ed47be13b8e10a3d747ac8f6c3830cd6479459551eb872a479e33591e6a3d319ac51c836f1491479e8f28ba484bb478c099839504b91ff6337808501020aa43fe425da3c636740998d9f0cd6097409991e51b3d04ce8f18133239e36728f1c10b23c547961b78b3ca3c7478c16d8a28a3c718a4310866519b72e245cb85a717291e962f4858a8217042c392c66b165509761c48ba4826719ac0d890ba821704cc8ed810b0e4a1ed43d2835904b91afe32a852d0d0d097666d866c82671afc6cf90d71afe017413c90df1c2209748f18df321b21bdc3b686cb16ee04cc859819903663944297813482671afc6cf90d71afe017413c90df1c2209748f18df321b21bdc3b686cb02161cac39987bf01d204b409981ab0caa1a1a8f1d1e31c4e0e5459e83911b79478e31086350492375c18b8a9f03de2e228f0ce4908d2394a86fc08321bd1b060d883808217042c35fc36906de0be61cb8b3c82170d6419f834105f20bd412e86c10216476c35f8cf68e4709ec6ca46bf9b2643bc0cc81b51ae6017409686c30d921e843c8871d0dea0c9c86c83911b2e09346ce410b84f2367c68687231a7a435c6bf8dbd033a453c6b2805d025a1b0c36487a10f221afc37a810b21b2010c6f9824b1bad1c8e140827d1bae093c71346c18e46367c6de80d10d81435e0d790d68d83477c02d827900de1a8c35287a10f461bbc36090d91be6042c69e828104fa375c1248e268217020c335914f1aca042c0b7816902d602fc00b80a2a29f020c335914ea3bf020c3358035006e34f46b2914f81ee061c0b5472380b601f433591db0e460df40cc81b5037235cc6d68d9301a204b436186c90f421e4435186bb017611ac2338461229e3692391c05b07060e6c6c980d1064e1c8c390876d0f221aac37a806f21b200e46cb82491b2947760448196a3b706c487751d98892029a350c6a10e49475e6cc85bd1b4947561158dfca0a3414467b51d38c1217a28e8c0ef2335473e1618696a39b18c431491cb8b1e17b28e4c2af056237ba8e3c66b06f547161fa8e18a33b11ac233919ca38708dc6e851c181ba25ea8dfc0f721f9432e05f80c1219534ae8df91c11a5605c469751c182f605cc6ab51bf9ab6364c0bb8d30a37b035c69851bb9b8a06746c451b9833236d40cd819d1b32435c6bd51a9825a03bc0758d568d9b02ec36686f8a31f46a48c78d38a36f11b4234846300c646446a380472169453e8a79190a36b386c6218e18a36710848c88425236300d404951af80be4364109857f1c3146b63ce86f2a357088c1168cfea3530a0c13e8dd2a34f1b9c8d2c79d0d4d468e68c8c431a29445602f822d22294556335807700f601f46cb8def036245528d0c5bd1bf9467e234846d233b37f46218dfaa3370174899c0bb226604da8c9c0e901de464a8ccc4bd098a14fc70351978baa0b528cac7b50e49464e87e8d96a323021c62184211a8a10f47374c1781ae034c67d4c15982a175c60b518f84f634d28c6cb950bae2e3a8c5cdfd0afe39aa8c4c7a30d5d434e86982d0a30f0fbc700503d8aee37ea3ccc0d71b65187630e866d207a1e628c2c7b30d0d460e3209181a1521ece336903d0f6545fe73791511d111eae3d5866ca2fb03848bdc05101451a4e34980baa2f344244bd46938d721a4c37982128de301f402f81cd22c209a437887a30df145de02f9160a2eb066c0b980bb012645ce35a87a10d5925ee04080470145244647e891103de25ea8b8c66b0baa2f3a884c671221145be3388047009206528b6c46908da39aa8b5c1b500ca03128b4c6b90175459e37b876d0e75459602f80611bf5458e0e38276a2c30734107515f81b236e28aed14d00be43c4719853f22a212f48adce2f0afe0e841ec50f1810243c2835d06b0de9456637a80ef20d5455e1d084c507b145568599153805609da8a8c4d50a7d453e01a806ea29b11a4236914b9c66310c71750d78106435a8a4c0c921a1451e6218e76a28b0174891514381d203bc87e8d98a283368c6218da4a27f01bc002812c85a70b4c05d513d809601d2386c7a30e191a5e3358696a27744cc05d51398f3a1b1a60bcc190bb6305a89bc0d70722435289ac3911b8544ce363879d0d7141ae835812ca263019c06242d38d7a0b4c34dc69b0e2544be2de8d88a25b)) (q (ReplayFast.packedGroup 6 0x97a39cc6710c5218cc03e807900fe36d469c8e1b236a310c87884c509ba157470e85471129097e93892211b5206cc0d890d70332016c12f8e111b6a034489d80bb0d721ce43ce8005223944ee9108db50ce218a4335863305820acc7118e0d0bda17a42fe85850aba387426e8e190a8e13141b98bba8e7336a49108db501a206c47089271033202fc060805b0cd61ad435c87a10f3a1ab435186e30d8e01bc0969239044203a41c1838d02d638340b782eb24f209e4048425fa4aa36a40d8819900b6097c00291df025a0ae489d425fa4aa49c46d481b10332030c060805b0cd6097c0b5802b005a03a4211812d0d861b243d087910d461aec39c806f0176088415c82bb0436392472985750b0a455c722525580d6034460b80c924b636e212fc06b04be49540d8825f24f605bc9388da90332016c05d86b50d7249e43d0879d24e61b8c363827d026a49dc6dc527b85720abc713425f82de49c46d4814f241a06cc0d890d70332016c33886290cd618cc12f925b24f202ec15c82bb04ca36f472985ed0bd217f42c2855d1c9613747228547098a2eea93ccda90332016c35a86b90f421e7437186c7025a04d4075927524ef14b40e052759a62453c6ad525b829e483406880d51b8e34c4878925b1b89097e0b7814f241a06c40cc805b019249cc13c825f01761ad43d086a300de08841cb8168a4e703249388da903620664061805b01221ac4357879d0f461b1c35b8135017612f426282b905763914729858507c149c69108da9036606c40cc805b1ca2373471080d100fa0ae493880bb0d6a1ae43d0879d0dc61b1c1c59238a4e306cc060926d24df3a0c732cc43084639dc1d483eb1cc949b623284691cee3a4c935c5850bd949a62de8e82a4cb48fc933919d036237cc913814f241a066402d807d057202ec35a87a10d4649946fe85bd1c1617a40378245080a37c42fe8e00a4cf00d401b8d37229e3572932d23f0182310c2118dfb07520fac6fb526388ce11bc230846b219217b42c28e6b1cde108421c926187fe395a92fc23f00dd49761608e22a4b716f43df8dcea4b3488433785ef0c06161470c8e2f1b86391415c80d324af0e3416a524f818201ac6f08c4308460ea436952478b0a08fc6ef4da9a1ae06cc6c781b11afe48fc6bc8da90bda16141fa8d86a47f06cc0d890d70332016c9238d751afe363c06882bd2476493c91f80bb0d721e743799163044e35dc90f8d7b039a08542ba85ed1b51458e060866b21b208348b18d7aa49f435c0d892471afe0af46ba80d100b60e646be822d071a207c901524780d6493c923925581a2305c6dc5247a49e06c40a7920d0366066402d9247045a089c7138e3d1b72444c91a87910d921ba4924924d2471491e0cc9247057a1fca929c0c10cd6436410691631b691fce02d86ab0eda1bdc106800d000e1fca927c1b30332030402d866b046a491c15e9253249e1aac3b686f721b2083489fd1631c411aae02d86ab0d9644fa929c235248e0af40cc805b01a20324698914f0e62356c6da80eb20d64362927c235248e0af40cc805b249e1e4435d86f5041a084c0058575017617b4928c46f2191493e11a9247249e49243408dcf0bd217f42028dc6a49f1ba43648235248e26b49268681166a48e417285e91b9d491e0d881b30332030402d866b23be36f472880d100de1a8c35387a10f3a1b0c373812d026a03a42969246a49b19ac1b78b22a49737146218dc2a4931ba436481990182016c335812d026a03a4294924782d605bc0e052458d02388a921cdb5243e36c291cc1990182016c335812d037e03a491c5203a1ae35d40d88d7f071a06cc6c7923b033202ec35a87a10e160b542f79202a483362c3df8d90a47f01f403c8d7b247b1cc4696523b88ce11ac6c48c431b0d48e60b7816aa46f119c05d5235856e073403e86bb0dea02ec10a85750bba17b48648e92a46703bc0d1807d067248c60ac9139a23244e4368522fa3da2e92889c66b1baa444c706522da45a36ba90fc1d5243d48b619c8e228dab069403d86d4a45707541544731810219ac14982728dab0dd40ac87310eda1b528b9d173017548a635b80baa44f03446d9522581da03ac6cb90d71af146a633591a9025a020c074816aa447383419c8e26a4430214347521f8cd602141488274a34f469c0df47a58c6218a43d2521d8672056290dc0bf05d548668d286b0a42f0ce41335215892e14a4288521380fa099a8fdd1fb017505a604186710cd60bac05f80df02d2484685980f7032d47fe04186710cd6005c02a805123fd483e3db87278f521c9a903c05b01a206740df812d22721b9a6abc1b106f904ce6ab8d9d048604ca6abd2071aae04cc110920f00c601240718074a41f33dc906c2470265482e6ca920981be0a741755207820a04cc3389207063e0c8c904819124160e6c60d89470a0604245f5520b8ce204140999207064648240c8830f1b2a482c27f85050a6e36b48bd8d2b12d614ac4ba517b810245ea905c6710322235c4c48d2b22f7037c14e917aa413041433886210c5218cc25a866718e604240c88988a40f041431a8621063204cc90385b91635481e57d86210c52199c27f850515de14dc2978dac8dff1bfc00992058eda1a62901d0d7036617a46c78da98d02364217ccda905f1480600b804723ff065c0b5510ba216) (ReplayFast.packedGroup 6 0x361c1d483eb1b050dd610881b71af208d410881b7037235fc6ba838b06e91cb622e80ba8d67030433581c7039a09dc6bd437580b608440db81b91afe097c6b98d791aea034403d82bd0332030433591630dee1bbc379876d0f421e7435e870b0e5a02ec1ba83391af609dc139802f04f2108c1678d891afa11a422e92408423066402d82110d66439c4e882bd0462492492f80c92276494c69886f30e621e746da872d23dd497e11882bd03321fca92dc46908da492a89dd24906d20e6489d525584f209ca836c5ed0bd215d42f7906d0425492612f8d92a47f16f47084c15857e016c06980bb0d6a1ae43d0879d0e161bcc16a820f0bde174c2ba8c14a4730ac42f685e90aea17bc107906da0da0b524e8c211246a3734359825f1b2608c44e8523184ee36d2873c21104be48c491a90e71b2548d60dc8dbca1cf1acc11882111b9a274607786b30422016c338866f21ce3714285923505620adc15f8db91b6a373c87b87310bd234c42fe82db1b8e115c21489d0a46b016c0cc915924a5439e0cc80c10cd6310c2118dc3005e131413b81371b6a1b2415b90e721b148c61c186b30422097c89d8d92a327034c3f951558cd6268e1b789a2a27701ec15e8199017e016c88c86c90f221bd437e9253044208b41138db924860bac0e683391b5309e413346b3842236ca162c6811be508466d482c50d6608440dc8e07233a464c8aa825f1b2e03440cc805b2232481c36186c902e61e843c88d370dc61aec39881c5017637bc2a382bb1c021efc7054da98d2e1aca108c0d104be066490582110332482c068805b00f603bc88c92070d861b240b987a10f221a8c35d86f5234a44ec6d451a580b6089c01c806ea27703440cc913b1a6a487c1188d39056e1fca359c2c504be1acc6cf80ef240e05bc20146b383321acc06882bd0d551ace095825f03760b14068819900b6365c6f980ef22321acc90386c71a6e05bc0b8879d1aba1cb486591a51bde0ae48f7c33906e9469613c805b0e620a5c6f88dd1056608dc01c82cf00de469438746b384be365c03d82c501a20664060805b0cd605cc0df91b10dd20ce43c88def0d6609cc13c8035012146c6077807b0da60562261c0c10cd6071c0e691ee880704ac12f81bb0806392c2618e4307d60ff47228e4d099a155429b440387de100c9188e45099a3932261c25f1b3e03bc03d812b037603440cc80bf00b6130c09786c30f421ab43719235038215042458425089246c469e5235817e03040b881731aca34f402784490149130e06184bd0a6e155472684c3223a3912918c0c307de0fe47228e43223b0e9c1ee46d38da21b3c3ce87a30d8e1b9409785dd838212f42a08536858b0e0c068825f0332016c36985dd1b2e01ec88c86c30d921e843c886ad0d461aec88e80bb058a3744913c03924bd0b1606880bf0182016c162806f006600d469b917b014637c414b91c8858b097c6cb807b0706034405f8221058a37c48bd82eb1a6e09e48efc03523bd44763188629233e46747058e070bda06e46f9924d23da104c6fe8c430b1d1776068825f0332482c2ee82119b3a08446ca921f1b320adc355c2350fe50846068825f0332016c11381c90fe61aac15f876d1b5e1bdc10845dd8332482c88e80d100b601ec88c86c30d921e843c886a30d761bd42ee8d3b1b5200d4113806ea417034411682b10fe5177602d819922321b243c886f50d861e8435180d10bba08d43f9806f057e001c01c918704230844904c5750bd9477e0b98090a30f388c90f8dec8bbb016c0cc91190d921e4437e86f50d7601ec06880bf039a0adc05d87f3042a08842ba82eb0bda09e41348267246a177419c81b91ca544760cc805b223a446436186c90f421e4435186f5227708d489d4da98332444c0e682b7017608548a685750bda38fa369c38304be19c40c98da9223a01ec338825f0326016c0cc911d22321b0c3d086a30d921e4437a913b044e08b411086c70f3a1b44077816f0da6056c0ac850b230e444c71e825b0372488a8c3c731241237ac6e981b92466375a89dc0d10332016c3f9806f05620adc15f80070072444c10887310aea17b4711511d81a2097c0cc911d0fe60ac415b8d9d0e62366288ec25f044208b4113913a8da705bc068825f0332016c36987910d921ba488c81350382369425e8541188614dc6d184c51b591b4e338825f032605bc068819900b61aa488e806f044208b4113913b0da603bc918513ba416367288ec6f50d7619c412f819301a20664060805b0cd600ec88e8c43084243c421f80a11cae3974139845f1c2a0adc05d511d8072001c6f0913b044208b488e513b81a2066402d87f304220af415f85751c9217b410546d38ce2097c0c9805b00d601bc110822d044e1b4c6f0911da41238ca369c0c10cd6310c210843f0da6028490482730d2e488a6d4c67104be064c0b780d10332016c6cb807b01de446436486c70f221e7435d86d102b2056c6d48dfd188643c48c38dfa9b5301ec0cc850b1c0e06e46f991ed06d6104c05d425f8332030433581b1036648fc6d4825f244e37cc7038db324ce49946f790df04ee09e4015802f02d6108c0b78dfd00fe44741c6924d1be2492439887911a6e1acc048511da4ce489c0df92070dd248943c88d5d0d66453c0488d3684bf36a40d990d701824884938873924c6))) (q (q (ReplayFast.packedGroup 6 0x19bc03686090bda16148ce90c922c609f4157866f00da18242f685ef04be4884896819900b61a8c35387a10f3a1ad438780bb24b2495c2328d3d238b43c4724519d817e030402d83ff00de0fd472b803323b235128b1c06d227f17b42c2922123894326337806d0c1217b42c282110bde097c910912d0332016c89f82a921e243247108e191c3606e4122846506ea434a864c66f00da1824910913f055243c42f68585042217bc12f912d0332016c157919d037243248b1838d1b46369423282d2a33b01b42f6858504be4884896819900b6090c73b8e8308ca434a8b1c2af0cde01b43049221227e0aa487885ed0b0a17bc12f912d0332016c335839921920e3419c82d317422e9420983f51cd544fe8e7839921920e3450d50c980da1bbe2f6858507ea39121d2c38d067228ba108c06d0cde0844237846708d643242f685850c1239ac8239260842317bc12f806d244244b40cc805b04861a5c1088375a4f60acc708423f8176434c35a87a10e16495c708827b1bad084605d86b50f421c2c1c882d480db097c0cc805b06ea0e940da806d0bd217bc11f82111b2e36cc6f98e07233a01ec06880bb0d6a1e8438586ef1be2091492b46ef842201b42f485fd080a3802108c23f00da17b42ba837504be030402d866b04221bbc6d68dcd00f6034411a913f236638f41c69239038e07348b151b38bd217b431886290bfa163c7448c4308ba3a0a89fc19901761ae43ce86f3018219ac66c9161227d458e13b8e208ddf08fc03685ed0aea097c0cc80c100b619ac11a86ef1b2603448a0914704ee00bc0e3842319b201fc6d25147a25a36640e68cd8a283119c23591408ddf08d411f806d0bda15d42f4819900b601ec37790e722763364233846b249544ee06980d51b7217f46e350e7818219ac0e381cd24611bbe03d8235042208fc03685ed0aea17a40cc80c100b618c4314866b01a2163c1ea8c430dde071c00381cd04ee46d423390d08ddf17bc66c820f08c2119c3778e7d0f4217f438592571c65438e19c8bc0842308fc03685ed0aea0e940da83750422066402d91eb1b7a130c728807b01a22744734c23519b12746233846b1c92310c722423f80da17a41d281b506ea084412f80c10ce219ac11f82bd05620adc8f58dbd1ca2384471382730e6217f416d81931a7a1574725823513a108fe03685e9074a06d41ba825f018219c43358d971b6637cc70382b9056637bc6f882730e62487c2fe82db032634dc6e8855d1c0208fc4e8c1730a8e239a036c3a5036a01b41d1c3a3057e0b046f943a39c160af4729406d93a20e940da837504be0664060805b0cd601b47058daf1b9e394c74990c900f602ec35a87a10d460e8c711827703aa46946f643a384be36bc03d819900b6432405d86b70f461be436780bf01820ce40e6826704f243340ae850b1d0a310c2118e7b07520b161f58e6880db27441d281b506ea097c0368e071ca236b41628e2106720e8c234846d182b451c74143a3858a38840e6825f1b5a01ec0cc80c100b602ec35b87a30df209b42de926e858b097c6d6807b0332030c060805b0cd609dc01781c703aa108c6f58e83044e11a466c85750afe0f7c73b406d93a20e940da83a300da305416290e721c608b41139112a1cf06d434084c2a1c711bc0cc805b00f602ec35a87a10e1606d466c8681018219ac7088e2704e609e42eb82d09a83142c7194c15874a06d412f86811b3d01b61d281b507460e64237825f033201f40368d971b3e364c6ce81cd045a0e3460a43a388de274412f80c1074648346cb8d4123ae310c2118da3075237de1f58da09a83097c0cc80c30182016c33582770e62487c01781c71a5e365403c822719b215d42bf83df1b450e8e23789d10332016c03d80bb0d6a1e84351806d074636cc8d29242874711bc4e8819900b601ec05d806d0d6a1e8435683a5036a1a0403d80c10cd63844139873104f2477c69e433b8d023842036c46f13a2066402d807b01761ae43ce86f30d6e1e8c39f86b50f421ab41d281b501820cec6218421084610941d183a908e243c48718d4100da35140b991b29a8301ec6fb8d37007605cc049406d80f6016c2bf916100da0fac8ba8d40a1c7370c33dc3eb1b810e8e1d281b508de066402d807b01761adc3d1873f0676310c3408e4b07de391219dc07b08de19ac3408ce51c92142c2de8bc5083a0cce199833b0cf60e8a359c66b0d6636f26c1c5bd178927461d281b506ea097c33580d101a6032406a8d931b7a37346e78db91a62371c39890f11b6a1ace6e283390b7a142c5e243a586ea084412f81990182016c3358d731af2363c03d86b324760e946bd8277005e07546bb822713a2364415f8d8319b2034c064923d1af9360e06185750afe0f7c6c349d18422097c6b983751b1e030433583a51af609dc01784231b12142c6bc81d51aee089c139923b0d6601ec0cc805b0ce217b42f4857513a233641588d7d0bfa0b6c6ba8d8b0aba151c4f34cd9a1c6083a1d2c21106ea363c91d8d790d66097c6b9807b0332016c15b83a51b2217b42f48575046a083c37b876d0d7a02ec4e8c0d301aa35f42fe8d8a874b08446bc82b706ea363c91d825f1ae601ec66c819900b619ac4e88d890a1616f45e2867b06660cec6ba80d101761adc3d1873f083a0e8e1d183a50c3927460608c430846) (ReplayFast.packedGroup 6 0x493c0ae815b001e490c19c8e451ca6310c20e8e48a49f066405f80c102de490c866924f1c8a36f4621817102e639246b28d3d0b7a013c20d84250149493e33583391ad22f1462192478d0249a2866cdcf1ca6433419c827902be00341335243a4f23842920c3390b7a142c286826b04da339c33e836724c5432e6c7850b1b1135be749850b218d177673d86811ced01161fa806d033235bc0dc81b7008a44bc2ee92350da6310c93591e1067246c46aa90caa36336442348d889aab016c8d846d3836e06e41fa825f00da4884896819900b6370c6c38d5501de1b4a91ad2211c3249ac880512fa25e0ae415d8e4524d6394a897d2211c223864935923a8bbb01146b781b703720fd412f806d244244b40cc805b01761adc3d186cf0df23554621926b243a17740ac800d01de09b48978d908bbb35bc022921d0d721e7436386b50f421b8c0dc85270332055c19c85dd1b79487635c879d0d8e490a6aacd871c323914077921c808b35bc0db8d5525120114865d25b1b9d0116036922107ea440405c815102a605bc108825f225a066405f80c300b605c40b9804508c611a48c88d891ad6351c735917b2196378413c80390396099c37d879d0d221b1c0099265073a102e25e83dc808b05cc05c815102a619ac86390cd1aa61174209840b04f20a747458baf04d637b402286fb0f3a1a42880d1b508d2388a6aacd6f036e06e40369221220235546d4d23b250135566b781b9036e44040a9816f07ea084412f806d244244b40cc80bf0182016c05d86b70d721e8c3ce86cf0df21cfc36391271ad2310c6aa8dcf246a371488885bd083209ac212808f04f202a46984d5582a605bc0db821104be01b4910912d0332016c0b8817322323554696917b24dd35a60b78dc302e205cc6b48d4522f6432c6d48ddea24f097c0369221225a066402d80bb0d721e743639240a20305bc1fa821104be01b4910912d033217b49358dc31b0e38647228173057235148bd9247224e377a6b7c3f50422097c0369221225a066402d928325224a2c0dd928900020aec05d86b90f3a1b1c6b791191b1d35be6b7806d24420fd4941825f251606ec944800105760844948912d0332142c9278c431b8a44046c4524f87ea097c0369221225a06646e191011b0d35be12f806d244244b410883f52522066402d9283251606ec9448001057602ec35b87a30df205bc0a9924f1ade39da927c15302de097c0369221225a08441fa92910332016c941928b03764a2400082bb01761ae43ce86c70d6e1e8c37c850b251a310c6e2817102e635ac6a3917b249e432a946c1510332361c2979264a51701b410883f525224884941825f225a066402d81b5250a0ce415c80bb251a1adc3d186cf0df24a240ac800d04da4a2c73b8e93188649a2945c3f525154a4694792511cee49b4867528f8bd249ac2fe8e7708c239ba946c16f00da48841fa9283036a4a1415c833904be44b40cc805b01761adc3d186f925124a3473b8e931adf3734621817102e63a0c6b78d510b7a432c13c826aa51b4a14945c50b0d02431a944c3f5042201b4943c5e924d617f42028e6ea50b39147288c430a163922941d1b50a163882940ce110576394a2eec6a70bba499293fc23b224d489e02d8d2d22f6489c6bb524f84f2493a93ec0bf018219c433780a30152006c029842308a1493e12f806d244244b4133826b039637b42de924ea4f348f47115277849242f2939c425084149c66da81711abd49be6bd8d2d1aee432c6d4c1cb1b51499602d812ea4c707440e7861ca4c301b4910825f24bf483492ed1d71b5d10762de841ca4971a047425249866e0cc430e524384be01b49108d990332016c0db9241a23235ea91ec6811c4148ee15c925ca4630fac70a51df897a4766077812ea33b108c70d516da46a3732108c21122da1a5c713516d80da08448b6914d1c7e49ac1fa8e2ea2db01b491082111c1a0ae412f8d9d0672338c896819900b619ac05d86b70f461b3c37c83f51c5e310c719926b1c7e16f45e2826d04d619f4286800d03a2073c0ac916386ce1872888c2b90672003c008815f082a09b233dc6811c79084633d806d0bda161410883f51b8519ee10886971b7a444403692210d2e084412f866b1b9e364c6da839906722e942de867aa223084434b83891b7919ee0608dc51886108c6e183a90cf5433e6218e8284230e44108806d0bd21a5c1cc9163222248841ba825f225a066402d866f0cd646748b68daf1c4648b41d28ba1174a0aa412090d5219e104c74590f11d0945b612f806d244244b40cc805b22d9467612f806d244244b40cc805b1ca645b62ec824121a944462f491110be6394a888c2cb23ce0b2c13c85e900da488412f8199017e016c335916d174217546d78e23219a09f46a985f71d16444487884131d0945b62f4825f00da48842f9922ca2c701b410885e90d2e0e64910825f0cd6458c1c88c01174e30641308e231b323844340815702a638840db92071af5458e0369221042217a434b83750732097c0cc805b072244b433582d3174e30642ef922d1ca5084633782110c0543268b68e7b08ca3a12353ce51036e35fa108c21104be01b4910912d0332016c33785ed0b0a1824864827922c60abc13e86a70372090c6a8919d21e21a8c74187a124da1ad405d46a7848643248b1827d04f2)) (q (ReplayFast.packedGroup 6 0x16c335806d02ae17a42f685ef0bfa15d40578ddb1c92386c719837d01a60abc122838305aa1c3c389879d0eda1bcc35e9161017637f4235926b1cd5055e02286710cde055c04384210846008c1d480c50d62116a0abc5e9003a01b428580450ce219ac7248e7d06fa23a40ab855d1b8a21662a3885891d319bc3044157a18a41ea036c50b003a011403685e90bfa02bc0ab8ddb046b01142f485fd015e23a411a80c500ce01a48e642359c6619bc3358d6882af142c1fa91b4815f19ac0428277004208d2036c0450ce219bc03680870842108c2f480230752055c062406d80da0ae40574deb810e008c2114d698102351c154827d0fcd23a67198e1b06d219bc33580e11b8a0e64348cd470552098e13e83a4846b19bc335808504e609dc06281d52275055e22d80df0c1102be28581a700f6016c73e80d508c202ec35c879d0de617b42ba83ef1cd649ac6fe823522c101b628581a700f602bc89c806d236902be3358e1b010a1a3c13b81c703aa35a200ec15502a6055c13180af1b1e0114335801d1ca20df41c192071b99007633583390d223884010801d04ed02be47480450bd202bc6edc0870842108c2428d5580460312474c66f015e021c210867108460ea422d8023008a0314358c0df23e902be057850b04c6055c0a980450cd6432c724837d0706481c6e240af8a1619ac19c80af0042007401182772339098e0aa80450cd6019413186910d5f0e04728469180f60114337866b06723884042868f04e644e413b8e071d06071c0ea82bd1bd6089c34891431d111a4602d80d508ba3552131c065008a19ac057826307024a12131c065015e142c0ab815302aa01ec022805b07aa11ac4748ddb08e243bc3598e49019200d40438421084610941ce80930d621abc3ce87a30d221adc00982630175376e03280af0cde142c90e8087084219c421183a908b6019402280c501be0fbc6ed8e4aa43b011433591c587023922474c065008a23a412f8e1b2237021c21085e9090a0312474c065008a19c433788e9010e108489c84231c220ea422d80c501be376a474c07b029e0114338866f0cd6386c7248e7d010a1a3c139837d01aa09dc6fe81c70462446c719873105be0b5c0c9845711d21574473847911bd02be285815500f60114337866b067202bc94180850d1e09cc13b81c703aa44e46b491438bd203142fe913b81c20ab289cc66b219b021413b802f084535a602d8e7d1bfa378406a8461057a089c6aac5ed0aea3362057c33900db11ac1ea850b00f6016c036847104be386c6da823b010e10840688035084a45d415980af0bd1097e3188629010a1a3c8e5406d8a1619c4337866b00da021c2108423005e0ea422d808907de09dc11d406d87de39f2022c25f008a034c06480d500da36746978da721e21efc9304d41897a04ba5d7c3ff1c851cf62f4926b1c5e17f473746ff9d2613146c846d39aa643c474546b39ca2392c69e850b238908ee7108d391c3a142c8788e1a842317f469d8e3d21e23502057ce0d0bfa3872036c04501aa0324068806d244218843148db51a62371c8788dc50422373c2de80af06d245b42858665196216b465140af808a03440648d3101aa371c8788dc500da48846da82111b9e16f43358dbd015e0ce41cf8bc51b82103c2248bae815f011406880c91a6203546e390f11b8a01b49108db50422373c2de80d31b7202bc12f912d018636f435983391b9a06dc6ba80ef047649dc6d8423b80b600e40e586ff04d9084602280d1227617a2022c06d04be0fd40228da3188649ac9304045808a0fd412f806d244244b40cc805b0cd608ec0dc81b7225e4a2410886d318861cf46b486cf0f461adc05d91b123c20ce45e28d550bbe373a6b4c15b02ba03bc19c8d7e8e7b01b41fa81b9225e097c910912d0332016c880921d01750846944823b036e06e402283f504be01b4910912d0332016c39e82110806310c8d891e101de0ce489c815e880739ec6e190c908c605cc8c8421182de1cf4944806d07ea08ec0dc912f036e0114108825f244244b40cc80bf00b602ec35b87a30d9e1be439f90cd1ad2310c89380ef02be0ce42018dbca24f35fc6c49111083935a672283391ad11cf6944806d07ea08ec0dc912f036e48848809126847701141fa825f00da4884896819900b64a24913912f036a000415d8d7b228608ec89c815a847701b4910922725120fd48978001057636d410891b52522011412f912d017e030402d816f24e205cc69c917b009e374c05280390476109403786a30f421cf42f0841aa44f4a24036821107ea4a44022825f244244b40cc805b01761adc3d186cf0e7e493c0da8001244e056c00780ef1b0e35ec621926ea44f097c0369221225a066402d80bb0d6e1e8c39f80450422498c9348c43244e003c077926f883a3622913d26918860844931825f00da4884896819900b602ec35c879d0d8e1adc3d1873f008a489c6ba8dc5083a04bc25e926ea44f310c0b7825f00da4884896819900b602ec35c879d0d8e1adc3d1873f0d6a1e843518045042205cc9139265097a49bc20e8d4722f649fc6f0526f81860e741ee526982de0fd4108825f00da488489681991b86361c0b98d4522f649fc6ef526382de097c0369221225a06646da8d7b02e634e48bd927f1ba5493e35b87a30e7e1be4367912d0332) (q (ReplayFast.packedGroup 6 0x1b0c36387a10f3a1b8c36881591b8a07140b9838d1a8e38cc0408d348e4b05440e7833908261c928fac483018946c639e82c32361477e1b4866b1c5e370c1cc91d1871a2e928d8c66f0bd21204304517f8c6218a42f68d350b1d198e022853b08ca07420e7c1510572069400e807b008a016c05d86b70d721e8c3ce86cf0df21cfc36383f50cc6073c735915123be3622331c3f502a20ae403d81a500b602ec35c879d0d8e1ad43d0870b06d20074022853f097a2ec46c586631cd239ac8a88d889b1749ac2f485ed250e38bc12292589763011429f84bd00b62eb68ec91b08cc70074022853b0a8214fc25e8151057201ec0d2805b01761ae43ce86c70d6e1e8c37c86b50f421d2c19c85270c4218a43358dfb039a09b42088e692362335c2f285ef08fe362c2aa84810cc62eb42d18bb09b1745fc6c54cd780b6335a8d8ce7b22a23642734c1a500f6474266fc05b0bda335e2ba8e6883a30fcc1f78e7f0aaa39f20e7c3390572069403d866b0a1a44442de841904da217c1358425001a072c0e881cf04f219f40ac816f06ce023c30e8cd719be014405551018aaa0fcc7474151803a05440438423005e19ac13b82bb88120aec8da4151834a007402291c5240e054423690c908d244040349151010a1a3c8d8919f1b8a482c69a8e3282a3481c16081a5003a01ec022805b01761ae43ce86c702a248848fa8e1922a2477c6bd51f5a4420aee022853b07e60fbc8fa4151a40e0b040d2801d24de054415d801d034a0b0403d805b01761ae43ce86c724e237ee022805b1bf645446bc91dfa3be14fa938c2c100b649c405d42138ba6084a93bc57507bd49ce02d81351af949c604280450ce219ac13b81c724e214fc29d80af00d949c635c879d0de60b0402d8e2f045a083215dc2c100f6069402d80bb0d721e7437986b50f421a8c1ea82bb1bfa462c719822d041e001c03742bb80f6011415d853b07e60fbc702ce050aaa380215dc3a100b602ec35c879d0e6e01149384151810a01ec02d80bb003a0114335921f0e6209cc13b82790042071c0a88d35057639aa69ac6710a7e14ec06284cd01ce158215dc6b70f461a3435a87a10d5a01ec02d8ddf1a8a00e415d415180f6016c05d86b70f461a3435a87a10d5a34d401c92731bfa34dc1d08150a4e7016c2bf822719b134d635b87a30d1a1ad43d086ad00f6016c6f08d35074200d40a8c151012149be160807b034a016c05d86b90f3a1cdc0228e1b1bde49cc70c915124de35ea939c04500b60e84938c57f24d30f6425e853ea40f00748e280450cd63a1493490c9082645446c891ed01de373c5958153240d49a671180850d1e0da41d181a500f601149348e7b22a23644937c53f01de12f48cd5269808a0fcc1f78e8f1d16498e2aa853aa30f1ad43d086a31c4602143478e0b234a461a8e2d13f008a069489d9227238a493c8a892311bde38346bd9261845a1fca927d19d04be38628cec3d508ca4672913c2b3057a37c28e2c0452276069403d805b01761ae43ce87370de647149209209244d490629f84bd034a01ec8a8923123a235ea918c66f0bd202bc304522780b619ac6fd8e191c5e021413b822d038e083a8e2c0450a7e12f402d91c5074248241ec51f59c3a155470f51c587aa467612f8e1aa27714fc29d86d38ce218c431485e90bda17f42c7806d899a158200ec06d1bb601b400e80d11b991abe7038e930c6218a43358e770b26103e2bf8bce803b01b474180450cd61abc00e806d1d2611a403d805b034a0b0405d86b70f461b3c37c840f244238842de8339248209b40068158881f00740368e9308d201ec0d2805b058202ec35b87a30df2381c2078e210b7a0ce40e6826c881f01b4703801d1d2611a403d81a500b60b0405d840f1c7a08b435985f50da63a22387c5bb0c391b4e02280ae8d67021416080bb0d721e74379866b21a609e413a81c70419103e04286b70f461a3435a87a10d5a01b403d805b0cd61cc413982771aa209e40e3803505773994048840f02a30544009406d803a0114036870f0da60aec06880c901aa1acc8e2869685771c3c00e806d0da6394c15d808724a2069c03d805b01761ad43d086ad22761a5c713928507de4874359513b803a494403d81a70e1e01b43698e530576016c05d86b50f421b8c022866b223646741c08e4a8da7069c03d91f522761a0492882b900b602ec35a87a10d5a310c73d8e3f07de021c369921d84fa49cc732513b8d0244ea8fac0c901aa1a0436951c5a236371a8cecc43008a19ac29583ef1c8a0df41c181c51b85446e043911aa2870ea406f845aa277310c73d8087008a0fbc745911b81ce35566aa84228e1f1c3c89c806ca1d317542eb917102a6260a729c0011ca51c3e036808708460ea438742c5858a39ea732c035012901b600e850b008a19ac92591c4803b01b400e8ddb810e39926b4c0870846008c88d401d9ad201b4741801d00f601142f485fd1c7a02bc71090e9055e091406985ed0aea016c1fa8e7724d6381c0e6916119b21bcc209879d0df609b26b4c06d1d1235a47108ddb21d3066c6e64ddb8bda15d40368e8308ba035403d805b07de39dc9358e07056e07347344d698bd20114337866b010a09cc13b8021018a0b8430448e981a6032469d470f8a1648c48da46b1839a055e11690e880db142c0d3807b008a) (ReplayFast.packedGroup 6 0xf5412f922302be0fcc07680ef0665411e19c8b229ce71a04703415780f6016c0ab467b8cf63816022853f09aa12f49394d8b808a48c25e3c5d519512ec6713867b1c7d22c62ea8bc6915338f42628d7c88c332bc2ed8caa8677389c3408e3e866735f471c813f1ac503c600e8045058603c4033922106660cec23092350e7a49444548e5308d2117c07380c50bbe22c2454d251003a01143358ce50672337c42a8d3488c30cec1ea846508d6117c88d87bf2191117e7448e7d240e14ea19dc45f08c6117423090c70a7649ac9038e6a866701146c580450cd60e041fa833301e2488403382c3003a01ec022805b0e7a44bc05d86b90f3a1b1c4548bb11c0a0cea454ce4b1ca6039c88d88a89c0b19ac702433b8676388a730c68119c9381619c88550d0203140738e8a866701141998d8b834a3812199c0450cd60e041994d838a8e2272199c0f100ce007403d804500b60fbc89780bb0d6a1ae43d0879d0e161b1c1998d8b1762394c7288e45188634d42ee8e4897634884033801d008a19ac672853f0a762ec49038d8306722f1442a85bd1a6a39aa6c1c4bd00b6386426a91d91af533963358e771c423a4c62183391b063a0a199c07b00b603c41f7912f01761adc3d1873f244200743358e731cc233947088e531c8a310c1998e489ce74a1c0784ddb803a01ec7498e211bb6395c7414e618a4e1a0485d4879885221e272bc3a10839377e64d852d18f52ee63358bc10a5a2ee2199c5bd221e0ccc5e241a7834a069c728426588e219c42a3855d04c90dce6de82b91b6909963358bc1193609941b98e1081e30114335838101e133a615b90d881e310140788e4b01ce007402287bf1ca6105c7228069188622a672488a5818a1776042923f1161105e7298df30c6218a41ea857f0b26229445480c481e3101400e8045034a03c420b853b227615042ee924d19d2177c5bb4ce997621b0c6e787a12361337e022853b219239bc82385551cae0ff473945dd808a14ec1ea846d21923a2c2bed0471cc1105e20b92511d2611b423490cf0bb9105e8e685e9188617f474484671cf903c60d2840500f6011402d80f122760e8c05d86b90f3a1cdc3638417073a37ec0788405034a01ec02d8045003a44ec1d180bb0d721e7439b86c7082e0e7435a87a10dc61a8c29d85410a7e12f4734857d22a235d492681c48afb370c0e091a502de05cc6ef917b1a89105e022853b1d1644045d840f385be09ca078c1a5080a01ec66f90e3034a01ec02d840519be0e8c05d801d0cd603c41ea8c4301e6105c19c92471789105e03480450d023a2471080e724b103ce0d2807b00b602ec35b87a30e7e1be4367801d0cd63a2c8c390c701ce0ce40e69111082e21540ae8267084a023c0b782790152354a078c3a3003a011431886290cd6164c2ee80f10afe22946548bc306721a042ea8e21239232aa078c6b70f461be436781a5003a01ec3358e9319d2461c19c81cd02ba057c1338bc30cfe03cc07883670afa187266fc045239a17a403485fd2392380470e82bd039a337a8b1c1cd178a05740af82670b7e19fc07980f122c549c63d1873ea4b30214062520b810e1082230c46108ba30528e4c66b010a09cc8bfc2e10189443e20e84171c2210a43988d3ca1c7381c3408e0aa17711c4338855d003a19ac7498dcf230e151c87141519a7a1cc4708401d808a054400e80c701a203246de86d39a620204887401d808a19ac00e90bb003a1b4c91083f502a239147138c4324d60dd48f0917e803b0114335838105860fd436984050e7a011400e853b240e05448f0920aa3631b8c0e246d38da643be02290ee8da71b4c2e883f502a239148d88c4323c11b4e00e80450a7614fc0a88e530da64724345c0450d15472600e8151008a14fc29d86d307ea150425e807b1be639147138dbd1886454491891c9033639246bf8e1122fe104c07781cd24ca1b0c36487a10f221b8c37e81c102a609b2905d12f22fd474e27e84daa3630e8c8bfc3f5003a011429f84bd02a201ec02d8e4522a235fc07781a3226545c633791d29c0b19ac0cd83811b792f4627e8560873b011429d8bd1073a0e8487681d097a311b4022853f097a14ec02d83d907e615fc70249fb8bde175c5e849f793ee176c4fd4bd397a2175c5e94bd18cd645c45e84151803a01143358151018e034406980c901aa36e449d83391a6202041fa9131232237146e1806922fe373c72ec5bd165524ee6da87311a61100e6a587311c39073e71187311aa5054600e804502a20ce40e78409010e310c210853b1cba482c2019207127646c48ef85df218d24ee337847108c6474c8634403810e007421183a91886395c022853b0046096c0a786710cde19ac201917f1c5e0fe48c8808904fa0aa46e1819302e623ba201c0870842310c204814f0ce218c4314866b218e164c23191911cde02242408403032643a449d520b9cba00740e7845f0e4b021c21183a9008a1c9429d4e618aaa0fcc1f58e609cbb007402281cf0a76021c21183a90842109462181510572069403d805b01761ad43d086ad1cba395c01d92071c5e0fe48c8827d0129481e04384230752008c210866f2236031406f90589cbb0fbc392c3f307d639842aa8e5c839f054419c81a5003a01ec022805b039e14fc29d84bd0a82198c3928e6b00d245446c480ef025e))))) (q (q (q (ReplayFast.packedGroup 6 0x1db437b820e857702e402280b70575106e3358083008a05b407490d7001e00746c886ff233603446e740b78ce219ac05b440d801e497a201c00f241a01146d38daf2236475a1cfc68118290e7602d812d1b210cee0d48d911b120cce2de8d7a858b388c2bf8dee8577003c6d782698d0236b20d6c6710cde020c04080871a5e115c43c8da4818f0af46f740b98f7e003c02286710cd610146d380b7810644140b6801f01ee031406f8196815f003c022866b1b3e3844041915302d900760d481ad1b1e435c6d640119c36487c6f0400f8022003c06480d1018e011436940118172011400e800f01a6032406a8011015e031c05b8d3d1ca602048788e490b7a22b406240f19be6394c31886290b2639142bf8ca8816f011400780c70cd6007405c833910aa02da05cc00f01a603446dc800f0192034449d40af8cd638d47258e8b08060ce43408bc50b7a117a008c045015e1efc00780d501a6004471383390cd6007406388e9010202de42980c4815f003c06a80d11b8d003e199800f01e2007433580af016e03b405c8339178a177c1cc8dcf046b0e345d040b9801e02dc928840523c2394c7288c4308da337a05bc0af001e011415d80b700ce49ac6b480b91c8a119472440b98bd201146b4801d0cd60ce411a8bc510aa10340628485175502de13480af001e02dc05c804500b60b1419d89d11be63944722822d0a7e135425e8d7f01de499436186c90f421e4435186f500de458401d85750e790cee00e80f104bd0b1615d8269015e003c022846508d60b147288e490afa14ea162c00f08d6119420280f1003a0ce416287250cc50b1612d866f0cd63a0c87882a91aa209f451a42bb81e245c2134c0f11c4e007412fc3990483493459a40af801e1014078801d015e4944076815b08da11a460a8cdf0732496c62181571c91056e72983991b9e055e1c68b3481db453471f40af801e03c402292311c2202bc8da840908ce471471040af88d6467415d8e20802338d40578e0c801f03c4345825f080a03c400e807b008a016c33d815724420dd405d86b70f461b3c37c873f058a09041cf80ed1c96394c7228c431c9217742de841d0836003c008842502b609a40b7827904fa34f407080a881db0dd433d807b0cd60ce45e2885502be057419d800d01da03bc0b7826704f209f413d9191073a449c34085bd19ca4544735439f84820b14202867b00f6016c12f80f102ae48841ba80bb0d6e1e8c39f86b50f421ab400e839f1c96394c72b8e49010e43c490e8d3c873f090416284050cf601ec02d825f01e2055c910837501761ae43ce87370d6e1e8c39f86f90d9e0074022866b06722f1442a815f02ba003c00680ed02de099c13c827d04f60cec1ce86810bb649a46ed439d9ae2354c6f68055178d0cee3358bc50cde18144588e8a84830b1433d807b00b6097c078815724420dd405d86b50f421c2c00e8e231c220dd41ca83890482465c5ff42c58cf601ec02d825f01e2055c910837501761adc3d186f90d9e44fc377806701e2007403d80450cd60ce442a815f001a099c13e9171018a038493583f51a89055e33d825f003a01ec02d833b074602ec35a86b70d721e843d1879d0d461b3c37c873f0de60b140ab839d1c8a37cc7298c43045a39248b0841d0aea0e7c39ed04f1c850e7600e8405074619ec03d866b06722f140af800d04ce09f48c8839d2342382a1cec67b00f6007419c815f000a016c116806e82af1014078804502ae392c0578e1082af0b1433d807b00b60cec1d180bb0d721e7436381571c1637ec73941578cf60cec1d18157058a0cec00e8e23236a10249378e6082af021412f866b02ad0b16202867b00f6016c19d83a301761ae43ce86f30d6e1e8c37c86cf04be03c400e83d50e7a0e7416283391be6394c116857f22c10b1631486310b26007403d866b178a21540af815d17860034076816f0bb6099c6b882c504f209f402b8d53178f0384051439d8c520cec31883d50b260e8c33d825f003a01ec02d866b073a37cc7088e53045a02142bf8ca919b2071c2ea8baf84ea09e4869439d880a0cec33d807b00b60e8c05d86b90f3a1cdc5d78e0b073a39ca5d7c01d01e2101419d873d0cf601ec02d83a301761ae43ce86f304be011411680af07aa46bc711415782ae09da39ec6290c620f542c9866f1c021814745857f178e32aa19dc67b01e201ec1fa873d24f6362c19d8e451be6073466b904f175d0cee03d805b01761adc3d186f90d9e097c00e866b067221540af815d001a05bc133827904fa09ec19d86b180b61ac26c5c4050cf601ec02d80f10e7a49ec05d86b90f3a1bcc12f8e01045a436239ec0f1008a1cf45d8d2311c211cf633d825f01e2007403d805b056602ec35a87a10e16362c6f7822d0bd217bc92682d48cf706940cd8dbc867734dc8be8dd082af071c0ab425f84be0cce078868a84bf03c403d805b1c4e069412f8e3f058202ec35c879d0d8e0ccc7178e271c7e069433d433381e2389c0d2807b00b6097c71f82c101761ae43ce87370d6e1e8c39f84051c6a0114199922106760fcc6ed92631c710cce71f839d1761097e202825f07ea1cf212fc0f11c4e0694671801d00f6011402d866b244e37c405d86b70d721e8c3ce86cf0df21b1c12f8e2f229648c47028e0d2446458c71e425f81e2389c0d2801d00f6) (ReplayFast.packedGroup 6 0x217c0624375867245441ea80e300ca19ac6b7885501890cee749867106750b4631486310b260aec071866b05a239246f98e451ca6105c2bf85bd06e90b4631486310b2619ac19c82d107b337f47358e850afe2ca2168c3390c5218c42c9866b05a214fc26783d90b7a2f3c2bc903c87b339ec1f88e8e85a30ce416885bd0d021aba168c6290c62164c73d8e930a160b4219dc55d06763a2a1ced25d02650dd65e781532212260a19dc66b06721a045e085471b9d0b4633583390d022f0c2bd8e0a8577003c31886290cd634046868d191a520ce42de8bc520a245442c9840f1a2907463df8065001e19c433781d10266369467b8da71b26038c8e680c522a202040d6855d1b5a115c208854710f907463df80b9015e44b48e685ed22a215d40e88e071d063734744805f039a1174134c23301b233620e8c7bf0ce245442ae83d500ca003c33581d120a24a1428580e3067239f46e28859018907463df867122a21574032800f03a20ce46868e4b1b7a038c2a3889d018907463df8065001e19ac42a8bc11772031426980e31a42150c68e415b9c9603646de40c7801e33ec06c8d1c8173386c05c8e2308d237bc02f800f1a0a038c03280af225a36d406380bb019634e404080c4818f388c2348def00be1ae43ce87372486454429f8e19097a0e8416283d881731efc70e800f1a0a038c6cc8e1b00ca19c46da913b018a1574710850b1b0502be05782b9056e37ca057c0c71c21011672583ed1c89007e3d285e6801f43bc00780450cd6007c6cf808302da00b48fc800f003e47ac6cf866b010601140b680e9015e09a4906807f017237cc9108e11016e16f4729821302b6016c0e880ba842711949358e4483a3016c89040b9801e007c8f580b902b706746de40b9815e007c713800f23d6367c3358083008a05b407b8d6504d2445435187a10d861ad4158807f01d2016c05d812f08ce12f429f8e50803f007c621800f008a43b401683a9216636841f58da2803f003c9068421003e488420690d70676108400f9221081a19ac041804502da03dc074802d015e09a486b923b0172016c035815b1cd6362470d807d03a202ec92882131d050746033805b0d721e7436381d082b7108400f9221081a19ac041804502da03dc074802d015e09a486b800f241a083c91d80b900b601ac03f815b0176432423384691d26084e29f84cd028d056e007920d24420ccc033805b0d721e74363815b0b7a38640e8c40b025d056e35a87a10d46016c6b88037048a01ba00fc0b9084202bc1d181d121ae0dd4057842101720e8c0e8826921ae007c201914a803f10841d180af01720744007920d003e084c07684690826056a109d0df04f201fc3358083008a05b4074910502de09a486b805b01761ad435c87a10f3a1ab435186c7073a0aec1099267012234dc03782972385084e03f805b01761ae43ce86f30d6a1e843858279001e4834116821305a10aee02d812d1af9007e3358083008a05b4074802d003e435c15d841c83a3003c0228daf081a36746d28da31b2e01fc23481d1035200748a88d7283a308b40698085001e483402d866b01761ae43ce86f30d2608342e981c7175d02e621080af001e483405c9221081a435c134833b081a011491d83d52192106c22f81d10a75117e3358083008a05b407490d72476003c906805b00fe0ccc05d86b90f3a1b1c6a0853e883710343358083008a05b407490d707aa4324007920d00b6106c03f80bb0d721e74363833308be16f437f812e88bf016c8928e2086670ccc6c8441b80b6386c6c48e8300fa1314899420f9c6638342de8e3e8173108405783a308be435c1ba80af08420e8c22f80450c52435c1ea8633017210841d180af08be020c86b82690cd601140b680e907aa432402d846d01761ae43ce86c7041e108405783a308be435c236866b010601140b680e904d20f54864841b08d511b6319862907aa1374318859300fe3a146c48e832316131444c441b845a016c20d857f0d2511ae7198d7d115201fc8cd445f87aa43240078daf1b4a365c22f819f1b25117e2bf807f001e367411680d300b61a4a210c0af001e011433583f508be019c8b8926b1b46020c882816d018a03dc210445f815e0fd422f8083008a4414335816d003e03dc022866f0bd2031430484218ce2108222fd227001e01146ce8da51b46365c069822d08be14fc26a8d7303521fca22fc00f008a48c46cc807f1b3a034c00e8dad22821ac2211c5090c3910860708196880737f49308d8886eb06a40cf8d7484d303440698db8841f35e48cc812e817314fc8e9853a816f49ec1ba8e0c815f003c90680450cd602e405b8d9f1ca6020c0b6802d015e16f48fc40af815e02de05c80450ce219bc1079221016e100c2068471010e108421191432261083e00780450cd6083c13480871886108c6d1802d02d909a610780b9008a02dc134441d80b636447118e0b1cf606a40e6839d0d921e4437a927704290aee3358083008a05b407490d7001e483402d807f08d216f46bd812d0d921e4435d80bb01a236d2134c00f008a368c6d7840d00d2021469a8268841f003c022820f010e108c01683a9216637da107c045057614fc25e853b07aa02e41d186290c66083c86b91d2841f0f54864800f00b636bc6cb8da5081a15fc1d0921f07b2365439d81c9044e)) (q (ReplayFast.packedGroup 6 0x130c02f800f1a1a066405f80c3015e33641fb82212172390a036c0f1003a030400786310c5219ac03680951a320f7c70d840f84ee00bc20d43df9d0a18c4314866b06722cac2ed858b16510256335801d0182025413b802f0c5201b407880c30c62162c1ef440b8cde18047458d530852167204ac01d081618d4314840f00da03c406186710c4218c43358633012a108402390550b16412482783e1062e0e5c01684cd09660524094816f08be0ce4235846d8b7a48ba235ce0b1b22017c919445f9c2a0fec70f44218ce219ac0c984210672117c2de91ed072e2e9222fc66b1b9e354c211c173123110863358e2319c234e46da8173124224640e88926881718a403680f107aa007406086310cd6102c13b802f06ea106e2c59048881749e419c840a881f01b4078801d018618c431481390b160f82205c66b16562c8c2de8d6e8677142c340833a80db03c400e819901821efc2f685e90aea01b46fe805f057a102c6c480ef002207348358214802319ac70d801104e608a416f82db22aa2692205ce7d01860fdc2008e591cfe0e9c26983dc80db00742f487bf018219c4337866b00da1cc4139845705be064c12080f302a6102a036c06d003a17b42ba85e90f7e03c403d8199017e030c00780af073e103c19c841b1af234047008db300ba03bc023845d01b202ec35b87a30d9e05640b7927d05b601d220ec5610a6d106e0e6805f0bda15d43df80c30ce219bc079821508a21bcc1d380530f3a1bec133827924fa0f7484983ce881f01ec0cc80bf0186003c6828e1d1b6a37bc023845d01b2017c0458692873f19c4337845703260e7c70e8db51a7210a40b9891c873f0ce4079406d803a17a43df80bf0186030433581b7073e487c398827304ee0b6c00c807500f6003c6808ced1a4a347467d80c719fe017c15e8467085201b21cfc01d036e1efc07883d500f602bc1cf841b1c0e0734207441b8a160e5c120440f80be06dc2f685750f7e06648d98dcd04d23a221cfc6710aba38746da92831c42151c5b842c58ce21574007866b20a2349468e8cfb0a8e2f02079c66b16562c8c2088b2081e301ec00e819922ca473486483a301e639246f98e531c8a130c1d0857f01e235fc07782c50b7a38440a8921f1bae00fc009868d0f461adc39a80bb22ae032c8b642c58c5237cc8e68e531c8a15fc3188593171d03c66f991cd1ca639142bf86290c62164c338812b0d4e36f428580f10b7a38440a8873102e6064c4b440f38c5200748e686310b26030433580f3239a18a431885930ce20e7c16287310326100c81e8579080719ac5948b7502a624921cfc6290c62164c338866b1c1639ec2bd8b2916ea48b40a9873103262492079ce8523162ca45c7833906de175470d8b3b01e62e42162c66b058a02e619c8e5c812b003c6828339080501b601f9174803b0074042866b04ee0084007806d081e33da036c66b003a021413b8021001e01b42078d0c80db02e4335801d010a09dc010873104b601b41ea8d3507b213dc04a839f1d09025633786010ce2115c04a8417882e073e2ed918c812b3a2c0e78d6f0129105e5ba8b8f08222d32036c07b034a01b2198c337066219f430e406d817243248b2866b003a021413b802104e609e4398921f07b201b4207c0e30189102e335891906de246a1ecc0e701890dd60078d2902ab1a0469240b9803a19ac0428277004247242f4409588522d1a036c00f1a32003c6808d1d19fe33b415e803f0852033c019d1730129007631886290cd600cc00e839d034a068c0d38e491be638447298d7f22a216f42c98e4501e215fc0aa8bce803b02e46cf81a9003a01b46b940b9834a068c0d38d7f00db45448e64033815e44b400780b900da0e741ba83d9006634347248df31ca635fc07185bd081510360078d0d07aa01a494280750092011c8b78d2b12d5102e077805f001e34341ea80690cd62cac5bb8153250a249c29f916f097a04dc36487910dea4364045c22100e900ce057866b067200cc6fe8d891d0a017c0e680ef16561a042ed8e83042a14fc37b84bd0eda1b2c09b4033815e0ce420180e3067219ac40c881d16462cac209850b066616f420a80ef1c163a4c0e6853f097a39a409b86c90d8e1e443ce86950dfa1b44009826702b200cc045827902de028c6a943d986ea01b431486310b260f647248df31c8a394c2bf85bd171d0f66314806d0c62164c1ba839d0cd60ce41ec837500da0e7419c86290c62164c3358b2b165216f4705857b1cf5100e007866b1cba34a21bac06d073a02e4057800f1a0a384470d8def1af6388c03180e300be03bc234923d0a7e12f473481370d921e4437a8db5019634e4023807520aa0884168cdd303920832162ce2319c218c4314866b1c32164c1628b2916ea2e3c0e8c337066214340d6c67d0e1d01b600786710cde1efc03681331b4a33dc6d3806301c6031404081d103590aee33f832f066a108a036c7bf0ce20aec8e6806907aa0b4429d806d0a7d0b463df86710cde0b4407180c50102115c1ba8e49250a392c43c8d3c86eb19ac19c881c85a3003c3358d0d20a2411a15dc7bf001e19c43378d051c36018c07180c5010220fc41681d188ae104441140b9817207441ce82d122a20f5415d80e300ca0dd47249285114a394a1bad15107aa0e741ba839f0672038c032866b0b7a) (q (ReplayFast.packedGroup 6 0x1b409b837504ce0e7c06e804704da069403d80d700be489c23480bb0d6a1e8438586e302ba0e34031808b00ea08840e292570a8217bc247408b88d2017c03181a500f63a242fa808b0d6509b60ae8e92826f0e643388193026e099e0ae8dcc826f19ac1c6813702ba339c6a8823b82e6250449681d1128d04de7498d530a1605cc4a040eda44e069400786711a1237c46dc80ed1c7e018c02f815d1c7a08ec02380dd0a7614fc25e84fd0ac2099c13691511afa01d4077822121f604da136c6290c6638bc26d857f22ba459c1314267810a19ac0e381c904ea0a5c6ea426380be085211dc05f034a01ec69d80cb01761ae43ce87370a7e12f47348d7d22a2456a0d6c0850cde19ac87f8272818700741cc806d041e08d403181ad0102030a0d6c01d00da0e6410786710cde19ac1548193035a098c06d801d0732489c29d853f0a8211aa0d6c66f055219ac7118ce11b6a34e41c68173128223c449689470a1a0d6419b81ac846b003c3358d291a0a33ec2de833923a1036e00e806d0732103c11d8421046a489c06d833b1c0d083e335820f244648ba036c01d00da0214335827703aa071c0108019246202fc2f68267036e04c4136825100e909b60078d0119f6305c8d5805f071a48e2098c575038e00bc0109227034a18c43148df11afa017c07782150b1e1bdc1ee876d097a1b2c0984267805e008431886290376163c09c83dc81870374062406d803a01b46fe8e1b039a017c7198dc5071a035c117923880db01b42f485ef0bda15d405f80c3003a489c0d2807b0cd60e642ee81b70482108c33183390cf6011c03a82210cfa099c6d987991af20e3492b805d174a1c4c20990e084cf0ce40d2807b00be07348b086f70de61db43ce86bd0df609b4133841304f202ec4bd80d702de48cc6ba467da44e06946f88d7d00be45648b0467b801e19ac6848cfb071a2c7a211c01d073217b41208575244e069403d86710cde19ac15481930cc60ce4211867b04c736cc1318d368cf7017c33d822f22c119ee0e6805f0dee1bcc3b6879d0d7a1bec1368267082609f48de80ba884719ac6dc84231a75198e9138e0d1bde36d402f838d01ae179e117906c8b3b19bc154800f1a0a167468445dd803a19bc304823b84760e7a207c01d073237bc11d809480db0074335806d1c66103c70d45938cd62e843388e830a5e14ac5cf86f1174515f670d8e330cde19ac348406d803a489c0d2807b0cd60e640368def1be236cc19c838d01ae21245d28ba10826142c05d8e0704bf1ad429d87a10a8246c2036c01d073201b491381a500f6017c11d853b0a7e15042aa84bd08d603842be8339039a164c2ee804704be179c6e583890cd62e942088b9b08920fec6e045e780c6017c335838d01ae2e942088413173612042f280750aea088466c45dd8aaa003c3358cfb1a42305c1c68ba5174210442098b9b1cd2112467a8d1122a20f9c68a4593803a01b402f823b244e0e6429f853b0a8211ac2be83390aaa36e471c825f071619ac5d28411173611241fd8e2a8afb14ec2aa85410732489c3358e0d1b6a387c1c680d704be15f45d2841108262e6c92084491c320f9c70a457d834a01ec0a981c30dd21e4435d80bb08264792235c4bd00be069403d86710cde19ac15481930afa0ce40e6859308d61774698827d019a28e413384130d9917762ce833908d619c40c9866b071a035c1d28ba5125a09f42098d2b1cd204f4696459d801e19ac67d826319d9164e19c866b1b7234ec0b9838b125915f60d2807b1c1a34e46da8173019a0e340e1894712821ba420991fa8477017c00e8399244e069403d866b084208ec19c845f04be142c6e6838d01ae2e9420984d581761aec3c8872f23dd117e0ae8e3c84770224238823b04bd1086338866f0cd60aa40c984210672117c235850b1b9a098c6a8446b8cd62e8451a838d04fa34c222fc66b1b7234ec71e81730a1624d2210ce0d1a7236d47108173071a142c4a04235801e19ac6828d0919f6414419c823480db0074335806d1bde37c4207c339072a0e2458f439f9c0e0576285825e80db007403692270ce20e641cf80db01e314ec5e8853e81b7037402f81a500f6025419c81cd01b61adc3d186cf0df2099c13c897b01e205bc0ae815901de432a06dc0db1c6a371c74480d7246d036e22e80bb01b6457a078c0dd22f10256338855d1c1a36d47108e1d071a142c2a38bfa80db489c0d2807b001e340468e8d051a12017c06d845d01761aec3c8872f034a003c67d838d23dd0076335801d018202fc0cc806d1b3e36946cb807f00be0af404a839d1b5e487c398827304ee11a46ca8d2f04f2006401f80f10066032c6c940f1801e33dc21284291b4e413416d848c812b365c15e805f1b4a01fc0cc80c10cd61efc2f68da70aea117404a921f0e6209dc6ca8d2f038e08a422f40959b4a1efc6d3845d0bda15d46cb8199012a03646c94095857a017c119914680db0074060800f0c6218a433580f100da343404a8421081e384222fc0cf19b1108603680951ca637cc72486310c5216f42c58579171d106e7258e490ce219bc69e8457032610a40b9894c87bf006403a409580da39243df8e4b08ba00742f485ed0aea37cc03d80c10ce219bc3358dbd02b6025412d921f0e6209cc0a88dd708ae064c16d842902e608a446f40959be6) (ReplayFast.packedGroup 6 0x19bc15386290cca0884896863121921624108815d01ba25ec33881910c5218cc884814309b610720aec66f0ce2115c20589fb039d03c600e800707320114910806d026e0ce40dd809500ce01d433880bf01e104de33786050cd638347118ce11b6a38741c685f5183230040e88ba6812b025419d83391c7a37341c6815c80db00740038399008a069491080b7225a019c337926b00da03942f485ef026e069c19c81bb209608841258241054e0844117815f039f073c11a8db9019a34c211ac0d7019634ea117c4650826477a108c66b00c2212489a8e2e82bf039433886290c6602044bd80a703224424240814302bd073e05d86b50f421ab40e78db91baa34ec0b9803f050202420e7d18f21a506ee338866f0cd60124023916f009a34ac22c89351272104449741a79c1a36d49278e1901ae018405d86b50f421c2c92b8221047244f46e941378bd217bc072926b034a0e6491080b7225a019c2108089010203140dd82410a1608446e68e7724da0e3406b806105a609e48bc406d800e45c2022d221001e19ac6828d0919f6167419c8235071a49ac5d28ba122e234542088b9b08920fa46884007803a019c00786310c5201b400380451a1a09340d380451c9200749108e11000e394c2de800f1a1a038c1268dbd00ce441c20d4045800e01b400e8067001e18c431480451a32093409b81a7834e162410d8019209904de022800f1a320074003813682bf136c29b4159a1e6373a022c01d00da001c022824d00ce05640d380e3049a057a0d3c0e30ce219bc03a80150036011c0268d3507ba116429a848a82bf019c31886290b120f7c10d4159803a001c02281378cde1804071824d072e0bc2022c00f1a52003c9108d05072e036a003c01d0f7e49ac022801d24d61efc0038e7d07da39aa003c01d00da17a493587bf244244b409b824d01c60e5c175825f0672069c003815904ce371a0acc7bf01c609340339107045d001e19c82b904f2073c0d280bb0d6e1e8c36786f904d6485c00680070396057c208803304ca0564133c3ed1b8509966f2829d1a95069e935866b00ba01843e18d87036e44c20acc3390572073c0d285ef034e02ec35a86b70f421e8c3a586cf0df209ac90b800d02be056420881bd08fd097e91082671c3908be06c80cb1a95073e232845d1cdd069e15c81a509a904de0078d1d07da3452036c01d244244b4033800f034e01b46868e491c2236f4728824d01c6119c28581371ca636a42de88ab081a391472b873f0f461adc05d80cb220e34f209bce5108ce003c6868dbd24421efc9358e4b02b63914132854700c202ec35d87910ed614cc26284bf1afe0504726406d803a48840368e831c360ce4925800f1a323a0c6e286710c5219ac31987bf24d6157473e8547178214bc5dd84d702821372036c01d244201b41cb81371b9a388419c838b02b904de92283390d0205741c58dce80db069c00e9221225a1884314866b0f7e01b4071926b026e073c117824d072e0bac13c866504da097c06c8db51b9a0ce42858bc917420c944df426d8cd6371c7448e1d0a160ce41c58ba084bf02ec35b87a30df21b3c12f83ed1ced097e285825f04cf0fb470c425f8672485c006815e845f0ae41b98e211c3a142c13241cf88ca4a3a09bc6710aba19ac0308e191cee39bc6e183390a8e215a036c00f1a0a0ce4162401d80da365c02f8da500fe00746cf92271b3a04cc3358d93033e0e3406b8137073a36bc042846901761ad43d0870b045e435492b82790ba609d40e38cd8826f035c6cf838d1b2e017c2f341318aea451a036c06d1be6007471382b100be01ec6de819b01ae04c472991e101761ad43d086e30e16073c1c8822b05aa17bc2fa8e4b026e414a0e7ce491ca2142c7298e270c6218a433786030b1617cc23041319c4e36f46f98391045604c40e684c3176104c606b805f247103ce1b780f281b719ac19c846c818719ac70e8d4b067209f41c48a2e8173073c5c8408b8a1a1872036c06d003a489c0d2807b0cd60e6406180c1011637f47198e851b8a017c1c680d723ce2c7c19c85df0baa386c92a82d28117030c060801d073201b4335808b0a4e06dc05c827304ee06b414b80db19ba36e46e7838904bd036e13c8241244e069403d80db071a035c8f38413026209b46bc805d04cd09b68f3805f04cf175416941319c1637b402f822321a9036e120850d0cd6338c71f825f070e47b4821836f164202842ed8131080502e61cc92270cd6083c06d8db50172373a06dc2410a1a069403d866b071a035c8f384130666017405d86bb0f221cbc06d85bd0b7633847348b1f0caa492206dc1a523de388a045c01d01b6022c22f415d8cd62e845d2850b01db16f474940c3803a0e640369227034a01ec00780c31a3237f47198e851b8a017c1c680d724963a0c07680890a7604dc37487910d761c4405d91b70bb2088492b40ed9c66371406b807b0ce2351c0c98173128e14ec2ef85412215030e00e839900da030c076808b02ba0e246e78cdd04bf19ac12091e70a1a16ec1988b1e82bb489c0d2807b071a035c0ae8e0b233e14ec09b86e90f221aec05d805d22ca45446bc415d81ae0e340d2807b00be0574234825f0175057602f80d7071a069403d853b0a7e12f409b86e70dd21e743c886c70d7602ec2328bac826f15040e2408b803a)))) (q (q (ReplayFast.packedGroup 6 0x3b4041866b02da03a407b812d1b6636c46ad81c90086083400992050ded04b6335808302da03dc882816f0352489c86b80db01e6035c1c6910c81e7036c6f88d631baa072487d804481db435c6ba8d7d1aee067c06b838d21aa09e413d90df1af5031e03f8221029e042c86b800f1a1a342467a82b300ba06a41cc8c1719f602e41c690df04f24354209815681874884030886d1b0e49ac19940b980fe435c0078d09182e33d467d805d03520e3405c8cf101d6030c0d98d2508ce448a061c00f21ae33d402e807f220a05bc0df86e70dd21e743c886c70d7604bc05d84bd08ce14fc69240b9801e34146848cd50cde19ac8a780f719da0aa4859827d23d229040d98a2f0b7e0aec692404581d604b2008c007029e004405c822123c6093402240b9802248840338007029e19bc1cb816905f242f410c82ab008a006406f8074808b0044910800f1a32341402285bd1a5102be0768e20812b010c009401f805a005c1e74011800e435c06d814f05f2003c00891eb1a1a39246f98dbd033a01fc04a8221049e375c0e480af04b6437c0a882db0196007c1d18e5323c215e466c40af80fe37cc0578e1121b216f437b8e530eda1efc35e8e4b02b61cb204ac00f1a1a36f486b8629010619c4310866b0c6602543988277005642cc0b581b3032e39441cb81431c9a199c2ad84d9205215145c2409580fe36f40a791eb033a37cc86b80db05f202bc70885bd1ca61efc725815b08ba02ec35c879d0d8e1bcc063812c8023001c0a7862905f2020c33886310cd6030c0718011034e0e5c2c5809521be1cc413b82db005642cc0b581b3032e02e40a1855b091d02e6338866f08ae056405c40958c42001c86b86350c52030c0d386650c6200442c5824f062e0e5c11083a3012a03cc0e88149026a37f46e28e851bc235ac1c5830f0af22b0a09ad0d701b6053c17c86710c4218cc1998159035206ec24081c7032e112425c8507097a04d436487910dea436416841d18c4218a4332814f05f2435c338863301ee42cc0d9814309b2156c93c820f0b7a37140e88e7e841f188431486651b9e3a3c0e8c38b039f198481340f38c6218a4061858b049e08840a782f901e602e605c8e8481e7038c07990d7029e0be4338833302b206ec0e3819701420bba0e3c1a921ae036c88291a903661b243c892790dea4362079c66f229e0aac17740958746001c0a790d705f219bc04a82ab229e03cc8dd8dc51bc236246b5838b01d644aa0d3c00701860574071815f80c601d20aec049010619c433592008173175405c415982ba0902079c0db00fe0ccc0e781a902be16f46b8815901d603ca0afc1a91bde36d47118e1d1ba603642bc82290d2503ce06d807f0666073c8914011800e030c3df80110442093c00f82db21be02561cb8007029e0be433580af012a37140aa8e1a812b090486b80db029e0be4338866f00fe104c208809502be06a40798457229e06ec86c86f70eda069a0ddc1a91b6635746e89225071644aa0d3c6bd0d9602ec09680eb1ab603646b6415f8cd635d40aac38b163e098450d40958c4218a433280db1bde36d48dc8e1d1ba603641c581c919b22d042cb8b3880231efc003814f05f2020c338866f012a096c39884570bd20e5c120815d002237f204ac0070186038c031866f02aa0e5c04a82ea82bb1044079c0f3165d055600380c3026f012c82a40db80ba017c6bc40c780be003490482148187053c17c8083001e19ac6808d1919f60af40cf801d1a5216f46828277005642cc0d98154803b01fc02f800f0cd61efc68e80c708ba02ec35c879d0de6482410a81c7039a09dc6824007803a48840038da5073a49ac6d18465018636749358da300c2367c9108d990572003c67b912d1b26067c06b838d01b60884125872321a9036e6cf8d931b3a0e341cc8067217a36749108d990cde3654153827b0472263a061c007003a48841ce926b1b461efc1f68da6812b441c155406d805e0f42022d26b001e34543df83ed1a39001e00e9221225a019c007866f000e01146868e491c4e38440368e530b7a025407280c300ea0124025804722de0a9c8c78d2b11fd030e72992211c22389c0078d0d0cde092c3018dd7054e17cc13d8a86812b0114724801d24423844896800700da394c2de8dbd1c4e0e6433786051c9617d41c88c1880db389c6de80d70336003c6869221016e49ac1098e4500c245c42f485ef07d2390c026904d0442092c11f4045800e0e6400e9221001e19bc33580451a3238cc6e28e1b0afa0e3419c8ba50b2601b474285d50c062e9a036c0472442019c337926b22e217a40af904b04960a9a022c0070732007491080670cde19ac022806d012a03940618339037601d412582a7041e036c6e78ded04f60e92078c1d30409030e07281a50732488405b912d00ce19bc7068e231b6a11a406b838d0186011c03a82210496180c2f98871047d030e6da8ce10ce219ac0c9823b1a710256036801d000e0e6402281a5244202dc3378095026e0ce40dd80f104960a9c0ae81cf018603740d341cf88ba11a474541a78ce219bc04080a712f611440c883a702360f3a061c01d2442001c1cc806d026e0ce4338866f0cd6115c061885110ba104442540c38cde0074910800707320114078824b054e08840368137034a02dc89681cf041e17dc061415d8c42) (ReplayFast.packedGroup 6 0x1a8419e43a5874e418210ec3a504390f7e28f813a87bb0e9c1e543ad8c9219e21d5c1b901890e9637a823f064d0e8e833820c873f087487c80ee873b44a4077437581ba057a1b9c0e10892029a1a8c3a7079d0d3e1d683ab0c790a8e1518678869b01bc3f780ee86771ecc3414339806a02ea19bc2730a95010e00d8042806701e401943358a4e1ce2022c19d00890cce03483d8866301e4732400f801e4142037c05b00dd0836321857280bf017c106409180f20242197c07f083104be02e812e812701e404943138c8e0c4a18ec645095d0c6e32284ac8633191425543178c8a12a217cc35f20490bc63cf879a85a71e7c3ad42d18f3e1df2162c7a90db10aee3ce871e84fb1ccc395427b8e661c6a13bc7330e1109d639986e084e71ddc3ba42718eee1d9a136c7770eb909ae3bb875484d31ddc3a442678eee1b7a132c7970f15097e3cb8746849f1e5c3bf42418f6a1e1211fc7910e4108ee3c886e8846b1e8c376422f8f6219b2115c7af0cd9087e3d6866c8177034402d80ba843b017c67440ef81de017488b421b8a4242520efc65b03bd02ae04080aa814f020405342198c9a0c6a10ac0670431084e033821e8423019c10d420f80ce0872105c08504ed07460428270839b021413a41c78cd60d3a09dc64b09690196032813a814b020405240a38102028a054c081015106ee32584ba835b192c25b41a78c9612ca0b6c64b097105ae326831882d3193418e41678cd60d420b2c66b06990576041816682b7020c0b24159810605aa0abc06907c10046204801082ab003c8d141518cb2422a09ac64d20d104ce1d790608263003c68e412d801e3462085c00f1a2903ce0078d1081db003c68440e9801e341206dc00f1a01031e0078cfe8187003c68640bba34e01ba05bc7970e0902be2e682a6812b0acc06b838d059d01d638686f8808700bc104401d80d20f8a009c22d2325004600391db000e19c4335837b00221cc487b819305be17a400084f7002602540994013800e19ac1bd801121ee0b7c2f484f700020074003866b07020dec00890f705be17a400080c123e2006416b87310372003c82880c709ee105a008c01116ee004409980070cd60e040da80db0372066400786710c4218a482890cb0a16381c71082b722322cac36481530f22249c37a8191023243640a18a9f0cce0c8c5cb4011800e19ac1c081b9036a0664060837b218a430c0088013008e010c057839d0bd20b9403a4043800e19ac1bd86310c52010c003866b070203040cc80110026011c3ca40af81b6066403f84130a1637347038e21015e0adc0e687bf0bda3a242ba82688027001c3358381036a036c0dc81990026365c6c98dad1b320e7469782b7228217b406582330261004e3388007032619ac1bd86310c5202dc009804385ca17a402140138ce2001c0c980b70cd60e040608199036a00440dc837b002616f410587bf0bd2157416f80bb126a098447b40bb8c5218cc69580c30176050c26c4013802636d2061cdcd02e6354205dcbb904c229a405cc52d14bd02de003866b070206e4338866f0822142c6e680af1aa21efc0b984571239025604a80b702a643a44c340b78cd62f4a04ac4610bae32a2021c58b000200762ea8460802737bc69c817304662392008c00f1a02341415b85bd003a34a2003c00f0cde19ac003814f00220e5417c80131a323924719806307122c7c04a92211c36098402182a9054e011c06e90dc812b004c6e28013002238cc8ea8dfd072a001c86b8d891c920e243358b1f103e06a402e82b30482053c17c80d7012a386c86f8279226e14c42ef8e831d0a06cc9184095a1b2098488f40438cd6286c1b78a18802701fc003814f05f200441ca80950172088400991eb1b7a389c02e819d008637cc910824b016e38446eb85bd04f6394c109913680870e440a791eb033a017403f82f90cd60ac459a8b1f082644dc13c826121be3842009c0b90442001c008809500fe053c17c83950cde090420984110026488412580b7054e030c07480431b6236d41c4827b1435010e0d4805d016e053c17c83950086453c05d40e98cd636e40aa8e0c817706a402e80ba818701fc86b8d751afa03b41c680c28027001c0a790d705f200441ca8241082602e4110809500fe020c33580db244e056400981e501d206640d980f3021604b409a8741017504d60cc8db31ab6494c075906a817719ac06b838d21aa02ec58f86b904c21e746af86c7008904b60318629000e435c00883950ce219bc319914f035a11640a181d109b244748e6410b848219ac6718db9222638f41c585bf0a122c7c19783350cfe1872079d0d71aea35f406b920281d3053c17c815902ba020c33886210c6a19ac882816d005603dc0cb83190142082205cc00700220254003815d00c602e405f8074818f19c4337904d08ad02e6003815d00c6020c338866b220a05b407b90b5032d02561ca8083001e343468480c705660e2405c89a50d1e08ac68040138732435c06d80c700fe08840a7810b244e09042098415082203b40d48013017e03a46dc8db31b62439c92986f70eda1af434c80bb019a49d4075809481d306a491390d701b6010c8a780f301ae0e3405d90d50d6a09e43d0897b0dc605bc0df4043846a06b4021838d231e4352021cd3b1baa3834140803f0065004e86b80db244e)) (q (ReplayFast.packedGroup 6 0x109c482836714060e6c16f82d7156616844cb44278a5a0e5c1b486bf0f6e1ef43a7876104e6109a379c62f0da205ac37a86591652187c31486790de6280c1b38905072e1b040c846f58da218bc0b58b1f06ba2a321c7c38f0dd9109e290852315522a9c2138aac8de7172c55985951561109e24984e1062e40ac213854a8da31bcc37a8a8d0dea1b441ae8b1e8da31bd437986d1020a196c380811b072e0e6c1c081b90db21c0c16f87050e121bf4385caaf06c628da384ca3306c62aaa382caa906c628c2381c59f177e2ed437e8bca8e031bd4082865b0e020d9449986ef126e1bf437f89308e031bd437981050cb62aac37f8aa90dfa1bbc55746f58dea1bfe28186688df7103c2b046f58de60d5c1ad89030da21bcc37a835906ae041432d839707360da41c081b90db21bfc16f82d70df62a4c36f8a948dff283450486df140d1bee58385a1133d1bd61ab8355151d1bce36881050cb618bc366812118821bcc37a835506b60d6447881fb11ba166c4a246f58dea24641b086ef17451bd637a891906c22e7c24984e10df21d343ab86f78a5a1e9a37ac93106c22e72379c62f1882048436881050cb61bcc1b3835b0dea1bdc37d8a330dfb20f436f46fb8cb61b44090862f18821bcc1b3835b0dea1bdc0fd8105107a1b7c4de859b17791be624984e106311bde51881fb1376166c5d946f58da218bc62086f306b60d9c37a86ef146d1bd60fd839b05be1bbc4e085a117951bce3178c4102421b3436881050cb60e5c1cd83690dde1bcc1ac86f50dee23e40fd82df11ce16844bb46f786d21b7c48f46f591ea07ec16f88e30b422582379c93312621b7c49b46ef8a0a19a236fc4930dbd1b8624984e10a5a427c18c46d18cb218bc368835b0dc21b3449246ed89c21ba629686bf0dcb1534371c2730f791b861ab8a9c8dbf138435f83190ea21ee236cc5050da714742ad46d18cb22ca2367c39707360b7416b8381036206d40c78145013a057a366c11902d51b0e290859c8d7b18bc35bc12102d51ad6317816a8d63146433c46a38a32069a331c0f702b516fe2ea86848afb0b143b8453381ee05721e9c3d3114e198c46885330a0a22ea299c4df0cc6234403d807f0a5618143b187610ea20b4c3b8854b0a0613fc4468899092a41dc32a83e5098d12ee132866c89631e34134857c88630d5435143af875e418a1e9c07b00fe01e421888bb07a614cc446851f11021ad445343d387a6198c46886b70d6110c63e280770d7a10c43fc84bb06be21ac2b0855b0736103c1cb443191861af433188d10c9201fc03c84b10cf217342e58881119e23341df843089771af41e9866311a2230c32184bb111a0f0436144bb80f201f40d3863b0b7e1d9405b86d109760a3235ec5190a662232358c88d034e18b484544b18cc642bc46843d38d9a1adc44686b109620f4c3fc85cd0cc6234432490af0cf11ade453807b00fe1adc25c43d38d6204141dd86cd07a6223435e880f06c61914364831b092a229a35ec6b10d9a0f4c44686bd06ce04643e846c38d921b0a35ec3bb0cc6234436784e30d791b3e35881050a1b1914364831c87a7015c1dd81050f8a01dc1e283d311861b3c407811500620bf428686d180f201f414681e51881143628687008d9f01e403e81ef051a1c0c38a82d106261864106443188ee10c2366c881077601fc03c84350e861436120850c8d97015c1e643d386ce0d8c3e88125101d0f261e4801b07a510c6218866709a91b1e07080a68d73014c21f83a907951ac6358888d00f601fc35c86c68d9309ac11546b98d62223435bc6b70ec61d4433186c311a114ce33188d10d7222ec299851b0ec622043a883bd0d851ae603d807f0d721b1e25c88a68d8741dc35ec8990d77196c84546b9914e1d8c3a884ed092a0c5c35bc3c111851ac603d807f00f2229c358851f0a32220445d86b588ea18143b286b384be10ca358c13b0c5a198c84588d08d5f097c21a46ad85f60d4a28bc52f0a2d1a9e3a783168d470dbc1a0469985f6086234ac2fb02d51a4e2e886828b8b429412085c48d2312640d6468fa0720a32346c21f0d1709942e3467f893204ea33ec2410e0119ee32686788cdb17542e2466784821d0a332c74f0a5a1dc42a546638b5a230a302c52b0a2516fe03d807f092216fa2fbc4b90beb12542f9c7630bcf1d4418c45df85ca0e6a2eec241214917662778319020a065a2e9c61f0cf116fe28a88a68b77049410c459d823604ea145c2cb0515165e08481828b2709dc146457d80fe01e423b84328a6701ec03f85190a6515ce16f839a8a67229c25c888c8a630bec0b2434385ea0d0a286c8cd09aa230a27bc07f00f211e226ac07f00fa12fa23cc4790865130e03d807906c206060de8180897f159c2e344bb83de203a25cc4950a29100e0df8403012112de90590ed0752416225ad1290d5912ce3268206895f14740cb44ad9eae15fc7a744ab89563af40648f20895703440658e9c8953011c052447f8b9a1162236c09108060702235c38d033e02ea230c065099e053222fc203040a0bf40b544238a3e42aa210c5210cf10ec61d983b10c79107628d8450883743e4875441981d643aa1cfc233073d105e2ff8678882b172c155441386ee0312207c1b907b1103607a8064881707040498403a3121b921f1c04b02bd0d3e1a783ce87c3) (q (ReplayFast.packedGroup 6 0x3d400b802d079e19fc1e648a383a6084244ec6390b1d11ae01b846a91330bec0e3488d849242fa206c40d029922061e1870a90fb0d941b38a16902f205c46587d3110e04241e18d6690f3146409d48718b52167c2d98cc68fcb1f94837486b86a60a4483a47e587ea1f9242ec1090dbd07262db85b313e9024601a809080bf072415e805e89530374254485983aa081242bc56d006121561a9838081230324048806e8207040c858485381a201ba3f7c51d0fdd214602980a29097006c83048498a46065a420c51f02d920fe312861f09b920c61f28f00905b125418b481d807a2072414d0a10aa520962ab86788807032c201482380f201fc796482187fe101480442bf87fe395215bc2bf056e3fd2049c17b0196024a40ec17b08151f8e3f18ee707ee3bd23f1c3ed0fc5206631d880f8c5e1372402c3f107f63b9a3fcc3ff080e402a3f9c2b722ed1fbe2e586788fcf004409647e5880a101c80c47e387d23baa2c8c64d208916362c8862b0b1919fe28f867e8fbf1734050845a8fb319548c247d189260c5a097c26321f204ba3e5c7cb1fce15dc7f447cb8af615e480f43378d0e0cdc3de42eb85220baa3d3c4930f4e152c3ab876e8f8b12cc15547c3887e0ea420f42d5833e0e2c88641dd83ba0852121c38904860b5220cc1a908311f061db863c8f6b0a4c0edc1db03a11ec632690568f5f120c2ae47ad81ee42c23d4c4fd0ab11e9610f82650b811e8e13287648f4319ac33c479f89360f323cec51d0ab91e6629587990c2e184c2e090e50d051e6e2f580008f3314ac37a8784894b185c252820c8f2f19dc0c98191009e029a3c8c2690f0110de10f825f086d1e16295850e8eeb173405082a88d93014c05545af8102021416b81fb05490f2e1e5881c8a7311d42a543cb8b5e211c3c2882d0102020c3c887cb0eea1e443e588310fc60d640408083104a191484688290796065408286c90df10f2e41888290a52030429c8825017a00a400a85231046122c1e58475077a404a3c8c153211a20c43f183590182020c29c8829242a14a41388dab04551e162d78847105a13ec39c87cb0f0a1f8a3c5c505211513ee27d86ba8f0b054c0608085010620a429f852f1f56098441f477f84d60c5a3bec41120551dde29184568eeb14840c9476d8ba21a122d7c0c1106e16bc2d387d910820b941c083948ed70f0418b4717849e1c5a3b3c081010a0b7c399475d820a06523adc51909ea19fa3aac22f04ea060a3a5c0c1010e0e0400347478822143a3a0c49506311cee20885c68e6b00d40374107820e009406080650e6a13fc42347358182009403281070e691cce2e582a8820f041c1b48397103a1ccc083473784ca170a399c36f10411c963d9868483c70d640f14107820e0304233c381072d10ae10f869f0bf10de62d785a70fbd0dae0fd82aa820f207439987cb0e6e0d6c320822b045e09f4083816b05e60cfc0a9882c820f09c4135881d020e03041bc87330f96208439b80810106041409f8121104a10ac28d882d1046054c24a84b906d63c42215c73b106206f47df436d8102020c0b9c1730e490dae215831a820f1ccc40e8025018201943a084fd0e8e1d2c1bc810701061f2c410883102a606f47c941078e961d1c01280c10e82050409f806509f213f42678733103a021c0408077010620c43e587c1104a20840a981bd06d60db47ac8f0d1f2a3e6c7558325020e119c8a4474b8e661f2c40e8741027e1d543a3835b02a60e5c1b4874a8eab0bcc17a816b10091d2e19f827d0c8208ba3a3c5ad11451d063a0882c82e705cc7b181771e351d06060802500ca1d0433f87330e8e2072392c7251f251d1e3e5882502a613c404080830e8e3d723a4c13707351d1e7cc817b1e311d060608381072e1d0409087368e8320b408286410e6620743e5882510420d6c0a984950456099c138817f0a2206f4293855b10611cfe01280150c9a192c094473d8a561442399c7330c82009406080652126207404080830e72063c0828119104a2014418882d092a0d5c277872c8e77209427788308e730204041851d03251cde410832110091cce01280c10e66019439ac6bb108d1cce0408083027e063a398c2f10f711cbe24a872d8bce1eaa395c6c9062d1c967ad817b1e2105ce0b881731e091c8e0e9824904211c8602980a687c3276c1df89ce83c709841f041e183c2078c31e44e9a05613a429487610ee2153238fc11d02d11c6e38d85430a923f1a38dd0150a8e3f12389c0df0526029a386c6530d091c2e2b3820c8e1301641a74705a4b203140418352859f3e2c2bc8f7e8123486404842af820242c203ac2af059e01d49094703835e03f40324701899a055a37ec1b106920de237dc36904b6059237ac2710f7a1d9413285d50b821bce30886828da3037c05346cf8a4602840cb44278da218bc0b5842706aa0d5c547835906ae0d6c36786f311d91b3e1ad83570d9e240a213c6f5084e1bea37ac6d10dea1bf4317816b084e2aba37ec50502920e5c0da83808df71bd431786d102d60d9437d86cf0dde24da37dc36306ca1f943f3870b11de141428e86d90b430e5c37d839a884f1bd4368842706ca0d8c2d088ef0de70e5c1c080bf036206d40c8818f028a148c02380a68b43109c1b286f50da21b3c48c44278dea19643688b290c5e05ac32d8aab0de6) (ReplayFast.packedGroup 6 0x24be36b908309720c84653475f928e301c5f58bff0c0a1d7c2cb4925957a2b0425c868b8ace1a2c3b248ad915a2c02474c08705be43b401183a911d22494497893188761822497c66b0cf2116c31384850826071a492c66b010e026c22080c50cf20ddc31381c691d30d241cc440d881a052a2e2c5dd11d2171248ec1090df124661e09076920b257c6498c83192204242eb847b1ef523e62ee84b1199923de2ee84b118d123d62ee84b1191922ae1908b3c90bb22ac42e892302121b7c1908bf290bb260442e8c8e91db2d7446288ed124e042436f832117e923b64c4885d192923a62ea8b0e8ddb0d84481417d957e241c55d86df02fa1bb246fc88517d523464c5810918e9233e320864515cd12ee2ee821f097632e2454c8a9119b0d941ae894291970c8465d48c5997e0c8460348bb960224345828abf0c8622b62b383610d1922a645488ab99760c8460248a98c8e177244bc32118d522161908c7290472c342d68b1a903b17744ed832318d520564a5832311b91fee2be85428ff30d941ae89490b5225123fbc36506ba251a3fac3c10e1513de27b8aa506b6241a3f8c7f106ca0d7449f47f192120d8455c47ed95be2b8c3f5c6430bb91fa61b285dc8fbf244c1b08ac48fab04243e2908906391f160de817e8afb04242be4799958216b4564478f85be0e522bec1bd0aa615f40bf4755821206f47b083891ec51d2e636871b18991c860de8c1c8e3711ec80e46c987820832359d20f0d0917762b3868c8a930d5c1b2835d1259150e19089808a2f0c844c444ad8c8a0d940848754894f137c25685430a921c6c2538f6a895b12b480985451f8513de1b08355120912c62ee866c895b129c7bc85451ed111b6065846c88c306dc230446b81962072158c6730f89090e159824280270ac4009443387ea1fe21bac5d50f310d0e24b8516866b04ac19a4093836614ea01ec03d01250cc629187de808b0174022425381920cc2116c07b00fe369403e91391b3108a63358159005a440c87681b1000d089e1ab8342820706cc0814223808e0dd2054c66b0e95000e258880708d622ec1148003119601e403f8f55100e12c423587eb0152088c238843304a61d0a054c07900fa01fc79b85cb00f63c540e890f503aa0d2479480a905ce1f52111c07900fe3d4c1138f4f0b9601f479b8807044641cc794422380d201e403e807f1e6e01ec78a82231eae49640d886811e85089e03c807d00fe3cdc2e581db100e089c79481d50412012c1f78e9c844f0f54411807f00f2088c256858d07a5088e2e5807b00f201fc78a807d1e6e17ec11690f4815313dc11340978ad2171a001c807096208a4465800301c219dc2ae80dd01be11ac3fd87eb084a01fc03c807d0152025c1118ff91fee3ee42a387f50f1e22e2111c46b03b6074487a81d51152088a129c07b00fe01f4841824109aa171c45081c18c2e1452054c07f00fa1b24055801903a23fcc76c83f91fed000e23587fb0fd61094053804f0e4219dc03d807f00060d8c3fb84d50fe21e341388515097212440b687ec800710940538051008e02a40b78647015a000c058807f00f201f41298ff91fa23b6427b8fb900de1aa411d81c10a8e1aca2c9c01b083d13de0f681e90fed11ae3f5807f00f201f427b836308d50d0e03d807d068508a625888070fd601fc03c807d115208a427b846b902a2312114c807096222a4323807900fa232c114846b03ca08bc2c9889688d701f403f8fd100f23cdc32387eb115610943f480ab009e11aa3f4c07f00fa01ec7d380791e6e061c235c30f1ee108a64658807096222ec32388a9115601fc03c81db08d6074487a801903aa088c17380df10463ca41148226844701ec03f807904463c54794822d86921f52111c7eb084a01ec03f80dd0156088c0c38349045911ae4038647096222a445588cb08d601ec03c807f1e2a06cc0e887db804249623eac07f00f23d0c79f8f2107320e3445687e888d71fac129c425014e00640e842239f463e741118253044d08b60b7807f00f201f4235822304a61f6c3ea8885044f1f6c0f787d48447088c763822d1fa9088e11182271db911ae7e78fe51ede3f847da8ecd046e11aa465c8070fd6109490548bb8c8e1fac45488ab084a173a455c5cb118e177426a48a986c613dc44bc7eb00fe01e43fd88a90fed1fee3f5807f00f2172c45488c689ef234c2e587fa8963201c03d807f096222ac29388bb09621fac33b807f00f21d9412f84f7086622f423888970ac1230e28085609177144c45748b186ba0d8c3f448ad83de21a2455c807096222ac45e84b10fd613dc3a1908300f601fc30288ae9157201c33b88970ab5229e1b181ef0519225e25887eb0a02223c453807f00f211dc1de84330e8a1d4483b84fd112d229e26f87eb0c8e01fc03c83c3086a1d1412f82d10ea20c7418b84a50622087a40ac1ef051a229c38347ff80f601fc2488515113512c63ff84b10fd51ace359821e8fd71fac323887f0b9a17243fb88c7118a0d8c2ee87ff80fe01f433647eb80f201f42d488150fd6172446987ff0f1f13540f783630b261e3a3f5c81500f201f43f581ef06c6220c442c28d0cfa135240ac5cb0b9a2212408c2c30735201e03f8079102a204c2e48811100e2034454c4d50f1a229e13483bf0869205640685950b4e0f4c8438814914b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137c29784d7192905e618388230b8a05e45728ae70b4e2b7a0bcd0370aa605e448b85a7121d05e681b8179097619b42ea86510f1a099413887bb0972207434244bb8b4e2bda0bccaff092a19b43c4878d0ea209c425c850f02f214bc18c84bb15e5154e57e8915161e12542b385c70f121e343a882710972143c0bc852f06322bc425dc4df09ad0c1e34586470e961b6c323855309760d944bc897112ee259433686510ace12543c4830705e1154e2a985f511960dd446f49058f120c363a8830d0631237e2d3896691970dd44b745f58c8e0d9408488f90d1a1eac27785e78c2e179a2a9c5f50aa625fa2fac64706ca042447c85dd09de17d4652474b8e9622ee6388c730b4e319a3a5c74b197e22a665b85a719791d2e3a588a9131222b62d3897c9153191c1b281090faa13bc39788858b4e328a3eac7ed19611d2e65787d519a617ce2a8849509de17ca345c8230e961a2c5808b090b4e2c1a345c68b110a169c1ba8af6912f12e40bc8318910b0dd457f468b95fa2c3c345855090472c6c58685a7163120761b48815829e071a3fdd08506351fe627685f58bea15423f6d03f0aa11fa617981c68f8b194c2eb86828e972b6c572837515b91c6e581859916011b6e47b83650db6254a2a9c6470ace17742e383650f1a154c4b645f786c22af2274d0ed005a006c09483a9076e026c2f486490cd6310c12d84090cf2146c21d87c50eaa13a42fb871b196e16a465e471b932e429c32d87e90e96241429687ed0e36260a3f6c109037a3daa3aac6590b1113a627486470ff212ec32385dd11ee12c46528cc512fe14ac2ed81091ef913a645d87ed0c8a13a43aa83610b891fa66648c71195e25ec3eac987021231c23e2d0ed00460e6c16e925906ee0e5a3aac90b06ea245236dc95106ea2562353c5d50bb62c522fbcb1916262bec58285d70a5611ec810457d863e27d22a9c2710aa312543c24543862e131c1f2854a8a2f128431e44e9957a2b145608abf158614ac1e085db202d129e24a817509710d2e57d8b0516361254277878502eb421418b414780b20f3a04dc147013605d421d90ed076e0b6c170802d003604a46218087069645ac0af8144869709bc0e3862f042a472c3004175a1da0ea4149808705b60b84016801b025219ac22d84170c4e057c0e3916b0289026e0a3809b052e24dc876801b0cd615f40168129075223a412d840902ea191c1a584a706ba1774465840904b6191c1ae85dd21da00b400d812909d2255462981bd0a563c947cd81771ed513a6204825b0c8e0d742ee90ed0752310c49181bd02123d9c1f48f64894f096c2fb434b932e23145ae8517037a04241908f6b0a5632c20bac9370cd615f4474834b0812096c47488cf21da24dc016801b025205d4467840904b61b6a1a5cae315f6244c5628b05161a2c6c24a81bd09de182423885530ee20f043534185830a13a204dc409188623a487683b5076e0ea4016801b0252051c335857d055a10f422080870136157412d834b068a45ac25386470aa217dc1ae85dd1196150c44b45f78c8e2ce43f4891a8aa32cf446288850f8a249a253c25b119e129c0ba85f70c7a1d54467890304b60d8449f81bd0bba197457b85ed161614ac2ed8fcc894f2b8c57d89130fbe2b1458284a70a5606f4851434b84b6071c17987d50c8e0d2c3fd835d0bba2df42a88b588ff7191c45488150fe21fea40ac647102a25044a58945092a19442b390810f09205632383650bba2ce21a5cb3d17020d2c5ae47d5919e2a7c0ba86db95361bb42ee4175957a241c5608abf124a14ac2ee817502f23daa0c2c35d0212061436d87510df20c845b744e992d62624274895e8a87150c3e2c109037a3d9c7b283e51ed11d56456890c8bef096c4a145518eaa150a1a5c7550a2d051e876802d003604a41d483b511d219ac621825b0812053c1a5815d017e06bc2a8829305220b6c49b8933104617dc21d841702be187c26e8507028d17de323825b0faa17dc3f8881c8bef1f54323802d003604a412d85f706ba17743e289ed064632ea3e2c35d0f8a150a2fbc8a9094e17dc40a47d5805a006c09488df0fee1f5428b87c511891f564a38c07181e2ffc4e5852b021207b47b647c5894e04240de87d50f8a3d7c2b8892e904710244a48822926743b41db83b50c920eb431e843b0cb224c62f686008ff72fac2ee8be68aa3053c474866b126624d42a88647126e096c204857d12620d742ee860908e2225c3fd8c99197625c425c849509e204242f947fb86ba13b43fd49318afa191c49b825b081222a44988be70fe21772498c4ed0bee1dbe4a585ad128917de3238365021217742fb8bfc8afb24c41d64551926a053c474866b126e43b4016801b02520ea4204860908e210ec1d689970afa315c4ab8c5f18e606f4295860509e61544841876e8afb265c46287f709da15f428b4997928e301c6078beb17fe04244bdc52b07823dda49ac14f11d219ac12d8409126a182421d83ad1293233c4928949129b245c2d6890e92930d842ee8a9a9287233c30f84dd0a0e24fc486890f121213b41e08e5e927f0d842ee8af716022c44576893b837a13a249cc325133d1fb63f887ec924b249455c4935926e43b41d4840915c62bec4898ac5160a12e43b08771126924de24084b6926b06f4498845b08e2416a499c43d0c11) (ReplayFast.packedGroup 6 0x265e12d84be930f042413d870a850b0f0c3c4878d05a209a444082850869260e00c821492f714b4341467d83de19f24bbd0870bd90e56172839492db13cc52b454384e609b41358655092614b42a1472b8c8a1caa4b3c64512cb087c12787f48cfb159c38583bb08b6180430480890ba20b0c2e0867d051d25464a885c0896312c4189495f821224ec4ac495b971a15a48438b8692b30f0418e84ed0c02120453d4957a0f60e6a4a9c93b12a52556240855892a7176c58b4791886a1e4410649518ba218024a4c051015524fe1e1864504561eac2ee826905a210d414088808beb04241b2864520e210242fa893f169d1f0620f83b50f8117d63228a5314fe2a241e1822b04d60c7418d84df0922124c2fa8a64927f023c49f494783de249e189861b124d15a62b485db0b8125061d6887c927f08ac13483bd08691db63db876d0c0124ee32487a0926b0b44440493383de2202493c4f10631249650983670c8a284c5868ad50786023c11582690869247e02880a4921b2d84394c72915251c5e38b831284f71e043c1827b04d623b6476831292170c8449549058646272247bc2a7055201448f980a491db186c18d48cd8ba24242462c5db0f49217612c84a90559203e65a84e119111d7e16d86088ddb124c39644e588ea20a2220c52d2145075e1908b6083030c7c4f7417d812e24a40be844105520aac16d818106fe06c487681d7066106060b2830111ee081a0bec17d090215720bec66b075a025c4948c430812241487683b502fa1fc454986ed16ae191c27281808ddb1bb40d881b5101e0d4a376c16502ce18bc0d784dc89cb2d5448f8b6112762d4a0c0cbe3127e14ac1b4822b02ce09c40a7851282fb025c48290ed0752231422d8089076a19ac1d6892918861024322817d03021bb43af84e506d206c40da835305e618bc26e8935119a125442e85670c3a19445c248cd8642327a462c01b005e10f449282a905b60ac23afc66b075a1bb422d808909ca0da40d881b506a618bc26e875e8fbf124c63b475f8c8a08ac85282712062154435f8b6289cb1bb40b3814f09c91bb61ae89331199139632284ad045609c425c8920830b17443d24181812e24a43ef90ed076a19ac1d68929188606041b481b1036a0d4c31784dd11d9060633583ad125243b41d483b5188610240b281670c4e18bc0a781af124a137422d88c501121d7c0c281bd124d05f648290ed076a19ac1d680971252310c204818106d206c40da83530c5e13740be8abf121a2c2457a8aeb06c225020bec17d0dda191411582710aa22a5a0c0d0ed075219ac1d68929081205940b382f30c4e053c4928a9f08b6022454c86451536159c0c0817909ca194424a90810aa10606322822f045609d413884b91216060455e4905812e24141a989438c4e1e824a0c52f230524fe5f18bed0a56460249acbfb120e2fc2499c36512960c344a0492f8a5646120bec645157a2aec295865502fa4612494c66b05be0a9c1548441054643b4313802d06a605940d8815c924b19ac21e841705511e962b387a4923716e42d189f0922b14bc28749078caa14bc8c247f78db62e323efc7f70fbd241646f815c91f314b463b48f7803643b247ac6410c862c4204bc0972199237e01690ec91971f5465f48bb86ba0d5c5d448a986420c8c4e3474b8bb22afa198c01b040d025e04b881d06611ca61908b308db70c8459c433191521d2c0508deb04b6102419887290142148c45d86db06ea169c62e46db84b631a463084bf0f1a09c436d8604917731642d38c528e5302846f583310142102445d8729097e19b42ec8cb8917716cc2d68ca491531d2c0508deb115219ac2918409075a0cc463a8c5b06ea318a454c74b04b619ac29183ad081222a439485c70ace19b466648a98cd6148c1d68ca7110b16a4659474b8e9622142d98c70910b02846f58331081222142ec88a8910b328c2d38cae8e9719ac29188850e960eb463948ad86ba42923a5c4950cd602842918409075a2354198874b197d225e24f8030910b148c1d68cb0861f0c7418b830f0949208e24a874b8aa21d8c3a884ed0e95207601180968e970c6408286ce8e53028429184090f1a09c425c86db829e064a198c523010e1ebc36d40238142148c04390ed00460ea419884850db703140b081928bb3125429185510ec61d442ec468b84e21ef4341434b87820d2a307c51b075917de32e84d6812f025c86645f58cb6135a2f3c3c10635171639484b88aa709ac3c041c18382183430785c70f4614520e0d0a50d1a420c0e044e9805e43b2186c49509de1544186876289cb17dc48544bb835e03f40ae44b18c360c6204dc4950f121e343a88271112d025e274809b188610242f48096860f0d941ae894a82f3245c1b08ac8812f096c183851b0cd640dc33c863f0c4e187c31181790976025c25888f706ca256c2d389548963187c31f855309ca12c427888df092a241433644e586ca0424272868d0bce1eaa2a9c61f0c7e23e41b2896f0baa3a44297896309fa135a04bc25b0aa6025c47b836512b1025e12d892906ca04242ee84e5194a125418c875304ca025c2c48cc489cb137c27284d711e9154e4c5836511f112ee45d9037172a12ec456851b06ca042444284950f561d4418c84df0ab512ee6588989092a0d9408487ab214a1d4484183190a1e)) (q (ReplayFast.packedGroup 6 0x15a24a0c99906be263249fca1506be2b1a49cc703028924de1808303006124c60418081032914568529083242a14545eb841117e924a64dc831f16811f561ae87d4924f42948419032924b10441ba49158c260da42e185110ff3096c3fc49138a5a2fba482cb8506422cda47fd0610b1d1e160dc907c8ad34294841821f04ca14ac3028785029e185c30985c7230a096c2b448f9892e14bc37a850e91d314bc34148cd97062dc42ea866d0c22170412d83690c2e059c0a785149197125c48a46118baa170430886848ebb191c3d5821f0e2a02dc189828d01121d72462c4ff02a122a6082819090470d8c3d9481d8c5a42b2407d01320360fac78047f18b920eb23f6c5cb0f411f561b18a42812f0d8c0f780968f5f14ac47c40238046482a3bfc36312011d561ae836314991cbe02780df01451b2e297852b190d1a4e506835f157d19f60e883528c1f0d941b188fa8be707bc4c845dd829e15a61b481668047008c32585c90a3e1e821dbc40107f60fc480441858a5e320204bc7ab0e2a0b441898097041905f61d486ca812f0eec082816c8047025c5ae8185241617240118deb188619ac043817d075a10ec2b490ed005e0edc30745698cd617241d6843b126105f60be920b0b92008c324874b012e1fc420485690ba2191c3d28b588ad319ac2e487af0c01061690585c90046192434987a082fb025c90585c9004619243a5890902fa281c1b38adf0c86310c20490ed076e15a40c287548ad3025c011920b0b9219243a5890902fa281c1b38adf15c2190c20488c48ab3176c2b490e50e19008e2ac920b0b92008c6f58c43010e17cc876802f076e19f4242843b1286177233ec5c90bda183e30482e505d208542ee862f0b1d17ce2e480230e5d177606281d106ee0592011c5c9004623a44944559812e15640eb8097166115be16d82ac8ab3025c54945518ad243942fa430f8efe1e02184c3bd094d06060c582aa81370d8c1154097812e172490540978136025c335860e8137060404b864901361024184830f0e96482a187c64512ea25ac48985dd11fd0c2604b86490f421a4c90540978136060404b867d061219f43ce85ad12f90c263ce8988812f060404b840906120c3c2a88559197d15462a885ad196d154632885510a5613bc13887610f7a1dc41a5c683119a152a187c34b16190c263228a6f15f6328c6588c9b06c607bc32884ef0be608ac10f826b049e0c2418784a50ade18722acc645061a2a241b187d4812f37ac043920b0d26156404b817d0f42189c1a9816122fd1ea61e1872a8ed713b43b54181830219ac90587a90f5f10ec1d647a992ee18023a5c66b20891a4e291817c8303060433e920b0a3615722fac5db0ca61a0a2ecc4950e55060604d8645188610240c085d90bea1a4c3a587a90aa22e123d4c27104561dd61b18a2c8e971914539896f06c624fc3d28c370ba2176c83c8523195a1e8430f85888d272a0c1b189408beb10242d68b73061a2df22eccaa3241616b43288409121e2bdc58085510a561764138843d0f7a1a4c30045dd86c61fb2186c645061915f61af822a8303060416f920b0ab305f404b87748303026c2ac920b0bba15f44bc8c0b103a1dd416d81808afb10240be809701421dd415582db03ca15f42fa85510ec60b443fa45f598060c7c4f545dd8bba05f404b877505b60c8448245dd881205f404b80a10eea176416d88a8861b0c343f645598812482c0be855915fe208c5844559881205f404b80a10eea0b6c2ac85d912721d2a2accabd064a267204dc5dd013605bc32284090f5e0d942ac865f0bea1ea48529083170215445bb45598f5e0d94084816f081215643d4920a8ab319142ac88cb0be719142f981ef0f561c543a889268ab3156466547af82de19142048afb142624941b387a9214a2c1484185508cfb1204905460f8c1e482a2f9ca6f0be629e22eec16f02fa482a2accca30be632da04dc09b02de482c0be85590f5219f41b281090c8a37ac04384090f5e1eac38a880f0bba1e940f7825b0ba20c4c179860302ca0ddc83d480f881219141b290a50482256a3fcc14f02cd1ebe1b281090c8a10244a887a50ba20d9432287ab0ea2257c21d86008cfb05bc3d4836502121914204867d0f56429438a87510482251c39785d10b82185c18c84ef16f91cbe6f5866b010e1804301843b20f6105c87683770c4e00bc0e881648cfb04242d687ae8ab324dc0b7920b02fa026c1b281090c8a19ac20487f90a3612042ac84df0c1e1cbc3d287ab0ba20b443a8867d12b11cbe322872f194d1fe61b281090c8a102440787a50f5617442ed87510ff207bc1e089868ff3310c204895921da0edc3aa8a770ff229b2407c645188610244a090ed076e1eac8528751048215a44a985d10b82185c18c84df0d76054440749538eaa32843fc8cb492a329ac3fc8a749283191465d87ed194d24de04d85ad0db51ebe53585f314e915f62be8c128f5343b400d851b126e1ebc051409b82de310c335840912aa482c0be87a90ace254c4a0843b013625424a9c64508121e942e8860108761e844a9899f8c3e188c2c449558b5a1ea204dc36714161e3404d827109be267c28d89548f5305bc905817d0f520d9c50747a9a416191420487a8933f282c2a88a0c8f5342948418af7092a15442878b010a5e146c24087a915d9) (ReplayFast.packedGroup 6 0x14ac55986870f6e1ef43bd82730e1619a426f83f70a95158e35f8b6a88d3065484e85a908d2158c1b18a228ac7421c57c859b0bbe26722a8c5230fe1145657d836314dd11a657e836314e10e1e5778ae311521b7a146c28d0baa176c353836315090a3655690e50d1106568468195051a14dc1c38b73213a1ebc5a584690c8e2c3420889251d02008c587446992862e221c3c28d15564274560835f141d0a360ca909d0e7a4234321828d08d20e1c4a18b6b0c864294841869d0f6e14ac32a86bf0bba40ac90a868306d2076c045814f0ba2158c2b281c7171e18bc2c543878a560d741af894712b210442a8902b142209c43b081510f7a1dc426f86bf070e1532234c28d0c86257c5a785670ad22d14045d0a521061a743db86550d7e48543f4808a851b14ac28a828d147e292420885512056291c3b081510ee2137c29c428d8a56190c0b785c712861a7411790a5158a21bc5fa886d0ee21edc13b908303de195435f868320561774160846904b60a2414680cd08520b5482d45c78c860d8c4a389590ace104432a849720561d8c3b2827105e209943de82f30b8e1bec35f45158a56190c5ee8a3d17ae2adc2b38655092e0d8c8c285150c3a1fa61b4814f0fd11cf6846909d032a1cf45118b4706be2ddc321821f049e1fe440e8b548ff322040f78ae909c2256a39ec643157a2f645ff8a4106c6087c1278a868de70f04395468b820a079410c40f180aa03c22eed2150bba1afa180c52b0c8a1a7418087b70de510ae321869d214a1edc84182410a56159c2ea8689122a1a0a0cad08d03290c06295869d214a1edc84182410d121cf42e183690ff10be620482cb06be190c1178277051e022417c821f049e1c2c2de83bb153e10aa0cac66b0a461fc43458b8b0d1619ac29187f1032a053c3d7909d0602208c49f8ab914c524fe41187af06be24fc6458a0315d924fe32a921504e21ef411586830c8e175458648238f5e29ac6518c7715ee0d7c2ea86550c8e0cea180c7af148a2ff45608aa90c8e0c02345c195029e19ac29187f10c8642743458823155e2de4510827104560d7449f4a21a42a1cf42888c4f09222ac2411d09d104602e45258ab91441292e05c864314be29bc50586550baa0d7419d48238c86148c1af88230a561a7485287b72106485439e85110922184c55886830baa3132411d09d06be190c291869d0f6e208c489cb630caa1a0c2ea8b769047190c1af821f016e093c165852d12a231ec0f785d5051e1c2c3d2842b01120eec2048a9e8d17190c3458ac717ee292c600836304351a2e4898823147e29043458a489047190c48988231552429484192150a221cf42488ab117c12aa61b18959128e1a2e32a92150baa1a2a411caa910462af255cc655242a09c43de86830baa28a2557c52b0a5a31f2554cbef17fe19542ea8682843740fc90a41958cd6148c3f88195213a1ebc10d8aab1712280e32387af0eba1a743db86830fb317545c5475d8caa2d9a180c7af181e2fcc60886551431086e5608a0f15da2c3c586835f0caa175434187b70d3a191410d8ade832b2ae432185230cd61fc40ca8369038e059c179825b06020d7410f82650eba28a4515868f8baa2ab2180ca1b06c61d720cac5371572190c33585230fe22aa41ae8301032a2abc3ec8b6a860302e48c28655144102e629580b8832b2ae4291866b0fe22aa41ae8643032a42740f7868f060208245578fd9068a3f4c55d85690d3a16f45014abb8c861f645b14aaf8a5614b45b1468f83de0d74321852306a6096c0c980890d1d2aa63218aaf167a244c2ea86890f6e286c3218aa895732ae41b481c702ce0c040e84ab9a13a2acc4a88643151e28041af91849567195454a475d83de1d72558c11b0a0604ea557c91317ee292c32a83632309244e2958912955b159c2e14aab86ba0d8c5224195822e027c0ca4aa986c61a72553c4ed078220b2552c3c10bb12a7e23884528e6f087c2b38736951b12e43d185c0950f0efc38581ef148129fe208842e94f30f044af85d8932f0f041b185d8926b24d43d5475388220f0c41684a70ea6053c132899706a5256e57b8ae9159a256c53bc3c312e928e61e185d892bf0d744af47818c8a0f0c4408781049e09ac10f8317092628e253ac477085d1abe3578764946b096c29847b985f61b32215c2cb06be10aa1a5c7710f6e0d2a277c52b092a0bec2778a350ec61ee439e90a9029e0da444c4a358ea228d2536c65106be428c534c38b230928d651a831893db40fc4f64a57a1061442529c4ed0ccb199483b4a3997de0d7c52f4a35820a05aa1a5c6550a5a0d2a519c3bd0e551e5e51880bf0f2d28c61bf81c69433175419d4a038f6e1a224fdc4ed077a11d418b842f04be1d4a4f6c4950a21274624a90328e7b125439e49cf8eaa2b241af8a16939726541928a8e939313b45c249bf89e62f924dec9bd161213b457349bd89e613c456e49bb89e22d5a4c8c321064626924bec6bf16dd1e16060878492eb124c39544eb89d613b4279897489d713ac278897c89d7312c2758c62931b41842c649878106009c33e497d89c6321a4bac4e718a12076290811b0a06207409d496b8a562bea4afca0506be2ada4adca0b06be2af24acca0906be2aea4aac5e90b11254e092816a92a314b42958ae8928f284c1af8ac491f3104447c49438822))) (q (q (ReplayFast.packedGroup 6 0x14560118301062f1204186c5a918e90c06011851d0ac213f40114195880a33f20bac4fb004500862ca802102ea0c040ca8c95188a32c424983c30a5e0c5c3a690830a22053c0e341958d9a2d443a983c314e631fc0ca8afe860316540108b60838f008c28e867d06a6064c00c8713073505d60ba81c70436190c1808753097e2a22180ca55185616745ef41c78aa60c320bac64318a229745f6835f0d26316a010c0230a3a19ac1d685cf02ea1b644c381c70cfa0ddc010895682eb190c36a814f02ea427418085e10a2a2fd45328c2906be28e228ac4950c8614bc28887630ea220b41e1877b17b90c066198c7b18ae145453b4175a13a0c040ba8b530ea629e45eb41758daa053c24b852f02ea15f23bdc95f0d2515f629784970c862cc428882710afa287a180c3011892297c6128ae903de1e02180cb5509262cd41808b4706ba1ea20cac49303de065236ac0230a3a19ac3cb83ac8b2b008c28e86d50b2a12042ae87758a7e1cf60b087848b2b190c2ca8a89192a32c434983630e79165644285950b52325a3aeca572149165632a86430d9a1a4c2ca85d515160d8c58e473d8d9a2c6a38bc65516dd1c3e0f281ef18822b9a379c5c909021b9625b905c8db716648438caa8dab008c36a86d982c214fc36c46d58046147433583ad032611342f9c5050ac117865f58a5b0b3a31320bac3c102ea14422cec35f0d25166e1af8aa48b2b14bc2cd8683029e1edc2ca83528b371954297849723fa1a0a277c4930de509fe2ea827e897f31cc60d8c4506be1ea2186cc7f14ee30da180c95b15b5086e24a849718a1025e3d190328047025c5be80971712086c849830105f60bcc01180970ca219045b98b59092a0c3210dc30105f6008c04b84bf0a4219045b98b6702360644277814f043512fe04b830100460bec3288b7305e619045ac8b6709260c3654d84ef097e0c32180c3012126166a277ca2706c62a6a180c4ef0046025c3668b7316b2289c54d832306c626c418085df0fb1166e04b80230d9a1ebc3208b731536289c5b383630be513be01180970b36008c04b830b12a6025c011830b012e008c5ac84ef16e5166e17d830b8db62a6a011c09700462e3204bc30b012e2e02185c30b0c761784290859b09be16722cdc0970daa1b942cd88aa8dcb025c0118b968dab178404b830b05f6190c0118b1b142625ac5368ac50a42046c0c88347072d11a60f783630e2e1c2a04bc5ad004628b4011864306160bcc17d856708d218ec5518521012d1a4e29785f28d1716a4660430b8b5a0c2a30ec65d0c7a17d62b5885686170c2c0118b848be7125c115890704e20da440a85108bc316b423445dd878a05b22e3c02f0409169e3fe84c88b370c8c2d389b50bbe2e522cac25b0f0e2ab2185c5ad08d2424c01186cd0b2a053c551830b16dd165632181c706d225f43db869d0eea2a8a2b4c5a9163915961f484c68ac71c2c20887792106144a2a9cc0306be29ca287c1f703fe00c225fc70f060111a60118b8d08d2008c516446988d21ee40118b97097e07bc321836312c912fe0118aa288d3008c5b0442b966a0c8454b430f87860be4345831c8617190c3ba822b04e248545bd42f98c8624d217bc5c90e950a162a9870a832b0c3c4404023832a008c5be419580462e04846819484ff190c17c87a4832b008c0ca909d16e209fc5b28643092e14bc8218b4884ff09fc530836315d509fe24b852f085620745068acf15ba10441e1850f050a1d8c25f82d104fe1c2a0cac023032a148c33587f1213a0c2c5b8832d02de0e0c2b3864316ca429484190310caa125c29789070c3a2a64341851105ee178436a430b861610ae1b18a2486172c1c843859516050a3632a84970a5e47f434341958046190c84e828d032a2dc4852908316922d9420888ca851b1f5434941958cd6148c3f8909d0c86008c0ca828d06be2e0c2be90a5153209c4818824103de0be4466428d804628920cacbfb17e22afc60486550a5e1f5450c409f813e2122045c0871aa9008e84681950046022c84e830b0eba1ebc323828c86171d743d7881d072e2b7c1b486452309022e011819506162074045438783da17ca045c08b0c861a743db883d0ac5022e321866b0ace1a743db83870aa210ac29589430ad217d40459087184d10ae321821f049e10ac52f8c4912663092215cb4716aa0f0c2708974870f190c34e87b70ace0e1c215856901162db21c3c38718fa421c2ca8c78870f14b44898b788617008c0ca909d12a22acc321828d907a4612011d08d032a008c84e875d0f5e0a341cb83690d0e1edc3a7876106160d8c513430b95da2c3490a902b029e104456885230322041408d86f915bd0a3657b836314d5008e0ca853708d242742e38023072e0da42b187b70e9e1d842ee8aef15aa0e1c2908ae309c20f0c4164023851a0c2c14683630a56159401185df04063f7c2088a1c851b0e5c1b4852b15661a1c3db87610f0e166c14685df0dca28243be8a048dcb07ac13f899b082212fa2cdc52b0aca008c2ef8203214e3f7c32c841115a6166c4cd46a78dca1a1a2e3c469213a065429185c7072e0da42b187b70ec20e1c2eec36314510e1e5779215029e42541c345c78cd6148c3f88469213a0654295839706d21594185828d8b52285413f9087051915962b283630b5228aa2b2c39706d2) (ReplayFast.packedGroup 6 0x283e0fd86d4941b172c1d64a0981be0292502c1fb054d280e1118144939740e414749c985ae088a4dfc547034207124deccf90722341a129d21904a526ee3b383ca8563189c0138085002a02043fe82b10795268e324864d02e9012e326804b040e07541018673044604dc154499b887a265e070848c932311241e4498d8cea14d42ad49878c96396c68d8e6d12fb01341a849798c960d42186c6490c960c3463541078c4e1ff408349738c92192c4b985b10b7231aa4b9c6490c9625c64ed85ad13bd1086325842092d70ed487640f981f200c2144c3590511068e13783528337068c0cd8ea48b4f124c32a86bf0a5a13842d340dd8a3a0572023c04701b9259602886c692bf1e1c1d480068f671f443a3c49320fd1a1624b87468c2317542e1460d887a013c363416d8a4205b220ec4810839182e30582650b82184430687b28c171eec10f860b0d09256e322869c92b327d44d081ef132507a60f481eb16211c4638889f50b5227fa388c5b70b6233320e1c1c304761c424a9c64b0d61254601483cc928f039c2464943817e1232461c519118524fe03e807b1e1d24e6071839a926b25fc2d6898a9267039c126815e92532cbc1908a90922b14a42a6406d80b201b41044913919e295452790a70cb2166452848f58e5200c4087816a91ab15ac1ed858e919f16b452747318e621a1a39bc63b0c5e1362393c12102d112d64b885990b5a25cc8438978808b190c39b403d807a12d4022469b85b6082222ac493098d0c76393833c860f042418e4179860e05e20e3c0a1038d114e32388f48567115433b845284870acc8fb869b048523360259064916b190c34e48ab83f63102454c50110f122460fd8134910b14042ad486d8102021c22c477788661ddc77640dd81ba029a2cdc59b1ff60e447df4857920a2a62416c939031d1e0624a831a8cfb1e0433e437d86fa06c40c9470f8d961c3c64f42ab84160aaa411c475103b14b484b428984c20a22076d1cf01d92056335859c8a2f197428b47fd810602141a94797810e1e5a19fc36f067d1fee07691cf000d1fe62f0898c8fe319e490881928fd302fc24547db83aa07323ecd1bf072d1f560d890b08f47420c3024797875200c23c8c2df05591e2e017802b21fa1e1e8768006883f0ed420f47858c7605aa3c0c4f313751df632388ce8ef71204363477787d23bda3bac9df09da27ba3b6c72902d514462888b408ea70e9c394474593462692230c46102891cf617a81e28227044c018472985fa0bfc018437380a60dca38bca7b09da2972389c18702991c3e2968c7e86830dbc1aa8687241e0d02382c10d031d1bce0a1818e8db302843bb46d5823205a2359c36f06aa1acc1a045cf937a173c190867d93922d822e7c5cf17da13b460545cf89e226fa2cdc38907163eea2bec36f2059154e296852b13c114461b78b2c88ff14741d640f981f203ec31e427f8ca21c5a0e3c52308fd05d60ba8929154505d64c889ca813316b4011851d0042137c2b0848104fe02640ba859a8133008c28e802109be071c2ad827f0ac2120439e8527090615f43dc81750132189c5b0874b110a113424a8193095e053c08283c10ff6144204cc67d0132053c44284950a220f043b182d10b521454385427f8046147426f85ce838f008426f80230a3a071c2408560838f00840e3802309be154a0e3c7b9038e00842788728838f1ee40e3827f14591a4e2d48b9884ff2e5c4e780230a3a2a8c0f78b4104fe2e620e3c02309f6008426f84bf0046192436c81c68cfb19f43ed83528bc319742c5457d8cd6008c28e864b0cf215842ad84470e7a069c24c857c8aa71474849811b0aa611a63818190804300848498469004614742e7c7750ab5167628e86788b3716a4669457d8a7e1b4a2a9c11b0291071e011851d0cd628c43c281c683db07bc0f68992897f18bc8454469804614040104317874e0072187c4870e090c062b385c085ef166466842c38ca21db2010c5ad00410a162878c40838f0b0c0c9402180420bcc31382fb038e0c0417b830f15462e5c5bd83c1050a07bc516430f8046147452e8c7318462b9c0f7856718b610441df84690f2204148ee43018042071c17d8b610ad215f4544899719610b0e28e8679089a1e720e3c0230c5e1e2a010c64300461474335898700420b0c0ba8317061e2a2446a8c4519620f0c24a882d0ea212fc2a981c70601154e54485cf0cf61eac1b18b1a861f0c5c01082c302ea0c3c3a98a5507820a140f281ef18822b62187c317058600840ba8023061e261c28e866b116a166c2a981c7890e071c0b080c48aa7173c33d85528b370c04010455394e630dc57f836303de0be2187c30f0ea629542cd8bde861f190c2a98a73186e1eac17c875103de0c3c57f431780420b0c0ba802314ba31cc6118c5b08220c5c23883bf085e1d14168870f0e150b0e01081750f720b0c6398a891962265c58d42c38f720b0c0118099060212042bec885078216a41428515951607bc58e43178a3a2f4204cc023062e224401189870f3a1cf4186907b0de60e6404c83aa858714541618a891836166c65842c38a2a15f401184810b9219ac2c886f30586273c5524285850a20b2161c089139e29cc57f81ef07821c2c3c18277051e0b0c304457d8a2a15f42cac5a9151515f62be835f154a22122bec5a91839)) (q (ReplayFast.packedGroup 6 0xde431d86350c5e18e417f85030b0e143c4668abb00ce095c2c782e505ed161e0b481e50d6e18ec56e85dd0b0e177c34985b30c8225fc2d68a81187a20444e546938c0e140c2ef86930c0e140c5c6478f85c60e6a0e1c78f0c0e048435b862f215a070c0b4864b040a006c55d86971237246c4fc85a50b62331a4fcc9f50b3227e222fc05908bd1e3e30384f90d6e04843c7816901fe0e6c499c13702891e3e09086b715ba18bc856878f03911a5e31c862f0c6a18ec0ee858e86f3423c1bc46078242181c0b445898b120bda303c39b026e05322c3c1210a4216068498191032e1c0c54341c385fa1ada07cc5210375018e2c085870b0a018c30380e5038601240af8933042e1a5c3b380f90ce6180a0e1c76700c616148308ad1049a181c0728acf0272052427e81c309152b4603190610c0e03940af801515a204e48984ad180c6418430380e50b0a052427e848b0b92260c30146078b0a260c30349f38cee065a2b4c569161d23162d48bd480c7018c3b6c5ad0e2316cc5c54063a0c223143888071042e1d9c03180310eda27cc58888c5049a0e6c3fb49f3a0c223143888071049a085c3b3806300621db42b485a9073610623b6c10f0ed91e1e56f83bd15a11c4683088c503911a5e34b878683931c442d681c90b7227ca125c1d30496085242fc3e910bd2bbe03c807f1e292bae0a9828c8c1717543054a8b97f214bc60142cd858e0b345454ae38c86191463549ff80fa01e403f8f36864b26ac5b7832516650b2e5c689b1064a2ce20cec9ff13260b2c4e640018002001a0cdc19b1d5606747514add83f605a20adc1b1068e056a56acc21078230ea567c06300e6031207cc063009203e2566c1b5072e486a563c1af031d262e3ea818e891f039c247495180fa01e479a48df8366237c85949038c5e18e42c5485188ae21442284735892e054c04b46878ca614ac34340cf802a2542019c0cf00650db61b687d2883f41c420f84da83fb242c48141f583ea07f4018442981921cd2019c4290065117624c86a28067117401945698b5a15a2494c92916a11c866608721131509761b7825c82b318bc313815892ff16b44bf40ff81fe26fa562c62f02b318d431d81e0820304040ac44c7892e131a55fc3570d392aee27c9060898f14bc263411f8222047c018417f86ca05fa2a1c4e30a8525ee32a897a94b7039c52d4a738cba29ca4c1c0e31305177628f85dc883b172420e498d89fa263246ac65d11a91e462e58790927f01e449f41af835e436a466c0631199205e32688169573172c15546db8b521b6a2cbc3650b2d0cfe1aa833e923716b448d442b88562dea55bc51b0ac10cde29683368843172c2104ab380462ac62e6874a95570f043d94aa987ae2a9629687b293ab172c16f89d50f212a86322872c8b4314742d046c38a021b0a54fc5cd0f412a5e1b387aa910b146444247dd80b21f74104417f821205fa2ebcaa108332cfc1908b98844b089466885db19a508962ea85d7199d017e112841921f2017a4e5c367011e272a548c51f034d17060d8837e897f12fc62040978822025c2e04a87808e0512542c3c10a19275610182070b9648aa496c02f11fd23c60ce80ba91df17ec33c47538ea623c41aa88ee8ea70d7c1ac892c80d301a43a943e1950a0f844ea4041806a00fc0208ec487c30ef41f04a8587820f8244bd0ed056521c60c9804f032103ee07d8896893b1464090813b0c76126c24e850f043108f6119823c85ef21c417b85ad0b46331217bc871199a21c417b4a798056005c1024a778b9240d22b7c5cb03fa15ba420c3c7108129ce2b583db0b1129c65578c9c94df06cc8584a6d8b96173424646f588221bd428940018bd20002535c2d7073511a6234814494cb038405149ed8c8a27b236cc5cd0db1298e0d8818e8b2710f42c986c694c3310c1594a5f891a297c82b405d81ca017252fc48d0a36123a0eac1d50522074252dc5fd091d07860f0820a94af02fc2474a51825605124dfc1b500c904be06a89be80bb412400d815e801b06a402e812f22d2466c8d6800d04c504be004800b025d260e126898302bd070e2e48602812b02541c6819f038528162e582db1409293e59c836f164d292e59d836f165118f626884cb0c7910b66f18dd9085a34ca524cbed129604245644a458b0a055a520d061003624ca51fc01b20c503ae07591448af3192c4c8412980ae04a22bbc5770af215ec73c45779c1215dc6fc4a3d809a057a519c2db146528e616d86490c9a28ce16f817492f3014c4bc4a3187da10146894a2b87520f3a11ec23d048e3b0a514c35303620592512ca99144a07bc5be48c986de2c920adc10102b5217e1fb90189077141427f8536906f00643eec02f079d1d9e41d85ad106d16d609285211261105620a85b50e651a6e2498a3286d7098434d4085810202141b5469b810e02040428083011e3cdc787841102a6217a20ac081010a10522dac015004e1a6c103437990760f2c2d7876706f21f742da88c886f30de441d47a58c861e92511c5cd208916be35685af0795288631786390b111cce04080850e65287e39c839b05ae008c1e540c181820214041837f02cd20861fa8820943b0b5c1e5483b9076211a44ec62f113920ee8538659106e166441d4a158cd2050c35ac6b5214d284e76485bd1da51ab604280830d59) (q (ReplayFast.packedGroup 6 0x429c53585af0c5a18bc31580a3050a05ac0a187e314ae055c04583b88fc725944b681330fc525b60ab83b892cb10a420283ff1e95111e25f814302d103be74a80ef1d2d02be8438317079208841c183050b721e3c057832b014608fc3548446902f3c0c77e85bd1db5111e84382210cd2429c314862f02d6050c22388170852256e20283f51ea1205e29b895b102e3be41f68f0092b7167c2d48b8692a73c8c1f78f1e92833a940778eaa924704c407983e50215247e647852f194d205e557881691a72ecc1308a58918f098452e48418736141425f81370c35111e2238445075920ce082909a9043123c1cd4817990a14bc53847578b52167c6614753997a324c36f8c70814b1d5c0528ab88e7b1d4c39e8a8e85130e2414447058fda04ee1bd80068247048c1aa813a8b6b16d409082bd0e0a1b320d3c02f05b607d42e581a68247048c52147af8e5231023abc5cb05c20564153468796ae2d6c3438b548ea70d741af8a0081af192406b47058c761c1239fc5010b410de633583788e2f148c41944c78caa131a2f9c51d0be51a4e24086928c8301ec57745dd8c822b8a15ec49b0bb9016e02d90d081af1cfc40b400d857a003204ac0d701290c861908b9289e313c438b473d86c6286a278c4f112d91cb62e58952815f22ac44881fb05ae0564057450f82421e144544115822a143c0b4470585fa04544208728850b1ca414246d192820d8c1ae898e8d2f11a4291882d0f1e029a142c8f500560a12331c1b90701198646984d5118d194614e86d08c370e5c2e0c40d036a052a2dcc1ff0e3d06163d781848adf01540c74549813a15ba27bc54909ed16ce313869686432cec1908a9c82b7056c0d8866302d5048e1ac8ba28227048c0ff81f7022513d6566839703721372091cc4102d2048c39441138e52044c0b544f386422cca272c2fb026a13942e0907489cb0bec09a907302c9083630b820c893b00b447a44238b4616b46324399877a2b520ddc1bb0b4616b45c342c38b9a108a0ddc5ad0e220b0c0dd437790421f8a18ec0ed073106ee1bb81bb01f20ddc27a81bb093a16b48498023149e289c5c48b3916fa2d9c59386cd06be1afc13082f3063a1eda24ec5ad06150dde0dd837709ca16b43b3849d0c3513961bb84f5037616b409086411672248c5be875709e606f422084e516ce2d2c27c867e86ef16b427a830a859713f42d041bb8eda19840dd42a98b9619ac51482a70552189c3f7891e837706ec161c5ad0ae6186c59c832112ca2a6a0ddc5ad09ea0ddc16586510c822d9c5138b591672124c1af81bb16fa0b0c3968705149d118632686cd02321b5431a84608587256c39582c3077a2d2a27ac5ad0bbe186a1bbc5ad061616e43b384f506ee262a27ac5ad145e0e541b486410e7a2a6a1bbc37707290b2e2d685b3171613d43a985ad0cbe15cc16589658c9a07ec4488a05158a31023a9c4f50b5a0c2c2b987108c3716e44d844f58cc21d9c5178a3709ea186c1bd85b30b5a177c5c5461b8b6616b45288a4f171629442d68b39144e2d645c48b270c362df427e896507922d2c1de90008c370d7c2d6864103c6186c17987530d9a06f44914a518b6616b41ca8b8a946f28dc51785ad061616b454d85ad06d22944320873d944e2e2439e8b2694a31d9c3c78412946f28bc2d985ad17160e5418549578bea162a1bbc37712ad28be2dc898b8b5a26c247dc05100aa065a207c39b072e156c2078560907302fc1764487890e45aa414c48501890086335802081f31464325811b0a02040c07c85610fda0dcc0cb475786be0d8447d475390520fdc39546378dbe169c0828a508adb0e2c2a645658ea6262c1ad8367145d0f1e017801b040906160c28c98878b0e1c4ce426f837a238a0ddc52d0c824294115875704d6124c2b287d0834f09bc153413b86be28da093c6730c1104560938114823f147c0dd813b034e0f1408f41bb8a3e126c41c811f078e06ea2b5c56d0c6e15ac08f813a93170d843a94601802e02744c545578cee155c3004acf8cee180a55dc5ad1601045608a80308c3b0d841b28ac089eb1a5417d8c4103ee07fc326866b01f703ec087861c893f127c30e446185fe118224ec50109390b0e2e484810585117627a845c92cb120455b44618a3a12bc3f78a7712ca011c230855c950f172c16d82a690f3028429181928da717242c845a18e72168436947b18a3a06440d781488f3f146c3d843798842008a0e1c2e30189019e090806703850b6616c80c4824b1484092837901f221e402c879e950306d426e49f983620642081c5210d86046c280855b0206064212bc25724b107d612b81f4823f095c08f45a184ae168224ec257093903ee12b80fa8beb095c2fa461d84ae18721ecc25707b123d612b88f48f2f095c3cb441384ae104a394c2570e5125fe12b91f4861f095c187495784ae255a287c2570a1d24de12b8936919b095c8bf43ab84ae0eaa207c257081d210e12b907a818b095c062403184ae00c241cc257205d00863f7802090672a7c04c481182321b3a382c1050d290a1612b82848ddb058c38246b786c21d72349c5c920b1181e1e28a908227095c09181128b7700e44784379824a16ec31d813a82db04943c2816c84af0de412b88428b0f191437643798b5a20ca12bc833214e19642cc883880cf192c35b81690c0e) (ReplayFast.packedGroup 6 0x13f40a5813909762152087c39b0102022c08784fd0299043e076808101160c5402a810f072e0bb405f80e701bb216453c84fd01ba2152087c1c5072e02043c7808b09fa1f8a07dc943070103b6040808b072e13f40a58139056d02be2ca8a82815319c4337800712be0872040c0810c6a310404580af017a02a431486330022310c07d831c817b0b940768394815f022c84681c9010202a431a816b1882015414280110752310c41089228023001c09680ed111a0042040c08b211a0e6c04082e51236020416f81c505ca210c566843b01020b9416f81c5017a022c4218acd021e193439780af00aa0c5410283dd029502be04583db0cba0b7c0e282e50c9a310431d8639015e077444b8a5b0ff102061cd80bd00ce043c2478081023a05ac05780c9893e032208ec10f00ce02f42478081023a074a040c0150102021c1a882b283a707241d782d70e5e13440ff83510566295c199411d817a019c087808b0c9a19741ed848f023a45ec02a8315069e298207dc2df09ea210a05ec06703a602f407d85df1235074e03380bd01f60bda05ec64d002a00a405e86ad079626ec52f83cf06ed03ee045865d03a6177c2d9816b1882015485f80fb03b2163a0e9c08b0cba111c174845b02d6015407d81d903a6163a22dc5b3088f022c22381f703fe03ec0b5889d111a0e6a07dc64d062a03ea223cc41076717a451042e98b663102087c10f211a022a087c10f0912022c17485af0956111c03384d103ee07fc22d83b10c9a18f41d988f488b7022c18a845b0761134662084cb84aa0bf410944ab85d216bc045844707b612ac0fb81ff11e912ae2d78169023b310408e8728888f043c2448067088d127e045845b89a60512174c1c9021f022c846839b05be071417482e5018a2b34087843b926605a2087c45b07360b7c0e2806708760b94045864d0a4a23bc1e480c909a2132c08e810f03ba255c48d445b80ce10ec223c3c906ed02be057806888770e6c174848a8867042c206c3e901e503762b0855f0a6a03721eec1d90c790ec63f283dd0193032420383fb08023baa1cec77708662012114c39d04520fac1fc9002873b3ffc76f83ef1ff90cae28b849f0061034623b89d28117022c068874902d1022e08c808a856f04d41c042478232053211fc3c114a5032606483f707fe3bfa119c5210a460f22068c08b02320342114cee107ca3b8a045c0670115071635683ca83371e140d6415b879212241bb40f19dde20c477c40c9a0221014776408b81160324077c74908190326045864d0192310409a862f05fa429c31a85730bbe03bc10a8507047a29dc48d89030ba206ec4fa89e511d627f44e189d713d6159c39a40c9811603442ef80c881a3214c1cb40c9811615cc077808b073645ec2b9907301922104087813f01a217ec114823f02ae1934078824707060c140dd819b038a08cc0ad40d18c9a022c1cd80c90ae603c4123823f00aa155c2ae870101a1091e24085ff104a482c3f3423f811615cc1cd80f1062a01543268247047e04cc83085830fce0ec211fc08b073615cc064805501e2193411f80d0848f1634102802f20c108fe2ff85fd104a163409987e6819304fc0648506846310ec24540c981160e6c1748397019206c404141c59d960fb4767408381060312064c08b0736421c39190a70c52197c8bd83970ae641cc18a805510aa055c06480d187260dda064c3970bda066429e83830c9a0c1420b87e9087611140e280c90c5a26d42d885a51985032611889b507fe03441fa80c91f060adc35541c5873a08fc3168ed1038a3b3211fc247065608fc354842907ea3caa206c1690092177c2234229872e052c28382290362037433d439d9f423e7c1f58eac864f1d24299408b864e19a40458cda8727171c1e743278116336c0458505210e429c317816b020a0e5c1b487570ea5087622d920a838b142c6ef415b864e087438e8ea7073a3aba077c5c1081a0e4a068cf331e9216f47a6408b837603bc6208169023a034449c815f01160e6c12682f70bd2240a068c38301de022c09a8169023a310417e83050392088412c825506560b8c16b81db057608fc10980a30dce1aa42f885af044218e431783830a820e5c1c085e912aa0664099806901a225047608eb70b7a3af2068c1c501a2032c2558ea10b7a3a62077c62b03fe07ec40b839b026e092430d808b05ee0e0c1cb8853027e1e3c0518541060a0884195823f0d520aec37388a3005221ac1d38413018a056c0cc80ef01a2250621483ff1e39228e830886b8bd2163240bc7490116141c40b85c10725205e045862b05c6141c3b383970fc745ac0a5462b811607222f8c5070c3514ce0b48049088f24e40af440d82962b34206408b8706022c22390a70c5e31040b58055210e228c2f28841072e0e6c8bd85330c5621ac18b8a2b03aa1f8c40b83ed1df617c44fb47e384661f8a435c15706ed18ae182862b062e066e4ad8247006a066a315c2470c562592299ca57070214cc43544478e92111a429c16b01fe05123f1ca131d99022e420808a81a303440e2462d8fc60fa431647e39daa3bc42de8ee88c5b3bcc77d85bd1dad066e195823f0d52214c214895281df066c195871d2252250407780cb038918ae354823f065502be02b805902d1022e057908704420e0c18285b90f1e0cac11f86a90cd2))))) (q (q (q (ReplayFast.packedGroup 6 0xa165f6835d15cd094e60e835d1639093e27684930ded05c60b89214848f032c205416382c60d4a11ac1430d9d04362918849032604343ea4233807623c2114c6290ba5027e08b809e844b00bc198421d8c8607bc81d42058c3a0d7448741ff87860c6a0d3c4f31529009e01381a683f7126c30341f7817e0aa20f9c655066d03de0c9819701ee1f520f1c345061d07860f0836506c623ca0f0ca0706ce24220cec253085105b60b6819c83bb13e434841d9892627ea0b6c2cd183a0b340b641d397be306c2088c028397275c2d58c46838b014432841c191ce0d6c4e0416d85922932047ca67011e30aa0adccbb130206f4609415998c60f0c61c40ed81da252c1ad8ba8822b19543298c888227190c1d1410f88220702077c8d70fa62184400888706d622da076c36106aa24f2014c01500520f3c43640bd91922cda052c0ef149a03bc08a409382ca28a41bf408794564172040c1010846168c1cc4067810e020403340879ffa3b7c1f9900081030ff41f38ee08093012404084610149020602487b90092056c05280811156056450240818092024c04081bb017a0e9c04380ed171902f601781cd002206ec1bd816d012614445c680bd14e603b62cc8b92817b13ac28390011fde0f0405e40a58092029404982f6817b31cc4638bb6814b06ec843810e810f288436640818092020408981bb0bda421c4234081809202041d3816d12ee00440dd851106f602f41ed85ec810300441bd80490102021c00386d30149037610f850d0e56093c25240a5809217941d986cc810f020402485e9010e154431490a6810f01240438113005e082c04085e9140a00440dd83a902da148c1bd85110d9a046417985dd032e037407d8593078203b47fe4081809202043668639141e18ec08c80a50772056e3b38112814b0f24119858081030124040809382321ad2040c0490232021c08983a901020294245807302990206024808702260ea40b6850700220124366862f0232283c043811307520ed400d837b0156024c11486c70fd22b1c0404093808e05040c7809309b904762cc8be880930124448801109c904561b08900814b0edc42f901107da402a034c14306ed012603481fb009212fc03481fb15ba22ac0249087038902162ea8c74809301a404288ab0c6a1e7c03481fb00920b6c2e5885c809301a40fd872700220dec1e480ab0376040417b88ab05fa18bc31a863b03f616e432683050aea012408a8fd680930294024411584f20884504820b1e823fac01f81cb03e61bac11a86c50d4a1fcc2148fe313063b7a052c4a904b1021603488ab05fa02141058a04810b01a405280110b721734042828503f61c9c1bd80ab037602f42f48a7305ed02f628384eb0a6e1c3c80340a580d207ec39388ab05fa00441bd85b90376029428883c9091202f4080c11d02b631aa05ecfff20461c847de40ab82021442034c0690dde02f4034801106f619340558a770902172400381bb096e14448e080c2815701a428785dd01f60f2400881bb0a2216e405580690a1e15941bd811d1e821d9c142802f039a3fac08a81e50f560b443858a89188a023c4c44115837614441bd8fd7050228b205ec0690a1e04543778011037615942ee80bc822b01a408a8011037601a45c6850f0bba15943d582d1037614440e981e5172e1fd42d48b5e83a7177462082f319b623140f180ae822b14140a840fb83762e3205ec2250a224294818870d02ed01a6008856506f601a408a8669214e423426f862f0cb205ac620810503ca1f6c05e8a4f03a61eac3a88b5915421d043ef40bd8aca190c05e87ab214a0b4481880fa83a7191470788d318cd07160a184ca81f703ec36486868337084c12a417783762e4a08ac11503ca00440348565037617745cb87ab171a0b443fa8b60822b31041798169020a004403485650bba06ec28880dd172e045433e8a8482b70ef41e08c3e823b0efc1e08c22822b2f340f18a8281bb037452e410f973216a45c641018b5a293a034c0110aca0dec090872702d607dc0ff863b0c5e0bfc0dd90ad0a220db408a82bd12920404034870f0a6e393c7d78f731e8a05dc4b1890712dd01a627c819b00d2136c26b81390a7503ee32186170d3a2a843db868681df0d9c1af894a81db0fb41f48ffe81bb31cc0f18bb68193166c5a040bd94961664527408b967216b45a040679dca0fac80240558c5e18ec0dc8a80809307841524011809203bc0084049802201245358326809300443a4808b211a0e6c0e28c41002205a402487290116260c46a82f68023004404582cb00aa15cc02a80110116019c08c8247028a1b3c269815a80ab01541cd40818c5e18ec29d84dc80ab0044366805501020b941e381c500220c5439480511086298c1cb408180221b3402a81c50102123c18a845f01920dda040c31501160b8c0a281390189015636a801181ba18d4620808b010213ec00881fb0ae60722008c0dd0c6a3104008806701ba310c31a8c4102d60154045808109f603b405e8393086503b662186310c5217a42c440dd873603ec045808101da0b7c0e2839705ca13f40a6814b062a015409c848701b903ee045808101da0b7c1cb82e518820adc566853509fa1cda076c39b01160204076810f04021e7c3268291053e1ac41cb811d0d2a03ec27e83b0823b0c5404083970116) (ReplayFast.packedGroup 6 0x1e482f853b017e06cc0db864110f2063c0c990711e2614dc20f814304623a5c1f78f16845b0ec4905822c847301e403e8f3d1e761a04798422d824a01e403f864100fa3cdc1a48f4302c201dc29d822d1eaa233479f8f21071a21942958866845b01e403f85e90a763d5c105c6811ea9000e001867882fb218c1b7884e824b049411680a100f601fc0be8421041621fc43d88770c0a1d9413284d51105082e41a807b00fe01e4105889b16ae12e41e186ae841701fc03c820b11160f0c21a874304821354457420b80f601fc03c86050eca097c132843509aa0f0c447418780f601fc03e886711362c945ab85c5086105f611c80a100f601fc03e817d113622f4105866d0a5e061c3c6417d80fe05f443b8375110508e603d807f117e22cc302876504ca19820bec07b00fe01e423c817d0e861e8c457420b80f621ec45e88bf0dea226a0c3c271112a12e40ef8b5682a306bc83886490cb620643e04125830e062c32481510cf20a8c0b48002812b1924113807b00fe01f428e812502a211fc04a82a3053608e47d3818702a2082a11cc1510a3a28344cd85f2812b19240a88a23012a482c4ff409580f201fc161864102a211fc14c8f29052a3cfc13c854102de1bf47a18239012a3c82161c1510c92288c905420b82d20b0a0a8c07f00f201f40a88d392272351a0a8c22d0f1602840a8820b2416001a0a8c22d21ae01fc03e8d7b1c360cd446f8e20824b01fc03c807d024a08b486f8d391c3643c446f879c824b11fc22e81250a0a12bc2268ab6824b14141618125079211cc023851d08c605441ce8561147e1dea239c45d095d118e28e89970ac1117608c82c2844f089c1e5c6ef10890b0e001847e844f0f2c4228011105619a42818003211a137c324807b00fe01e4217876904ea09f4230822708ba118c44484a70b2e0b0c3a587cc88c701ec41e828c88c310bc3b187511016202424b876b1019117621787630ea2213424a876b10b510be03d807f097240ac44443cb91820b2e44d82cb211a2252165c66900f601fc1a187630ea2140c5ab891911710b0e84683bd10e905f603f807900fa11e4333866c82d7130c3e3415b8242173422e815b0f8610e4372415b82420b0c09dc66b027504860b5812102fa215c215852b2126215c494847508a605e40dd83cb0456056c13483bf085d05f60b581211252114c849817908ba14641dd817d0596175c1158269079629d2165c64b0e0a1cb20eec94f17be06f461c416b8eb6126427c81dd029a0524026813905960e9c29d84d70bee18bc0b5845f86421664185c30b0fee2c420adccbb02b6153a102d22b055905e60bc85ad0409068e16d8174806300c449b81a288b728e409344598cae26ca223c4a1114a136221dc4e30b0d10ce24188c2864b0124192442993520f044d8402b9f0215fc7c4402580ca00ac01280170939108e2e5875e881b139c40e41818cee06020b8c1711229102e29181911092088c3898a0309fe1c0a145c35f0515009e0158026855f06c415742078f1647fc10343e78e362aec8438b08863f26bc59b831f1531026e323809a87bb175c1828288811f023c4b1427784ee28b21e6c51b153d0f2e0dd842b125210445cb4337866e2a8a160c6790c4e059213bc27717190a265c68289154503ae54a80491355036632a852d0926138432284410b0e2074115833b230a067c06c826d08c60b0407584c8878f064c43883b581c20ed21bbc37720060fd477143c58c864102175c2eb01250ee63a285b1149d0ede176839a84170d2410543b5889a29b436343b3850606721d8c649156509761b7825c875f234458e43a38a3a1e4447d89d487330f043c043958caa1754474409385f6024a19bc92b02122d820d3c1a716dd0c6e321833683db16a42cf8b0a83870e5c50f81b9038507a65cc85ad171505564ac815503d207b450b415593ea07a454140a9863621f448b402d803600bc0548215005a1f9c3fd402d803600b401784090f2e10340aa4393a1e2003a054c66b0446057c07290c101510bfe32282fe871f14142d04387939a0dbc4e14385804643d20c2c70f0b5a06121c0c38107d20ffc75d425d8c8e0d542ea860b157e42943db91950d12142c12e43578c8e0d9410f433d8ace044a144c0490b6226e213bc1ef03d62a8c02489b8843b0d8c10e426183de0bd41ab82610e161de43c1919504ee0a2419e4347855a105c24742af868e0aba1c0cfc107ea3ae21bbc40507da3b821b6c6430c8a276a1b5c9f106d62c2a078c80f01e20fbc1fc900c86d70c7c60642058c3a08144a243678a5a139c35342e385c622ec55a434f8a5a11ec1a7435b81c628f216ac4e71045093e276852d0a86093c3d387bd0eb20b4c23e847312f61afc3a787730bc61be42a6810905a90d66296834f8a961b8c3e2434588ee32e219bc6450c8e2b7a198c0f913fa259c4ef40f9939a0d8447540878b9603e40508481013e021c3494327892e410218ec8b50f6d0c6e43e877e862b04244ef430f8dbe0e2c37042ff89c20a941c2838e81bb190c06e42fd878a0e1c0f58a0a85d3190c1e080dc85c70d541ab8ac885bf0f0456542cd87820af2165c3df079a06b2164c2c9142e0d6455a42c986c60d5c51d42bd89da0ade3298aa885671d343a790310ee214b42b686be855304cc1d28458854b19542968a690881)) (q (ReplayFast.packedGroup 6 0x20406e804d04f20744518822d81be02bc33a8673026625e4228884b014d074605786750ce6011c0e882278266076e4bc845083a309340e1c6230c3e1924326858f05ee0b9422f404d815e19d432586731a920fdc69f83c90552115c6a183a907de0f3c0268cea81bb020413c80dd032b192432681bb02aa34cc6f182230329037613c80af0c46187c324864d01ba07242fe81bb133e162c0aa83a51482070a06ec6491235020613c80dd010202bc311861f0c92246c0e881db125905ee1ff83f71a350206044827901ba05ec05786230c3e1924325822d044e39541ff83fb1a2639c412685070b1e0bdc3498080845b02bc830802f03a105ee1fa83f107d20f5404486750c46187c32682271a1e376472f824d0286163c6fa8d67032e36fc2bd817b1221089e325883703a10736209839681bb022405786750c46187c324864b0ce603741e4801f055207341fa8837044e0d6c126804d0b1e1e5c17b81bb08ae2e4c2fe8576844f340c1408cfc81bb022405786750ce6037411382a907d20732113c6490c9607660dd8100839b37741408e1681bb37641408e12818b05546f340af818a082c172876d018a082c17280dd015e0c3206ec649171902be062820b05ae192417281d9039a19341e080af0d1616a427685690a2a0d8c06e420b8c9201e43268a2f13ea26844b983c1039228e44fe899302aa159c1b1811283b3031431387fd143a0ac20e1ccfd07fe3762062c9a303b228e41738767018a1924325864d061624340e1898d139e173c1e085d9085508063248a2c83f30c2c0f9c5a90bad07ae07382ee83b3193432485d70c9219342d4830a839b19d427e840e8387192432685ad061506be517815480af015c1a841ad8cd611fc01141878a3600a2015c02b1f1d060e0c987ad032d05f60e1839a824b06ac092416b89ce07ca06cc0d917cd047634e834a81b3047406c804900f2271206cd0871219000e00180d880b7000c02d41518006090a092c0032335048e0019228817f2e142738b6e816b01e44dc40b3937e0512058c0b10f5e07e447a40b184021c7a056c349158d02561df82de80fb139c159891880f301f41108079145e0a2203cc32300f101fe35e90ac80fb421c2d885a5170d01ee5c185a916f901e62d88b8c80ef000c1274053862a2682018c30b07822432006c2e50641002e05084ae80130d743464003800616b441a40038006089c40f400380121f84006807900fa0f2c001828b0e0e099c261882e80070f2c0058049108a000c018880707ce204c0b58669058a423426f834b101500c642283cb0596003426186dd016e01f403c88a71069002e3eb800b03d620d2005c00d058e0d8403c807d050e1c1c13384c3108a1bbc41740098012211403d807f001a0f2c44d803116ae002c36b90830686014a005c009079600340188b571136089c433884500f6002c592836f051a014e0ef8894801700241e5800d00622d5c422822710ce01ec03c83611136140c0c18105000601dc03f80530686144c3ff88950a4e0f7c0d6865b09ae111c26c9071074e12ec005864080a7211400483cb001a089c433807b00f20d840c1810521360f9c323903e8063226c113886706c2211403d807f00f2128c25c81870ed209d42cb818310660f9a006c0030f91002600187c9044e01ec03f800906c22194302876504ca21bc11384d510d1002e02980308013089c40f807b00fe01f426186d72106181445087eb115d000e4228227012a20ac00186bb001a002403f882f0e7a200c413852b0c8e0c9a001c00d001619ac32480ad0a42000a056c4df001a002c004807f09fe0ec405680b11116224c0ec8876816310bc23082710c8e22c411540ad80f601fc44d8b57061221ea006d09d0017206c005881f06f601fc1b78e4700f601f4218827d06aa08ba005c81f0016149c03d807d10360d0432790a68017206c40f800b00fa43341b7837b1fe1002e005908d015a003403d807d0a5a194c42786b310c502b686680b1016a0dec340807d1f6e383c0568fed0a8e02ca05ac07900fa1a046ab8f308163002405884e9039902ce00480b4816301ec03e8fab016202ca05ac07b00fa219c0918b250d4210c2059c07d00f63eb4340837b1f4902c603d807d1f56174449f807b00fa3e4400685471f5202b621e80e10915003603d807d10ce2c9435986530017421c1e94009824a0544320807900fe08b40048d571e85002603f815100f20494004820b1ead0026118822d024a054432081af017e01fc03c8f551aae3d0c004865b03be002c26e84a121621fa47908f530a8e061a005c4bd00fe01e432081af1e1217b405680b500fe01e42ba8585001a3cb2004c12500f201fc0a8822d0c82355c7a181af1e1202fc7aa817d098a3d3c0ab807900fe002c00480b1016615d42c28f2d0836098a118c07f02a201e4092822d0c8206bc78480bf1eaa351c29185cd0aa2115c0e3837d1e8608c47ab85eb047205f41d284c51e9d08e632c857500fe01e47848d470c9202b405a84bd03be0034796858510321c241a34231824a01fc03c8151045a148c1be8f43041702fc1054151817e08b40928231047224fc03c807d1a72355c79881510aa217a20a8c07d00f224fc0d78f071e7634e4838815112a213140be4239824a24fc1168d57024a02fc11c4231845a433205fc12500f6) (q (ReplayFast.packedGroup 6 0x19346a68013055a092c01f80310616397c2cc83510b1e2e4a009c00d1c6e004c6f382830401004e325864d00860f3c0098e5e806f01e4002800d0c92192c339864d0446012c51782ad0eea031200ec0050c9625f2002c005080e001402c86490c961934031801d090200fc2e7401d8c92192c1e481d91a1d001600e8d1f006e08b400e8d1f000a192c00f803b19e606dc26780648077007432586730cea0f240148d1f006e344c030800d1a0e001402c85ef0c1210e422484851a2e33ac1d58465019a342c0d48150803b0034325801d07fe00dc71b8e5f079225e41d384251a9a051c12283b31bcd00de0028059001a00dc2aa8126806f192432584cd0a0d007632580370792007201bc01d084a0034325864d07ea38b403184491a8600dc0ce827905061f746ee4037801a38b41108237009a3772002c03f0c96015c002801300760f240068e291cc619d4324864b0c9a36fc0d08391006e359c09f855b0b9e397a01bc64d0c920c2c03c864b006e02ec0b780808077016403180050026003433a86490c96193424085cf007638ec7148e37027e007c21c84490a0e38c40cb8139085605742858d9a8077192c324864d00c6016424085cf00ae00140098079007603d409f8e5f1d1a3724224812903420e446a6816f067100ee031800500b212043258649020e053428381391051004e01f8030800b0034002839b0061001602b803b107e01ac25e800d011238a406980791b0206ac0098df524d6399c15a846f024a001402d4089807620fc00686490c960e9c0a38259010b28bc05a406b801a192c71d807900d610941ff8e6312f20e9c0a38d4f076637a2035c00d0c960f240428e628077015c0318059007601ac74680891cea1924325850707d612041e48e628113192432583a50a0e398c24081d880d700ec02b83f31cea0e941fe8e628077015c035803b01120fcc6c24089874a0ff46c0403b80d6018c02c803b1b1901ae02b806300b2003433981ab00d61304262803b1c6e39c40098e03148a180a01dc6490c96141c00686490c961934240839b079200ec1858e291b7e0e442d68a8a80d700341cd86490c9a069a02bc6750c3e1924325862500d6015c68f84d90ab613aa02bc06300ae016400686490c96141c24083c91a1e02161cd803a80af01ac41f8cf9001a341c324864b0c9a0e441cd814501b20c2c1e080571a1d01ae69180630cea1924326806b1a3e00fc67c855b0a8a215a035c00d027e0e6c03540818b5a2922035c64d0c920c2c325890d001a26f467786750b5a0f045248d0f1322065a031c059001a049a02fc08518e50166324864d007e07e2026c059001a192c339864d0406089425983d108920812018c6490c961934018403f801a0e6a01dc6490c961934185890d078624a2006c6750ce6193405787670076018c105800d007e41841d2804d1a1e05ec19985fd12860aa412a829d00850136105803f009a04dc01f80af074a04cc1ea803b0cea1924325867308a2017c4c38de30ae20404035871080bf02bc01f80e3026e0e9400687670cea1924325840107ee397c6fa8dd90a0e050c0a0855d1ace36041d5805f1c8100fe00681c3041500361058063007600343b380af0c961934522824d0492344c1168cfd07da0f2400f8d1b084a11241ec8a5b19d606642a08cf9007e11b4235816f025233ba035c00d147206ec10040638c92018c48d80630c960204391824d00d608b441b819a8103018c057815700c6003432482f70aee28e45c985ad14f9018e01d86230c3e1924326858b133e01ac03181c9037628e4101815519f9018e071815f0036018a035c673015e00ec33a86490c9609341248d2719fa06ec03582a907920404687406b837600ec05781331a2e19244bc87b51a1e340c2b885bd199500ee0408675015e19cc03582a912f204cc01d81c70c9a037416b876705b2189c1498a2909ee192431f81bb0a22069c483842a807702040578673026619d403582a912f21144830808901ba1934021803a80d7192c1e4806b0146251c202817b1cb5028e325840701ba02bc00686490c9a28e417280a30376273c52e869b14cd037604080af0c46187c06e80e720c2055c0178195091a17f410a858a832b020405786490266192c1d284070462141c20e81c881bb02bc04081330cea19cc06e81db0551037606e800d0c92072451c891281bb192406e8a39039103763258649084a0f243268203032a02240d7842c8147003432488cf14a9020603c801d0c960f24212800d080a0fd47368449033a350a00ec06b0459003605786230c3e192c3268279001a010c1018137028e092447f801d0459003613c80af0102037400681d1044e41841d2801b007633ac67e8d0f015e1924325857107f6347c28385550ef6348c388891e807702bc113906100360e94110803b07fe192c0578649080e08c4283855501ce34fc6df8e6301461dec0d0816f03d60e0c05d423187fe397a01dc03b00723762113c1d1044e0dcc116c22d057e344a116c3e907ea343a113cd4307ea33aa0e8c6230c3e1924126804d0b1e0bdc324864d05ca17f42bb8320809b093405786230c3e055c3df858a801b03740408279015e19d4339804d03a208b41268047044e37fc311861f0c921934736858f0af6003417b422d83a202040268279045a346c1fa8e6c83a3) (ReplayFast.packedGroup 6 0x215c229808700e60e0c0bc8121030a031c27381ba8397031c00e80a1045609c43428132837708ac13990a30a7206da043c379010e424c229819b04fe02ac42b892f0039012e0dd804a80bf06ec02f41c78376072a010c1bb0041070e0dd8a2c837306ec19b40538376014a05fc1bb017d06de0dd81dc835f06ec13b408f8376023a0d5c1bb07b906a60dd83ae833b06ec1c3419b83760b8a0ccc1bb117506560dd82c8830f06ec19841838376094a0bdc1bb050902a60dd80a881f306ec07c416d8376074a0acc1bb02b103b60dd80ec814b06ec052415d837605b20aac1bb149105460dd821a829b06ec3654149837621ca0a3c1bb065104f60dd8c50827706ec5b741398376321a099c1bb16a104a60dd8ad8824f06ec615412583762f7a091c1bb188d046e0dd8c38821b06ec475410783762a8a081c1bb16c104060dd89ee81fb06ec53d40f78376330207ac1bb170903ce0dd8b2c81df06ec49e40e78376270a070c1bb13ad03760dd89e481af06ec4e640c5837624aa051c1bb18e902860dd8b96813313c41e081ef11d9021e014842080e7147c051404b97322e5c4928b5080530e6c025801d00e6028404380990052482c00740998096272403940878cd61b041cb40738ce219bc33582ab0f16064a025c6710c6a29ac366839b053a081c0c940298cd6482c331800680171cfc535800b005201e41f040298e7e002c1e4801114d60e3c0e480b50746088c0794021804200a42b98a6b039100a61828021171a07cc05a8087241604ea010c04b060a2e3403984df0a0200840148755013100a65c68079005216a44db4099921a0f042ec801c805303140144073860a16843aa8073095e053404c804680e700742d0811b121a041432187ab0ea20e62025c0730096147406b85610ab606cc3d8819310e218341da813b0099035e182804b06f61444081890d0a3a2e341e080d7009a257c72140d7971a0c140258103121a13f40d3849309be0b2433780e701b901ce182804b02062434164851d171a14441bd80d7078201cc33780e709fa0382073c305010207ca070c1a70926137c06ec7a9125101ce026807302761ae472140d7809614742b080d7009a01cc3d8860d0275035e28e81830f6203842268117014d012e23383970b4214740dc81b100960f1c3ce40d38c8e22b2067ceb10a163ba2066c0c7210e2fcc064c59916d1031e19281a6800b001419540c5800a1c5a010c005004102d600287ee815f001455940a3800a2a7a044c005156102060028a7680fb00145114077800a2052039c0050fe101c6002859c80d700143f64069800a1d2a031c0051049016e002841680b30014151404d800a19e2025c0050f4216741cb80f708ce198c8ed801d13f215740a18392807f22140db8501029100a62ef851d0f1e05f4246855c801700140058a230fb221e200ec01d00962cd200ec029003a00fc8438ca50b3e328201fc01d00f2177c4f4401d807e01e400e804d00b6177c4f3847500b1016e36d802880b300a403c89d9211a08fc4f0401d80520e3c00e404d805200741c7804d00b200a400e90a7210e148c334865b04520e5c04f810d08ce055c1da844f00d227e202cc059186a16a46174059802200a4334801d0bbe15cc1018b7305fa2d1c20585510286031a026c005007e00a400e8ab3185a307c61783c1009a309415e90871861015e9388122809b4234014404b80521bbc01f8b5500522dcc5b8908d00fa2d8a01fc6ff005300a45bd403b800a19ac53b4037800a0f32018c3c3041a07fa00ec01d005316b45b9401d96f619a428280310dfe42345b8801d15d22b6c8438af7059a2be200ecb71003a00a48468c77113e421c03b8ca080531bfc629401d8dfe0074843859918a900760148b710782423401b87cf12ba01dc00e40378cd2137c084850c8063012403c89ac805300c403c80290092271c1b088e480630044014c92106ca2bdc4908365005216a457e402992420d941b08abd0bbe16c44ce401da10e25a2009c3c30ac5003651789b8800b0034324864d07360c2c2d680050c9a19240068013073605d403980710c96243401886750c3e189400e8029028604f42ad83ab00760d4426d81a709c60322014c013005200341cd80310cea12bc01b855d0af200ea01bc005006e004c014867503221924326864b001a0e6c486801d02ea01cc18580310c4219cc1d581b30076095c1e482c1046a2cb41008b97154609845a04037802600a433a81910c921934325800d0736243400e800502ea01cc31086730ab605241d581b301fa095c1608a6e8053192c3268649066e192c3268649001a0e6c014801f0252358401b8d58805300341cd8031007500763258673030e1ce406780d68027001400686750c4e192432586730c9a004c0a1839b061616a42d685d7003a1ff43998029126203ba00ec64b0c92004c28380050282007441f864d001a0e6c18585ad02ea01cc1d5803f1c4a36dc1c58b40807f19245a08389072236ea01dc00d0c9200ea00ec64d0c9200341cd830b0b5a00c400e803b9c5236fc01bc3911681004e00686490c961934009839b0b9d004e324864d002616b401f830a8027004c01f8031006e397c1b989791d0e0fb473840378c92192c32680310616397c2d483c90bae112422d4013801a001401b80710c46187c324864b0ce6)))) (q (q (ReplayFast.packedGroup 6 0x3400280fb001222640b3817904b6009c0398036804f003400480fb000a22640bc86430f561d440dc83991219003605081ab0066004c07d85670c8600240068049020e05e40138357214a1eac132903100be027400e400d81f616ac0064033835600cc07d800902f201242d580f8806706ac07d80a10ace190c0048279065a087c85287ab045e099434f90310e2a1d4413a85d50c221e9412d81bb020e009c2d5803b00be042418981f103ce016c1b48167029e0ae40bf84ad033e0e2c065814900ea00cc2fc405b8c861c9430985e68077075c06c4031808a0174031803b01f6016c18280a9002604cc0dc8103035e0f0c01880718c32044a018c3c3062609ec38c826b0061018e009805b060a02a40dc81030c8e03ec0d7822b0f5609ac38a80990961017602e81e880bf1864179861500c5016e0838135020e03ec009805b03ca01242d8818680b70044083401389f2077c07d85a90932017c024801307760efc54881230bbe24a2009c1df01f6004c02f8049035e016c049405f83be0212009c1df0ece017c0e480130ae607ec058817480bf077c03b876700be147c33f81fb023e15ac08881f5042e178412882db0bd1017e0ef80fb0b52004c0f4405b832a011405440539dfa142c780404b9f963f242858f96808b01140048022808b1ee4025403f892e04cc208808b06ba410429480f4806f016c3f5400980a60024005803702c20dfa01bc009007e00dc24886c2806f0024005803f02b6014c00e814f01f601140b282f304fe00dc05086430ace0bc43b1903302650116004800b02b6014c00e814f0cd602d407d825b0142159c01b80890f1a099413887bb2066049c1ca8122807f014c00e814f0cd6002405a800b01f601c40b280a104b6159c02f8045007e012440880890f1a09c481981c6807f03ec2b38053003a05840a780090016030433580b5020e05ec1ae803f012e2a3409284090145011607d866b001202d40058053003a017c0508161029e030432189270ace190c346804508120484051c97f0db1017e05085670c86184c24a80a300be1a3c13287bb0d0616ac28489710d1a01240bd407180e2002204ec27f013a0bc2044c5c30e760482029c0090a3a064c004805300e30bec025405380120d4c14b8c41009700840834009803a02bc02980fb0142012c2b980050012016e20881328013159c32180090115012e0f480af01f602842ea804b0236104447c83010f4a04e43c4909305a21d440ac8b5711021e040f2810506221a64083404b8bde012a029c0fb029e016c03880f7015e046c05085670dea1754208814d151a014a038c05b015e012a02dc14f011204cc2b9808b014203ec002856700b61d94841826501a61cec51a810680b7104430288cb13a204e4029d09316ad00260b3889904b60024083403f8baa0392003c3c101f500063778007009200fc00085df00ba06a2003c03f00020044377807900a60432000c105095e1474000855d0322001c378805a800f43c48ed800680b70414257851d000215740058071089a011c234400182fa041402d851d032212bc09e800b0a3a088c09490df11be0004074812d0b7a028209ec5a10aaa17ca02dc10500b60e6c28e819103661ce4421405b8a3a04140c8800b095e15743bd8593002e0e6c02d90fd000d00fe44281050eb600fc29f41298736013406f82a1076d04862ea812281cb15a40c18365001624d204ec4970275024e19e80a0810f2da42cc8b6680ef05dc2cc80fa80d701e40a340638c221bec2df405d8b5203ea02ac04900f2043200dc1fd0edd005600d80e508e200548468079214e19a431781430a0614141f1836d04321b4418f840d135500f64d48003135d0066270881c802b00542fe839a802b01e400a866901ca057c00c9087042201742818505044613fc0a08143216e015421289b300f226ac1eb82cf08523f047ba803d1e8d01563f48466802b03940af80150399006e2b9908d0cd2421c02e85cb041e03941f1801b04460ab42fe84710cd6018c0a1909b0a06007441d8079063e154c02a87cb16d1015629487cb00f20dac11f89dc80370394238815f211a005400d86690a0a02c403c831f0e8a05ac4d5402792161dba002c00500e6001407d864300d615cc0138093030a021c0bc81ca804f0014009c573024100160e885730b96024c00281a3054d00162b9809300ee0da40028177014200742ed85590e1a10440b6903101a604a2002c1d10ae601dc04981e50142009c02a8013055e00142a48174802715cc03b809303ca028401381d106a6004c04e856e80ab0c0c0b1402781f624a40bc82f91219004e050809301f6159c20a806b0ae61df41b482f3126e004c1ed805506fd004e00e818502a209fc3984005803a028407d807700d607940e8836906a6053c002828d002500163358093082a17d40028573004e05d2009c01d030a049c009813c812707442b9809280ef06ec335807d00d601da0e8c1d103aa04d451981d183a201ac2b985cb06fe1fa430441d180d60d2443c8077037701240424077803a15cc039817908a61eac3a8885701f62a9c486406b837601ac2e58077006e23dc0f1860880d706ec2e5801d01f619ac396806b006e07dc12d80a10c1211c40ec8acf0ba22ab43c6826914fe04ca0ddc57305b605d416d82e10ae60bac09a40c78706) (ReplayFast.packedGroup 6 0xcc57282b7162900ce00286ef00220f9c23a800500221bbc1f3802d210e007c33484df0a5a0d642a5803315c100b60078011003e02543c3400f800a0044007908703d9003e00780110bbe00b2007c005008a027c1cb80110a46003c2a8802d807e2c3a007c66f005a1e540074045800a421c0288011003e2b7c002805100420044576890f161604541eb8045000a124c33484df0a5a11543ac82d30e9e1d843b9831902e20072028c03f0bbe012600880791329011637783e6807f001400885990b52421c58a400f800a24ec1d68663008a0074876800e80770fa477a4031880a0fdc1f68ee6804f009c018803707fe014c75a4037a01e142c7d94031880a0fdc0674027804e10141fb8eee804f3c041ff9012804b3b6c7678ea9073e3ad200fc6ff0009004e23d80d080230014846803f000a015403f80130e0604ac0088079006e006c0248031004e007c012815700ce04fc0b4805714ae1fa42e4859100760144225805914c9015e018803700aa055c1bb403b806e006c02481730076238c2d388e0803f001403f801300ae007c0324057800a015418b8049002200c4013807f006e015c1e485c906ee001403f83c9088a19ea02bc055062e00c401b801b14ae0dda02ad08700090096012801380aa004c26f80310295004e002801b009201e403f8011006e004c0188145020a046402b89e316ae07042c340578092015c36f826f0199015e06c81bd11c1015600d804900f200dc02a8005009201e403f801b135626bc27089a880ab26bc37489aa808b06c4233403f8022004c1bd403b8022004c1bd8049017a05cc03c88e6806f004c0088049077100c650a8004804342340024013800a423400d800500fe1a54082801280371bbc002401380f200440248305134a03ac4d7830f1351001e3348005807e008400d8031000e004c01b8057000a049c0db865506cd00160028056806f03ec2d880310042015407d85b1003600ec0708049006d0016002803b8376011407d80310c86001c009819b05aa069a002c0fb0b62190c01880070026015c01d800501da0b5402f405781f616c4018802100ab04040248856807f03ec2d8802100aa016c0228057007600fc08080fd03de01241f3405780aa00c402d8045014a008400d80fb0c86001c0098127023606dc038403f80aa00c402d8045014a00fc07d40558062001402d403b81f60efc01880a50036190c23a803a806f006c0188928804300840228055020e00c40028045014a006c07d803703de24a401fc3bf012500de0188005038500860dd81070042017200dc01b01f6190c0188007002600dc02b801d00c605e401f80cd039e018201fc063007e00c401b806302f2001c009805701f6190c42b80bf054901c6273844080c700dc02a4057806e00c402b800500bb01740794057806e015407d81c3000e00dc009827f020e07bc0038031014a190c02b80a1000e004c01881a7014a147c00e852f1432175c2e48481086625ac4284037806e001c2da8106806f0114010803103320c140038013034e215c055803680c31eac16984c6806f018407d401b806e001c00d8031008a02ac00980fb060a066401081a710ae018618e86be80370154083801b0039015e32187ab0e2a140445486a3020a0eec03883128037001c009803100aa069c297849700ba03cc00281c302f209fc07d801b011607bc03086430d6e461410f83c5067606941c48371016e0e84232821d13960a3c2de832f011a015a02ec007002600c402a81a7065a02ac00e8aeb00350156003803100f2012484780e7033a015400e405b806202aa02ac00700260374575810c807f00c40038013034d00ee0038013081a023c21b403180620172003c0fb0b52001a018c5df0109001e04281e90bbe001a006c02900f9001e00381ab014200fc01d80550ede1754031879902f2016c055803f000e05e40aa800d006210ec066406380aa01242db80d680ab00ec01f806300e601d402a894c80eb00ec03180a10c8a175401f80ed01e608bc13e836f0e4a185419f8153003901ce05080ed00e61754055805b82121914115826b00b603ea039c0a101de097400e4063807e018c024801b00c6012401d8107007e001c00680a50062042421d813a80c702842ea8007007e00ec322800d014a1a743c98031045609ac0ae85f907ee16dc20087d101b9017e06e8049034d00fe022808b000e03cc01b8419003a097405040378376041a003c1bb020e022c01b805f000e070c01f80fa806f017c01b808b037603cc018890d120a0bfc0d3405f800a03cc0dd808b06ba001c3be90a5232a0bd41ae857d04b605d454380fb03ca024a01bc1bb121a06ec01b8106807f0984050403781160d7400381bb0efa0084115826b006e1e0400e4007800e00ee0dd890c806f042400d4033a1321f42013c66b00f2471c3a280c2801314bc5b44005803a009c0a780a1001a00cc01b8009000a14c412d804901f6043c2d880e08013002401d4037801200dc01dc0c506c2022a01bc00d0cd6020407d8643004e053c0198037009200ec2d88100807714ac3ae4037892e125409d8013020500ce013814f01f6028400680090cd6041c0bc8033006e0204482852b13da243201bc643006e12544864037924e04ca019c10701f6028400686430cd6004c3968073007e031c06640278142)) (q (ReplayFast.packedGroup 6 0x2c00d801f0002137c001802d0012004c296800d0782005400c85c907ae0d2c22a874f04da24743de80250d7e01a4018400d8a5a19944ba87b308e20d8c1eb8423002d002600384df00220f9c011801d0a5a0f5c55540038002001402a8007005e002c00d801100060f0400483e70192001c26f80110a5a19944ba87b308e20d7c1eb8423142100261ae8007000a000c1e0802f00aa137c4ba80c880070014003802f003600445b38b7d15360d740014005800e00bc00d801f16ae001401580110636001c26f8b5315260d7408e82d50b922d0a002c01f00362d5c02a8007005e137c5a98b5b069e2d7a000c055000a008400d800700f200dc017803307ae11640048011000e00bc019800d001e000403c80af006a18da004c011000e00bc019800d001e000426f8029077a2a92002c0210036001c0a18027000a0022013c223109212240044021800e003400384df002201e40078027004200bc2778032806f01e44d9402980f2269a013c07913610086013802106c22362013c35d06ca009a00ac02b07820ef40144005802a0012000c001063d00d6000874480630004527402f89fe0012016c001019900ae00080d8805300045ed402780022372012c0011289008e0008ac2804300044cc401d80022b0200cc0011819005e0008a468027000459b400d8a060012004c0050012007c006908716b50036004801f0b322d62004c005002200248438a9b0b322a72004c005210e001400484e3002600341ae86450dde167c1528b7e80130024009c0050026421c010808680270014271800d06ba191425186ef0026005c1528b82802f001437784e3001a0d740088423002e2df451282e8802f0bfc0064013800a1bbc03c803c801f01e44d4400d800a421c0008b390b32000459d4009800a423402a80228003005c009801d07822e2c0028013003a0f04000800d14d6423402a80230012003c307847b0c8e006200ec00500020034535908d004a015400e8022804b005c0134013802e007c02a8013004a31bc2cc8c68804f007c5af4025800a423402a80230002004c0068a6b003b001423d801f002200240f0800f0c8e19a426f881c80270014000800d14d6005c8468055001219a426f90a70c9e004c00e89851552258200ec055003a008e2cf8b68803b001402a8009001e19a426f87d10b3e09ac04d88fc8027001400090a70c9e00345358017211a015400786470cd2137c183874f0ea21dc4009847b152e02e42a5401397222aa45b64001800a003c004801b096a0d9400f8b570002423433484df0025005e2ef800c802710ec28683c11901003600280790dde26bc002800d00f20154004800f0cd2137c00f89a91366236c22c852d07ae1d1c48e400d800a01e484689aa80030004004800f003e2d5c08484b48017194c32a8b688013008c004801b09120014005839b0012071400d8137004601e4846800d136e004c41680050cd2004409f8203000a04c4446807902de09e414f8291075a062401280911e2e3cbc785839f1e710036002839b001604dc00481c5002e4234008807902de007c3348383210e0b5c0be8697027e055c03683810062003401d8eea801b0fd47a88035005d002e0028027004600341cd82d700520e5c846800b052604a40c5818d028a06d407f835308cd002e0028669072e0034013802b027e008c004800b07360b5c0b78079003e0f242448383003900ae0cb818f028a02b40c04027800a0e6c00682dd05ae0e5c33481430446057c01681970c020d240c0400d800a00241cb839b0cd2003402380e30286063c5318082801b001401183970736002400686ef211a009c4a382ed003e0f240b7838321821bb44df8079003b26dc1f080130039009e00b80230012006c24483970736003400f83c9000a05f4846801b210e08840b7866907061a5c09f802707ee0ffc015402f817623c40d08f8c80573c0474f8ebf0342032c0df86e7057601aa013c00f070600740138e9b1d8a3bbc75c80410342151c201824703de0d12013c027007200d4793402781aa0fbc03786a90476009c0ab8fc0804f23c40978f86803b3bac7e18f850b763f7200bc005002e0e5c84681170165003606f80a7002e013c002908d01650026002800d0a460e5c0118011003e19a4377809f008a05f401f8a57036227e40a1801d00120824021802680130014022817d072e00fc0d88523003a19a44fc81430dde008c52b9087003e0024109802f004f20dc8768026801300143348523072e00fc4fc81430362064c0229087211a055c377802314ae05f4015843f088603c402680090f36036c2bf810a805700143348523072e00fc4fc81430362064c0229087211a055c01185e9036a1bbc52b817d04420e6c006838502de0e0c3f383ad089e03c40048049005600940258233006d00fe01f80048093012406780d507de3f6c7c18fb100720d32024c3f907ca3bcc2858eb2808b0014006839b004620e401fc6ef015e119a011c023000a42342ef803380f226aa016c2230de5008e00286ef0ae6429c01185df210e083c0088203005a08f400f8427007900b600283970bbe15cc33482230286298c4f981ad08cd003e00280210022012484385df001e2da42cf8af0801f0014008800f0092177c843802d15ae167c569402d800a004437783e7005a421c00f866909be) (q (ReplayFast.packedGroup 1 0xbc043801b0002001402a8007005e002c03d800709be14b4001834f07ae1ecc1e08b8a80072e1c00384df0782199423d8b908003001402a8007005e) (ReplayFast.packedGroup 0 0x700aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34965 : (runProg 6 (evenMask 217) (s34965,get4 s34965 0) p34965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h52 h54 h63 h64 h76 h80 h87 h91 h94 h100 h103 h109 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34965 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4248,Z7772,(R u1 Z3 1)⟩,⟨Z907,(R (R Z5193 u27 27) u91 91),Z907,Z907⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z5629 u109 109),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6432,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4535,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5300 u114 114),Z1082,Z1082⟩,⟨Z2070,(R Z5796 u114 114),Z2070,Z2070⟩,⟨(R u63 Z3231 63),Z6661,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4935,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5397 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2281 76),Z5980,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3527,Z6875,Z3527,Z3527⟩⟩,⟨⟨(R Z676 u46 46),(R Z5045 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z5490 u27 27) u91 91) u117 117),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨Z2655,Z6202,Z2655,Z2655⟩,⟨Z3782,Z7222,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4320 u27 27) u91 91),Z7847,(R u65 Z26 65)⟩,⟨Z970,(R (R Z5213 u27 27) u91 91),Z970,Z970⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z5712,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2950 121),Z6484,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z293,(R (R Z4627 u109 109) u114 114),Z293,Z293⟩,⟨Z1118,(R (R Z5324 u27 27) u91 91),Z1118,Z1118⟩,⟨(R u121 Z2125 121),(R (R Z5823 u109 109) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3341,Z6730,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z482 76),(R (R (R Z4958 u27 27) u91 91) u109 109),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1407 28),(R (R Z5420 u27 27) u91 91),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2393 126),Z6016,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3585,(R Z6940 u80 80),Z3585,Z3585⟩⟩,⟨⟨(R u7 Z714 7),Z5086,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z5513 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2673 52),Z6264,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3866,Z7325,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4360 u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z987 28),(R Z5239 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1959,Z5744,Z1959,Z1959⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6570,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4667,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z5346 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z5850,Z2196,Z2196⟩,⟨Z3413,(R Z6792 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z581 76),(R Z4983 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1471 u61 61),(R (R Z5441 u27 27) u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2454,Z6072,Z2454,Z2454⟩,⟨Z3666,Z7001,Z3666,Z3666⟩⟩,⟨⟨(R Z780 u12 12),Z5108,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1726 36),(R Z5559 u109 109),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6320 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z3914 u27 27) u91 91),(R Z7461 u80 80),(R (R Z3914 u27 27) u91 91),(R (R Z3914 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4416,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5278,Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z5771,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 (R u28 Z3091 28) 52),Z6616,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩,⟨⟨(R u71 Z364 71),Z4911,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1224,Z5377,Z1224,Z1224⟩,⟨Z2243,Z5906,Z2243,Z2243⟩,⟨Z3458,Z6849,Z3458,Z3458⟩⟩,⟨⟨Z628,Z5026,Z628,Z628⟩,⟨(R u62 Z1516 62),(R (R Z5471 u27 27) u91 91),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6126,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3735,(R Z7071 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z854 65),(R Z5157 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5608,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u63 Z2840 63),Z6380,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨(R (R Z4195 u27 27) u91 91),Z7582,(R (R Z4195 u27 27) u91 91),(R (R Z4195 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4275,Z7798,(R u1 Z12 1)⟩,⟨(R Z915 u114 114),Z5199,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1871,Z5635,Z1871,Z1871⟩,⟨(R (R Z2930 u116 116) u128 128),Z6446,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z247,Z4555,Z247,Z247⟩,⟨(R Z1098 u54 54),(R Z5308 u117 117),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5802 u114 114),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6680,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z459,Z4942,Z459,Z459⟩,⟨(R u28 Z1291 28),Z5401,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2306,Z5988,Z2306,Z2306⟩,⟨Z3534,Z6911,Z3534,Z3534⟩⟩,⟨⟨Z685,(R Z5052 u117 117),Z685,Z685⟩,⟨(R u28 Z1611 28),(R (R (R (R Z5495 u27 27) u91 91) u114 114) u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2660 u116 116),Z6212,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3805,Z7273,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4336 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 Z974 52),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1928,(R Z5721 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2954 121),Z6502,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z297,(R Z4632 u109 109),Z297,Z297⟩,⟨(R Z1126 u94 94),Z5330,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2157 u46 46),(R (R Z5828 u109 109) u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3355,Z6759,Z3355,Z3355⟩⟩,⟨⟨Z491,(R (R Z4963 u27 27) u91 91),Z491,Z491⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R (R Z5426 u27 27) u91 91),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2402,Z6028,Z2402,Z2402⟩,⟨Z3595,Z6953,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5092 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5519,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6280,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,⟨Z3875,Z7338,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4369,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z997,(R Z5243 u117 117),Z997,Z997⟩,⟨Z1963,(R Z5753 u109 109),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6580,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4684 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1195,Z5350,Z1195,Z1195⟩,⟨Z2212,(R (R Z5857 u114 114) u117 117),Z2212,Z2212⟩,⟨Z3427,Z6806,Z3427,Z3427⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z4988,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1487,(R (R Z5457 u27 27) u91 91),Z1487,Z1487⟩,⟨Z2472,Z6082,Z2472,Z2472⟩,⟨Z3677,Z7010,Z3677,Z3677⟩⟩,⟨⟨(R u1 Z814 1),Z5120,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5564 u109 109),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 Z2812 126),(R Z6334 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4063 u27 27) u91 91),(R Z7474 u80 80),(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4447 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5285 u109 109),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5776 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6628,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z387,Z4918,Z387,Z387⟩,⟨Z1228,(R Z5382 u109 109),Z1228,Z1228⟩,⟨Z2248,Z5950,Z2248,Z2248⟩,⟨Z3472,Z6857,Z3472,Z3472⟩⟩,⟨⟨(R Z649 u109 109),(R Z5031 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1553,(R (R Z5476 u27 27) u91 91),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6144,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3741,(R Z7077 u80 80),Z3741,Z3741⟩⟩,⟨⟨Z875,(R (R Z5166 u109 109) u114 114),Z875,Z875⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5612,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6390,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z4203,Z7631,Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4299 u117 117),Z7808,(R u1 Z17 1)⟩,⟨(R Z941 u27 27),Z5203,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1879,(R Z5640 u114 114),Z1879,Z1879⟩,⟨(R u57 Z2939 57),Z6460,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z268,Z4582,Z268,Z268⟩,⟨Z1103,(R (R Z5316 u27 27) u91 91),Z1103,Z1103⟩,⟨Z2083,(R Z5807 u117 117),Z2083,Z2083⟩,⟨Z3321,Z6706,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z470 76),Z4947,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1305,(R Z5406 u114 114),Z1305,Z1305⟩,⟨(R (R Z2318 u46 46) u61 61),Z6000,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3548,Z6923,Z3548,Z3548⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5065 u109 109),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u28 Z1623 28),(R (R Z5500 u27 27) u91 91),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2664 u116 116),Z6232,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3823,(R Z7295 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4344 u27 27) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z978 28),Z5225,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1946 u46 46),(R Z5727 u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2958 121),Z6510,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4636 u109 109) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z5334 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,(R (R Z5833 u109 109) u117 117),Z2180,Z2180⟩,⟨Z3375,Z6771,Z3375,Z3375⟩⟩,⟨⟨(R (R Z516 u12 12) u27 27),Z4969,(R (R Z516 u12 12) u27 27),(R (R Z516 u12 12) u27 27)⟩,⟨Z1450,(R (R Z5433 u27 27) u91 91),Z1450,Z1450⟩,⟨(R u63 Z2415 63),(R Z6044 u80 80),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3611,Z6973,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5096 u27 27) u91 91) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z5540,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 (R u36 Z2682 36) 52),(R Z6296 u80 80),(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩,⟨Z3879,Z7370,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4389 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5263,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1971,Z5759,Z1971,Z1971⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6592,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4703,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1205,(R Z5367 u114 114),Z1205,Z1205⟩,⟨Z2223,Z5866,Z2223,Z2223⟩,⟨Z3445,Z6815,Z3445,Z3445⟩⟩,⟨⟨Z606,(R Z5013 u109 109),Z606,Z606⟩,⟨(R Z1497 u94 94),(R (R Z5462 u27 27) u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2479 u64 64),Z6092,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3710,Z7017,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z830 1),(R Z5140 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1763 u114 114),Z5578,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2825,Z6352,Z2825,Z2825⟩,⟨Z4103,Z7506,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4457,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5289 u109 109),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2030,(R Z5783 u117 117),Z2030,Z2030⟩,⟨(R u126 Z3198 126),Z6638,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4924,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1233 u87 87),Z5387,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u36 Z2256 36),Z5960,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3500,Z6862,Z3500,Z3500⟩⟩,⟨⟨Z653,(R Z5036 u114 114),Z653,Z653⟩,⟨(R u63 Z1562 63),(R (R (R Z5481 u27 27) u91 91) u109 109),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u52 Z2576 52),Z6168,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3759,Z7112,Z3759,Z3759⟩⟩,⟨⟨Z884,(R Z5178 u114 114),Z884,Z884⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5618,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 Z2884 52),Z6408,(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨(R Z4223 u109 109),Z7657,(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4313 u27 27) u91 91),Z7823,(R u65 Z22 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z5208 u27 27) u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1894,(R Z5647 u117 117),Z1894,Z1894⟩,⟨(R u57 Z2946 57),Z6468,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z288,Z4603,Z288,Z288⟩,⟨Z1109,(R (R Z5320 u27 27) u91 91),Z1109,Z1109⟩,⟨(R u121 Z2112 121),(R (R Z5817 u109 109) u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3325,Z6719,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4952 u27 27) u91 91),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5412 u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2386 126),Z6008,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3569,Z6928,Z3569,Z3569⟩⟩,⟨⟨Z705,Z5075,Z705,Z705⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5506 u27 27) u91 91),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6248,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,⟨Z3833,(R Z7303 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4350 u27 27) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z983 52),(R Z5231 u117 117),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1951,Z5736,Z1951,Z1951⟩,⟨(R u121 Z2962 121),Z6520,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4651 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z5342,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,(R Z5840 u114 114),Z2187,Z2187⟩,⟨Z3385,(R Z6785 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z526 76),(R Z4975 u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1461,(R (R (R Z5437 u27 27) u91 91) u114 114),Z1461,Z1461⟩,⟨(R (R Z2449 u103 103) u109 109),Z6056,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3647,Z6977,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5100 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,(R Z5551 u109 109),Z1706,Z1706⟩,⟨(R u52 (R u36 Z2686 36) 52),(R Z6308 u80 80),(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩,⟨Z3883,(R Z7428 u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4396,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5271 u114 114),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1975,(R Z5765 u109 109),Z1975,Z1975⟩,⟨(R u121 Z3046 121),Z6608,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4905,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1220,Z5371,Z1220,Z1220⟩,⟨Z2238,Z5886,Z2238,Z2238⟩,⟨Z3452,Z6823,Z3452,Z3452⟩⟩,⟨⟨Z620,Z5018,Z620,Z620⟩,⟨(R u62 Z1509 62),(R (R (R Z5467 u27 27) u91 91) u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2501 u128 128),(R Z6110 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3718,(R Z7053 u80 80),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z847 65),(R Z5149 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,(R Z5600 u109 109),Z1791,Z1791⟩,⟨(R u63 Z2833 63),Z6370,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R (R Z4132 u27 27) u91 91),Z7536,(R (R Z4132 u27 27) u91 91),(R (R Z4132 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4524 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z5294 u117 117),Z1076,Z1076⟩,⟨Z2044,(R Z5791 u109 109),Z2044,Z2044⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6650,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4930,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),(R Z5392 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u76 Z2272 76),(R Z5970 u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3519,Z6866,Z3519,Z3519⟩⟩,⟨⟨Z658,Z5040,Z658,Z658⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R (R Z5485 u27 27) u91 91) u109 109),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u52 Z2620 52),Z6184,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3775,Z7164,Z3775,Z3775⟩⟩,⟨⟨Z895,Z5185,Z895,Z895⟩,⟨(R u36 Z1831 36),Z5623,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6422,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4235,Z7675,Z4235,Z4235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4255 u27 27) u91 91),Z7777,(R u1 Z4 1)⟩,⟨(R Z912 u114 114),Z5194,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1836 36),(R Z5630 u109 109),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6434,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z5301 u114 114),Z1088,Z1088⟩,⟨Z2071,(R Z5798 u117 117),Z2071,Z2071⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6664,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4937 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z5398,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2284 76),Z5982,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3530,Z6877,Z3530,Z3530⟩⟩,⟨⟨(R Z677 u46 46),(R Z5047 u117 117),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1606,(R (R Z5491 u27 27) u91 91),Z1606,Z1606⟩,⟨Z2656,Z6204,Z2656,Z2656⟩,⟨Z3783,Z7265,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4328 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,(R (R (R Z5214 u27 27) u91 91) u109 109),Z971,Z971⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z5715,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2951 121),Z6492,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z294,(R (R Z4628 u109 109) u114 114),Z294,Z294⟩,⟨Z1121,(R (R Z5325 u27 27) u91 91),Z1121,Z1121⟩,⟨Z2136,(R (R (R Z5824 u109 109) u114 114) u117 117),Z2136,Z2136⟩,⟨Z3351,Z6748,Z3351,Z3351⟩⟩,⟨⟨Z483,(R (R (R Z4960 u27 27) u91 91) u114 114),Z483,Z483⟩,⟨(R u28 Z1409 28),(R (R (R Z5423 u27 27) u91 91) u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2394 126),Z6018,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3586,(R Z6941 u80 80),Z3586,Z3586⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5088 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1677 1),Z5514,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6268,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,⟨Z3868,Z7326,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4362 u27 27) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 (R u28 Z988 28) 52),Z5240,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1960,Z5745,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6572,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4675 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,Z5347,Z1182,Z1182⟩,⟨Z2198,(R (R Z5853 u114 114) u117 117),Z2198,Z2198⟩,⟨Z3422,Z6793,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z587 76),Z4984,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1472 u61 61),(R (R Z5454 u27 27) u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2459,Z6074,Z2459,Z2459⟩,⟨Z3671,Z7003,Z3671,Z3671⟩⟩,⟨⟨Z782,Z5113,Z782,Z782⟩,⟨Z1729,(R Z5561 u109 109),Z1729,Z1729⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6324 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3918,(R Z7463 u80 80),Z3918,Z3918⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4435,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1034,(R Z5279 u114 114),Z1034,Z1034⟩,⟨(R u7 Z1987 7),Z5772,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6618,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4912,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1225,(R Z5378 u117 117),Z1225,Z1225⟩,⟨(R u36 Z2244 36),Z5910,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3469,Z6851,Z3469,Z3469⟩⟩,⟨⟨Z631,Z5027,Z631,Z631⟩,⟨(R u62 Z1518 62),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2507,Z6128,Z2507,Z2507⟩,⟨Z3737,(R Z7073 u80 80),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z856 65),Z5158,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u103 103),(R Z5609 u109 109),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2843 63),Z6382,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨(R (R Z4196 u27 27) u91 91),Z7597,(R (R Z4196 u27 27) u91 91),(R (R Z4196 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4279,Z7799,(R u1 Z13 1)⟩,⟨(R Z916 u114 114),(R Z5200 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1873,Z5636,Z1873,Z1873⟩,⟨(R u57 Z2933 57),Z6448,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z259,(R Z4559 u109 109),Z259,Z259⟩,⟨(R Z1100 u54 54),Z5310,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z5803 u114 114) u117 117),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3318,Z6688,Z3318,Z3318⟩⟩,⟨⟨(R Z461 u12 12),(R Z4944 u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1299 28),(R Z5403 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2310,Z5994,Z2310,Z2310⟩,⟨Z3545,Z6912,Z3545,Z3545⟩⟩,⟨⟨Z687,Z5054,Z687,Z687⟩,⟨(R u28 Z1612 28),(R (R (R Z5496 u27 27) u91 91) u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2661 u116 116),Z6216,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3806,Z7277,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4339 u27 27) u91 91) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z975 28),(R (R Z5219 u27 27) u91 91),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1931,Z5723,Z1931,Z1931⟩,⟨(R u121 Z2955 121),Z6504,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z298,(R (R Z4633 u109 109) u117 117),Z298,Z298⟩,⟨(R Z1127 u94 94),Z5331,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2159 u46 46),(R Z5829 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3357,(R Z6764 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z493,(R (R Z4964 u27 27) u91 91),Z493,Z493⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R (R Z5427 u27 27) u91 91) u117 117),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u63 Z2404 63),Z6032,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3596,Z6964,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5093 u27 27) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z5534 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2679 52),Z6281,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3876,Z7340,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4377,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5244,Z999,Z999⟩,⟨Z1965,Z5754,Z1965,Z1965⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6584,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4688 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1197,Z5363,Z1197,Z1197⟩,⟨Z2217,(R (R Z5858 u114 114) u117 117),Z2217,Z2217⟩,⟨Z3428,Z6811,Z3428,Z3428⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z4989,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1490,(R (R (R Z5458 u27 27) u91 91) u114 114),Z1490,Z1490⟩,⟨(R (R Z2475 u46 46) u64 64),Z6084,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3689,Z7011,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),(R Z5123 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u100 100),Z5569,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2813 126),(R Z6336 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4064 u27 27) u91 91),(R Z7480 u80 80),(R (R Z4064 u27 27) u91 91),(R (R Z4064 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨Z141,Z4451,Z141,Z141⟩,⟨Z1047,(R (R Z5286 u109 109) u114 114),Z1047,Z1047⟩,⟨(R u7 Z1995 7),(R Z5777 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6632,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4919,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u87 87),Z5383,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u36 Z2250 36),Z5954,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3488,Z6858,Z3488,Z3488⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5032 u109 109) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1555,(R (R (R Z5477 u27 27) u91 91) u117 117),Z1555,Z1555⟩,⟨(R u121 Z2547 121),Z6148,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,(R Z7079 u80 80),Z3754,Z3754⟩⟩,⟨⟨Z877,(R Z5170 u109 109),Z877,Z877⟩,⟨(R u36 Z1822 36),(R Z5613 u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6392,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨Z4211,Z7652,Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4303,Z7809,(R u1 Z18 1)⟩,⟨(R Z942 u27 27),(R Z5204 u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1885,(R Z5641 u114 114),Z1885,Z1885⟩,⟨(R u57 Z2940 57),Z6462,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z269,(R Z4591 u109 109),Z269,Z269⟩,⟨Z1105,(R (R Z5317 u27 27) u91 91),Z1105,Z1105⟩,⟨(R u57 Z2086 57),(R Z5811 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,Z6708,Z3322,Z3322⟩⟩,⟨⟨Z472,(R Z4948 u117 117),Z472,Z472⟩,⟨Z1313,(R Z5408 u117 117),Z1313,Z1313⟩,⟨(R (R Z2319 u46 46) u61 61),Z6002,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3550,Z6925,Z3550,Z3550⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5071,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5501 u27 27) u91 91),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2665,(R Z6236 u80 80),Z2665,Z2665⟩,⟨Z3827,(R Z7298 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4346 u27 27) u91 91) u114 114),Z35,Z35⟩,⟨(R u52 (R u28 Z979 28) 52),Z5226,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5728 u109 109) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6512,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4639 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),Z5337,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,(R Z5835 u109 109),Z2183,Z2183⟩,⟨Z3376,Z6772,Z3376,Z3376⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4970,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1455,(R (R Z5434 u27 27) u91 91),Z1455,Z1455⟩,⟨Z2423,Z6046,Z2423,Z2423⟩,⟨Z3620,Z6974,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5097 u27 27) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z5545 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 (R u36 Z2683 36) 52),(R Z6300 u80 80),(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,⟨Z3880,Z7372,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4390 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1019 u116 116),(R Z5264 u117 117),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1972,(R (R Z5762 u109 109) u114 114),Z1972,Z1972⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6600,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4711 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1206,Z5368,Z1206,Z1206⟩,⟨Z2224,(R Z5869 u117 117),Z2224,Z2224⟩,⟨Z3446,Z6817,Z3446,Z3446⟩⟩,⟨⟨Z609,Z5014,Z609,Z609⟩,⟨(R Z1498 u94 94),(R (R Z5464 u27 27) u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6100,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3712,Z7022,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z840 65),Z5141,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5581 u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2826,Z6356,Z2826,Z2826⟩,⟨Z4116,Z7509,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4461,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5290 u109 109),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u36 Z2035 36),(R Z5784 u117 117),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 Z3204 126),Z6640,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4927,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1235,Z5388,Z1235,Z1235⟩,⟨(R u36 Z2259 36),Z5962,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3501,Z6863,Z3501,Z3501⟩⟩,⟨⟨Z654,Z5037,Z654,Z654⟩,⟨(R u63 Z1568 63),(R (R (R (R Z5482 u27 27) u91 91) u109 109) u114 114),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2585 u54 54),Z6172,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3760,Z7142,Z3760,Z3760⟩⟩,⟨⟨Z885,(R Z5180 u114 114),Z885,Z885⟩,⟨(R u36 Z1827 36),(R Z5619 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 Z2885 52),Z6416,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨(R Z4224 u109 109),Z7661,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4315 u27 27) u91 91),Z7824,(R u65 Z23 65)⟩,⟨(R Z966 u87 87),(R (R Z5209 u27 27) u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1895,(R Z5648 u117 117),Z1895,Z1895⟩,⟨(R u57 Z2947 57),Z6472,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z289,(R Z4623 u109 109),Z289,Z289⟩,⟨Z1112,(R (R (R Z5321 u27 27) u91 91) u114 114),Z1112,Z1112⟩,⟨(R u121 Z2117 121),(R (R Z5819 u109 109) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z6723,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4953 u27 27) u91 91),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1339 u94 94),(R Z5413 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2388 126),Z6010,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3570,(R Z6937 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z707 7),Z5077,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5510,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u52 Z2670 52),Z6250,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3837,(R Z7304 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4352 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z984 28),Z5233,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1952,(R Z5738 u114 114),Z1952,Z1952⟩,⟨(R u121 Z2963 121),Z6522,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4655,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5343,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,(R Z5841 u114 114),Z2188,Z2188⟩,⟨Z3386,(R Z6786 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R Z545 u91 91),Z4976,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1464,(R (R Z5438 u27 27) u91 91),Z1464,Z1464⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6060,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3649,Z6979,Z3649,Z3649⟩⟩,⟨⟨(R Z754 u80 80),Z5105,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1712,Z5552,Z1712,Z1712⟩,⟨Z2731,(R Z6314 u80 80),Z2731,Z2731⟩,⟨Z3884,(R Z7440 u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4399 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z5273 u117 117),Z1023,Z1023⟩,⟨Z1976,(R Z5766 u109 109),Z1976,Z1976⟩,⟨(R u121 Z3047 121),Z6610,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4906 u27 27) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1221,(R Z5374 u109 109),Z1221,Z1221⟩,⟨Z2239,Z5890,Z2239,Z2239⟩,⟨Z3454,Z6824,Z3454,Z3454⟩⟩,⟨⟨Z621,Z5019,Z621,Z621⟩,⟨(R u62 Z1510 62),(R (R Z5468 u27 27) u91 91),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6112 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3719,Z7059,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z849 65),(R Z5151 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z5602 u114 114),Z1805,Z1805⟩,⟨(R u63 Z2836 63),Z6372,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4167 u114 114),Z7539,(R Z4167 u114 114),(R Z4167 u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4527,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z5296,Z1077,Z1077⟩,⟨(R u36 Z2047 36),(R (R Z5792 u109 109) u117 117),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3228 63),Z6652,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4931 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R (R Z5393 u109 109) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2274,(R Z5972 u80 80),Z2274,Z2274⟩,⟨Z3521,Z6868,Z3521,Z3521⟩⟩,⟨⟨Z663,(R Z5042 u114 114),Z663,Z663⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z5486 u27 27) u91 91) u109 109),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R u52 Z2623 52),Z6188,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3776,Z7166,Z3776,Z3776⟩⟩,⟨⟨Z901,(R Z5187 u117 117),Z901,Z901⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z5625 u109 109),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2908,Z6424,Z2908,Z2908⟩,⟨(R Z4239 u117 117),Z7701,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4256 u27 27) u91 91),Z7778,(R u1 Z5 1)⟩,⟨(R Z913 u114 114),Z5197,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5632 u114 114),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R Z2928 u128 128),Z6436,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4543,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1093,Z5304,Z1093,Z1093⟩,⟨Z2072,Z5799,Z2072,Z2072⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6672,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z440,Z4938,Z440,Z440⟩,⟨Z1288,(R Z5399 u117 117),Z1288,Z1288⟩,⟨(R u76 Z2287 76),Z5984,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3531,Z6892,Z3531,Z3531⟩⟩,⟨⟨(R Z678 u46 46),Z5048,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1607 28),(R (R Z5492 u27 27) u91 91),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2658,Z6206,Z2658,Z2658⟩,⟨Z3801,Z7267,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4332 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z972 28),(R (R Z5215 u27 27) u91 91),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1924,(R Z5717 u109 109),Z1924,Z1924⟩,⟨(R u121 Z2952 121),Z6498,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z295,(R Z4630 u109 109),Z295,Z295⟩,⟨(R Z1123 u94 94),Z5327,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,(R (R Z5825 u109 109) u114 114),Z2145,Z2145⟩,⟨Z3352,(R Z6749 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z485,(R (R Z4961 u27 27) u91 91),Z485,Z485⟩,⟨(R u28 Z1412 28),(R (R Z5424 u27 27) u91 91),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2396 u109 109),Z6020,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3589,(R Z6943 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5089 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1678 1),(R Z5517 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6272,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩,⟨Z3873,Z7334,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4363 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u52 Z989 52),(R Z5241 u114 114),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1961,(R Z5748 u117 117),Z1961,Z1961⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6576,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R Z4679 u114 114) u117 117),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1187,(R Z5348 u117 117),Z1187,Z1187⟩,⟨Z2207,(R Z5854 u114 114),Z2207,Z2207⟩,⟨Z3424,Z6798,Z3424,Z3424⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z4985 u114 114),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1484,(R (R Z5455 u27 27) u91 91),Z1484,Z1484⟩,⟨Z2461,Z6076,Z2461,Z2461⟩,⟨Z3674,Z7006,Z3674,Z3674⟩⟩,⟨⟨(R Z783 u12 12),Z5117,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1743,(R (R Z5562 u109 109) u117 117),Z1743,Z1743⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6328 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3955,(R Z7464 u80 80),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4439 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R Z5281 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R Z5774 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6620,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4913 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1226,Z5379,Z1226,Z1226⟩,⟨Z2245,Z5918,Z2245,Z2245⟩,⟨Z3470,Z6852,Z3470,Z3470⟩⟩,⟨⟨Z646,(R Z5029 u109 109),Z646,Z646⟩,⟨(R u62 Z1519 62),(R (R Z5474 u27 27) u91 91),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2509 57),Z6136,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3738,(R Z7074 u80 80),Z3738,Z3738⟩⟩,⟨⟨Z864,Z5163,Z864,Z864⟩,⟨(R u36 Z1819 36),Z5610,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6384,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z4198,Z7599,Z4198,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4291 u114 114),Z7800,(R u1 Z15 1)⟩,⟨(R Z938 u27 27),Z5201,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1874,(R Z5638 u114 114),Z1874,Z1874⟩,⟨(R u57 Z2935 57),Z6452,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z261,Z4571,Z261,Z261⟩,⟨(R Z1101 u54 54),(R (R Z5313 u27 27) u91 91),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5804 u114 114),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3319,Z6690,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z467 76),Z4945,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1300 28),(R (R Z5404 u114 114) u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2313,Z5996,Z2313,Z2313⟩,⟨Z3546,(R Z6917 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z696,Z5057,Z696,Z696⟩,⟨Z1614,(R (R (R Z5497 u27 27) u91 91) u114 114),Z1614,Z1614⟩,⟨(R Z2662 u116 116),Z6218,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3808,Z7284,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4340 u27 27) u91 91) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,(R (R Z5220 u27 27) u91 91),Z976,Z976⟩,⟨Z1937,(R Z5725 u109 109),Z1937,Z1937⟩,⟨(R u121 Z2956 121),Z6506,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4634 u109 109) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u94 94),(R Z5332 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2161 u46 46),(R Z5830 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3372,Z6766,Z3372,Z3372⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4966,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1447,(R (R Z5429 u27 27) u91 91),Z1447,Z1447⟩,⟨(R u63 Z2407 63),Z6036,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3609,Z6965,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5094 u27 27) u91 91) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5537,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6284,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,⟨Z3877,Z7342,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4383,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1002,Z5245,Z1002,Z1002⟩,⟨Z1966,(R Z5757 u117 117),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6588,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4695 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1200,(R Z5365 u109 109),Z1200,Z1200⟩,⟨Z2220,(R Z5860 u114 114),Z2220,Z2220⟩,⟨Z3441,Z6812,Z3441,Z3441⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5008 u117 117),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R Z1495 u94 94),(R (R Z5459 u27 27) u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6086,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3707,Z7015,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z823 1),Z5125,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5575 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u126 Z2818 126),(R Z6340 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4087,(R Z7487 u80 80),Z4087,Z4087⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4453 u117 117),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1049,(R Z5287 u109 109),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R Z5779 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6634,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4921,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1231 u87 87),(R Z5384 u114 114),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u36 Z2253 36),Z5956,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3489,Z6859,Z3489,Z3489⟩⟩,⟨⟨(R Z651 u109 109),(R Z5033 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1556,(R (R Z5478 u27 27) u91 91),Z1556,Z1556⟩,⟨(R u121 Z2548 121),Z6152,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,Z7092,Z3756,Z3756⟩⟩,⟨⟨Z879,(R Z5172 u114 114),Z879,Z879⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5615,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6400,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z4215,Z7655,Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4307,Z7812,(R u65 Z20 65)⟩,⟨(R Z943 u27 27),Z5205,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1888,(R Z5643 u117 117),Z1888,Z1888⟩,⟨(R u57 Z2941 57),Z6464,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z270,Z4595,Z270,Z270⟩,⟨Z1106,(R (R Z5318 u27 27) u91 91),Z1106,Z1106⟩,⟨(R u57 Z2089 57),(R Z5812 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,Z6714,Z3323,Z3323⟩⟩,⟨⟨Z476,Z4949,Z476,Z476⟩,⟨Z1322,Z5409,Z1322,Z1322⟩,⟨(R (R Z2320 u46 46) u61 61),Z6004,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3566,Z6926,Z3566,Z3566⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5073 u27 27) u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5503 u27 27) u91 91) u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u52 Z2667 52),Z6240,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3829,(R Z7301 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4347 u27 27) u91 91) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z980 52),(R Z5227 u109 109),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5729 u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z6516,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4642 u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),Z5338,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,(R Z5838 u114 114),Z2185,Z2185⟩,⟨Z3382,Z6774,Z3382,Z3382⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4971 u109 109),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1458,(R (R (R Z5435 u27 27) u91 91) u109 109),Z1458,Z1458⟩,⟨Z2434,Z6048,Z2434,Z2434⟩,⟨Z3644,Z6975,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5098 u27 27) u91 91) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z5548,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2684 52),(R Z6304 u80 80),(R u52 Z2684 52),(R u52 Z2684 52)⟩,⟨Z3881,(R Z7417 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4392 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5266,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1973,(R Z5763 u109 109),Z1973,Z1973⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6602,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4714 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1207,(R Z5369 u117 117),Z1207,Z1207⟩,⟨Z2233,Z5874,Z2233,Z2233⟩,⟨Z3447,Z6821,Z3447,Z3447⟩⟩,⟨⟨Z615,(R Z5015 u114 114),Z615,Z615⟩,⟨(R u62 Z1504 62),(R (R (R Z5465 u27 27) u91 91) u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2485,Z6104,Z2485,Z2485⟩,⟨Z3713,Z7024,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z843 65),(R Z5142 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5584,Z1765,Z1765⟩,⟨(R u63 Z2827 63),Z6360,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4123,Z7516,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4519,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1074 u117 117),(R Z5292 u114 114),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u36 Z2041 36),Z5786,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 Z3205 126),Z6642,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4928,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R Z5390 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2269,Z5964,Z2269,Z2269⟩,⟨Z3503,Z6864,Z3503,Z3503⟩⟩,⟨⟨Z655,(R Z5038 u117 117),Z655,Z655⟩,⟨(R Z1574 u27 27),(R (R (R Z5483 u27 27) u91 91) u109 109),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2613,(R Z6176 u80 80),Z2613,Z2613⟩,⟨Z3762,Z7145,Z3762,Z3762⟩⟩,⟨⟨Z891,(R Z5181 u114 114),Z891,Z891⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5621 u117 117),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2888,Z6418,Z2888,Z2888⟩,⟨Z4227,Z7672,Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4316 u27 27) u91 91),Z7826,(R u65 Z24 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z5211 u27 27) u91 91),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1897,Z5650,Z1897,Z1897⟩,⟨(R (R u57 Z2948 57) u61 61),Z6476,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z290,(R Z4624 u109 109),Z290,Z290⟩,⟨Z1114,(R (R Z5322 u27 27) u91 91),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z5820 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3331,Z6725,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4955 u27 27) u91 91),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5415,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2390 126),Z6012,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3581,(R Z6938 u80 80),Z3581,Z3581⟩⟩,⟨⟨(R u7 Z710 7),(R Z5080 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z5511,Z1659,Z1659⟩,⟨(R u52 Z2671 52),Z6252,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3854,Z7314,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4354 u27 27) u91 91) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 (R u28 Z985 28) 52),Z5236,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1954,(R Z5740 u114 114),Z1954,Z1954⟩,⟨(R u121 Z2964 121),Z6524,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4659 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R Z5344 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,(R Z5847 u117 117),Z2189,Z2189⟩,⟨Z3388,(R Z6787 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z574 76),Z4977,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1469 u61 61),(R (R (R Z5439 u27 27) u91 91) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6068,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3661,Z6981,Z3661,Z3661⟩⟩,⟨⟨Z774,Z5106,Z774,Z774⟩,⟨(R u36 Z1723 36),(R Z5553 u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2735,(R Z6316 u80 80),Z2735,Z2735⟩,⟨Z3885,(R Z7453 u80 80),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4405 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,Z5275,Z1025,Z1025⟩,⟨(R u7 Z1981 7),(R Z5768 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3058 121),Z6612,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4908,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,Z5375,Z1222,Z1222⟩,⟨Z2241,(R Z5894 u80 80),Z2241,Z2241⟩,⟨Z3455,Z6833,Z3455,Z3455⟩⟩,⟨⟨Z623,(R Z5021 u109 109),Z623,Z623⟩,⟨(R u62 Z1513 62),(R (R (R Z5469 u27 27) u91 91) u117 117),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6120,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3722,Z7064,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z851 65),Z5152,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5604 u117 117),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2837,Z6374,Z2837,Z2837⟩,⟨(R Z4168 u114 114),Z7541,(R Z4168 u114 114),(R Z4168 u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4528,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5298 u114 114),Z1079,Z1079⟩,⟨(R u36 Z2048 36),(R Z5793 u109 109),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3229 63),Z6656,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4932,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5394 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u76 Z2275 76),Z5974,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3522,Z6869,Z3522,Z3522⟩⟩,⟨⟨Z664,(R (R Z5043 u114 114) u117 117),Z664,Z664⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R (R Z5488 u27 27) u91 91) u114 114),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2629,Z6192,Z2629,Z2629⟩,⟨Z3778,Z7171,Z3778,Z3778⟩⟩,⟨⟨Z902,(R Z5188 u117 117),Z902,Z902⟩,⟨(R u36 Z1833 36),(R (R Z5626 u109 109) u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2914,Z6428,Z2914,Z2914⟩,⟨(R Z4240 u117 117),Z7769,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4271,Z7791,(R u1 Z6 1)⟩,⟨(R Z914 u114 114),Z5198,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u52 (R u36 Z1838 36) 52),(R Z5634 u117 117),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6440,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4548,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1097,(R Z5307 u117 117),Z1097,Z1097⟩,⟨Z2076,Z5800,Z2076,Z2076⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6674,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z458,Z4939,Z458,Z458⟩,⟨(R u28 Z1289 28),Z5400,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R Z2289 u100 100),Z5986,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3533,Z6905,Z3533,Z3533⟩⟩,⟨⟨Z683,(R Z5051 u117 117),Z683,Z683⟩,⟨Z1609,(R (R (R Z5494 u27 27) u91 91) u114 114),Z1609,Z1609⟩,⟨Z2659,Z6208,Z2659,Z2659⟩,⟨Z3803,Z7269,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4335 u27 27) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,(R (R (R Z5216 u27 27) u91 91) u114 114),Z973,Z973⟩,⟨Z1925,Z5720,Z1925,Z1925⟩,⟨(R u121 Z2953 121),Z6500,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z296,(R Z4631 u109 109),Z296,Z296⟩,⟨(R Z1124 u94 94),Z5329,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,(R (R Z5826 u109 109) u114 114),Z2151,Z2151⟩,⟨Z3353,Z6752,Z3353,Z3353⟩⟩,⟨⟨Z486,(R (R (R Z4962 u27 27) u91 91) u117 117),Z486,Z486⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R (R (R Z5425 u27 27) u91 91) u114 114),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2401,Z6026,Z2401,Z2401⟩,⟨Z3591,Z6951,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5091 u27 27) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z5518,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2677 52),Z6276,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3874,Z7337,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4364 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 (R u28 Z990 28) 52),Z5242,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1962,Z5750,Z1962,Z1962⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6577,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z334,(R Z4683 u114 114),Z334,Z334⟩,⟨Z1193,Z5349,Z1193,Z1193⟩,⟨Z2210,(R Z5855 u114 114),Z2210,Z2210⟩,⟨Z3425,Z6800,Z3425,Z3425⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4987 u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1485,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1485,Z1485⟩,⟨Z2463,Z6080,Z2463,Z2463⟩,⟨Z3675,Z7009,Z3675,Z3675⟩⟩,⟨⟨Z811,(R Z5119 u109 109),Z811,Z811⟩,⟨Z1756,(R Z5563 u109 109),Z1756,Z1756⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6332 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4059,(R Z7465 u80 80),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4443,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5283,Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R (R Z5775 u114 114) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6626,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4914,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1227,Z5380,Z1227,Z1227⟩,⟨(R u36 Z2247 36),Z5942,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3471,Z6856,Z3471,Z3471⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5030 u109 109) u114 114),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u62 Z1520 62),(R (R (R Z5475 u27 27) u91 91) u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2512 57),Z6138,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3739,(R Z7075 u80 80),Z3739,Z3739⟩⟩,⟨⟨Z873,(R Z5165 u109 109),Z873,Z873⟩,⟨(R u36 Z1820 36),(R Z5611 u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6386,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z4200,Z7615,Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4295,Z7803,(R u1 Z16 1)⟩,⟨Z940,(R Z5202 u114 114),Z940,Z940⟩,⟨Z1876,(R (R Z5639 u114 114) u117 117),Z1876,Z1876⟩,⟨(R u57 Z2936 57),Z6457,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z267,(R Z4575 u117 117),Z267,Z267⟩,⟨(R Z1102 u54 54),(R (R Z5314 u27 27) u91 91),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5805 u114 114),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3320,Z6700,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z469 76),(R Z4946 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1302 28),(R Z5405 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5998,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3547,Z6920,Z3547,Z3547⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5060,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u28 Z1618 28),(R (R (R Z5499 u27 27) u91 91) u117 117),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R Z2663 u116 116),Z6224,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3809,Z7286,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4343 u27 27) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z977 52),Z5222,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5726 u109 109) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6508,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4635 u109 109) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z5333,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u46 46),(R (R Z5832 u109 109) u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3373,Z6767,Z3373,Z3373⟩⟩,⟨⟨(R Z515 u12 12),Z4968,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1449,(R (R Z5432 u27 27) u91 91),Z1449,Z1449⟩,⟨(R u63 Z2413 63),Z6040,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3610,Z6966,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5095 u27 27) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z5538 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2681 52),Z6292,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3878,Z7367,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4387,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1008,(R Z5262 u114 114),Z1008,Z1008⟩,⟨Z1969,Z5758,Z1969,Z1969⟩,⟨Z3018,Z6589,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),Z4699,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1203,Z5366,Z1203,Z1203⟩,⟨Z2222,(R Z5864 u117 117),Z2222,Z2222⟩,⟨Z3443,Z6813,Z3443,Z3443⟩⟩,⟨⟨Z599,Z5010,Z599,Z599⟩,⟨(R Z1496 u94 94),(R (R (R Z5460 u27 27) u91 91) u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6090,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3708,Z7016,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z828 1),Z5138,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5577 u117 117),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2821 u114 114) u117 117),(R Z6348 u80 80),(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨(R Z4089 u109 109),Z7495,(R Z4089 u109 109),(R Z4089 u109 109)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4455 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1054,(R (R Z5288 u109 109) u117 117),Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z5780,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3197 126),Z6636,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4923,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u87 87),(R Z5386 u117 117),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2254,Z5958,Z2254,Z2254⟩,⟨Z3498,Z6860,Z3498,Z3498⟩⟩,⟨⟨Z652,(R Z5034 u109 109),Z652,Z652⟩,⟨(R u63 Z1557 63),(R (R Z5479 u27 27) u91 91),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u52 Z2563 52),Z6160,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3758,Z7101,Z3758,Z3758⟩⟩,⟨⟨Z882,Z5176,Z882,Z882⟩,⟨(R u36 Z1825 36),(R Z5617 u109 109),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2878,Z6404,Z2878,Z2878⟩,⟨(R Z4221 u109 109),Z7656,(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4308,Z7816,(R u65 Z21 65)⟩,⟨Z947,Z5206,Z947,Z947⟩,⟨Z1893,Z5644,Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6466,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z284,(R Z4599 u114 114),Z284,Z284⟩,⟨Z1108,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z5814,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3324,Z6715,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z477 76),Z4950,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5410,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2321 u61 61),Z6006,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3568,Z6927,Z3568,Z3568⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5074,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R Z5504 u27 27) u91 91) u117 117),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u52 Z2668 52),Z6244,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3830,(R Z7302 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4348 u27 27) u91 91) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,Z5228,Z982,Z982⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5730 u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6518,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4644 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5341,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,(R (R Z5839 u114 114) u117 117),Z2186,Z2186⟩,⟨Z3384,(R Z6781 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R Z519 u27 27),Z4972,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1459,(R (R Z5436 u27 27) u91 91),Z1459,Z1459⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6052,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3645,Z6976,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5099 u27 27) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z5549,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 (R u36 Z2685 36) 52),(R Z6306 u80 80),(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩,⟨Z3882,(R Z7425 u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4393,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5270,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1974,(R (R Z5764 u109 109) u117 117),Z1974,Z1974⟩,⟨(R u57 Z3032 57),Z6604,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4716 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1219,Z5370,Z1219,Z1219⟩,⟨Z2236,Z5878,Z2236,Z2236⟩,⟨Z3451,Z6822,Z3451,Z3451⟩⟩,⟨⟨Z618,(R Z5017 u117 117),Z618,Z618⟩,⟨(R u62 Z1507 62),(R (R Z5466 u27 27) u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2491,Z6108,Z2491,Z2491⟩,⟨Z3716,Z7026,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z845 65),Z5146,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1773 36),Z5599,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u63 Z2830 63),Z6368,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R (R Z4131 u27 27) u91 91),Z7531,(R (R Z4131 u27 27) u91 91),(R (R Z4131 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨Z194,(R Z4523 u109 109),Z194,Z194⟩,⟨(R (R Z1075 u87 87) u117 117),Z5293,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u36 Z2042 36),(R (R Z5790 u109 109) u114 114),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 Z3207 126),Z6644,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4929 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),(R (R Z5391 u109 109) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2271,Z5968,Z2271,Z2271⟩,⟨Z3505,Z6865,Z3505,Z3505⟩⟩,⟨⟨Z657,Z5039,Z657,Z657⟩,⟨Z1582,(R (R (R (R Z5484 u27 27) u91 91) u109 109) u117 117),Z1582,Z1582⟩,⟨(R u52 Z2619 52),Z6180,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3763,Z7149,Z3763,Z3763⟩⟩,⟨⟨Z892,Z5184,Z892,Z892⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5622,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 Z2897 52),Z6420,(R u52 Z2897 52),(R u52 Z2897 52)⟩,⟨(R Z4231 u114 114),Z7673,(R Z4231 u114 114),(R Z4231 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4319 u27 27) u91 91),Z7831,(R u65 Z25 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z5212 u27 27) u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z5709 u109 109),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z2949 121),Z6480,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z291,(R (R Z4625 u109 109) u114 114),Z291,Z291⟩,⟨Z1115,(R (R (R Z5323 u27 27) u91 91) u117 117),Z1115,Z1115⟩,⟨(R u121 Z2123 121),(R Z5821 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3335,Z6726,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4956 u27 27) u91 91),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1405 28),(R (R Z5418 u27 27) u91 91),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u126 Z2391 126),Z6014,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3583,(R Z6939 u80 80),Z3583,Z3583⟩⟩,⟨⟨(R u7 Z713 7),Z5081,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),Z5512,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6260,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,⟨Z3861,Z7324,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4356 u27 27) u91 91) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 Z986 52),Z5238,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1957,(R Z5741 u114 114),Z1957,Z1957⟩,⟨Z2965,Z6532,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z320 71),Z4663,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z5345,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,(R Z5848 u117 117),Z2194,Z2194⟩,⟨Z3412,(R Z6788 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z576 76),Z4981,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1470 u61 61),(R (R Z5440 u27 27) u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6070,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3663,Z6986,Z3663,Z3663⟩⟩,⟨⟨(R Z779 u12 12),(R Z5107 u109 109),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1724 36),Z5556,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2738,(R Z6318 u80 80),Z2738,Z2738⟩,⟨Z3886,(R Z7457 u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1027,(R Z5277 u109 109),Z1027,Z1027⟩,⟨(R u7 Z1984 7),(R Z5770 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z6614,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),Z4910,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1223,(R Z5376 u114 114),Z1223,Z1223⟩,⟨Z2242,Z5898,Z2242,Z2242⟩,⟨Z3456,Z6848,Z3456,Z3456⟩⟩,⟨⟨Z625,(R Z5025 u117 117),Z625,Z625⟩,⟨(R u62 Z1515 62),(R (R Z5470 u27 27) u91 91),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6124,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3733,(R Z7068 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z853 65),Z5155,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5606,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u63 Z2839 63),Z6376,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4180,Z7554,Z4180,Z4180⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4531 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1081,(R (R Z5299 u114 114) u117 117),Z1081,Z1081⟩,⟨Z2054,(R Z5794 u109 109),Z2054,Z2054⟩,⟨(R u63 Z3230 63),Z6660,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4933 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5395 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2278 76),Z5976,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3524,Z6874,Z3524,Z3524⟩⟩,⟨⟨(R Z675 u46 46),(R Z5044 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R Z5489 u27 27) u91 91),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨Z2632,Z6200,Z2632,Z2632⟩,⟨Z3780,Z7220,Z3780,Z3780⟩⟩,⟨⟨Z904,Z5190,Z904,Z904⟩,⟨(R u52 (R u36 Z1834 36) 52),(R (R Z5628 u109 109) u117 117),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2920,Z6430,Z2920,Z2920⟩,⟨Z4243,Z7771,Z4243,Z4243⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34965 ok34965)
