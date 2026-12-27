import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s34999 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771235328024) (lf 828747003898052630) (lf 90117)) (node (lf 125905692565667) (lf 8486367050803601473564) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 119852807929928) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 138003608305758) (lf 2007267) (lf 2007267))) (node (node (lf 79174032212100) (lf 12483387450) (lf 792723697592205344) (lf 79174032212100)) (node (lf 103915460010125) (lf 981886979388424232) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882121) (lf 1117012562409242714) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089087) (lf 6493992579054663139336) (lf 2089087) (lf 2089087))) (node (node (lf 1204243) (lf 119853881704459) (lf 882806693175001126) (lf 1204243)) (node (lf 2023591) (lf 94563771940908) (lf 2023591) (lf 2023591)) (node (lf 105784551419033653416149022) (lf 81372115107860) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 828743704692031500) (lf 3162407) (lf 3162407))) (node (node (lf 8043618172539877081226) (lf 123151745351704) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235375299) (lf 868438) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 138001058660388) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391835) (lf 5682272796012252938260) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138823) (lf 125353386082328) (lf 7969732112650693017622) (lf 1138823)) (node (lf 1035923583015338118) (lf 9371900838335818137628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1843407) (lf 1117015860944044104) (lf 1843407) (lf 1843407)) (node (lf 958549) (lf 630578721601978376) (lf 958549) (lf 958549))) (node (node (lf 3020038157) (lf 15033524320) (lf 118759604551712) (lf 3020038157)) (node (lf 11879702695) (lf 116554004594728) (lf 11879702695) (lf 11879702695)) (node (lf 136354476007636) (lf 1130480481410842632) (lf 136354476007636) (lf 136354476007636)) (node (lf 3318163) (lf 8781397851398063046664) (lf 3318163) (lf 3318163))) (node (node (lf 46731190542357) (lf 10469212184) (lf 7305703380186586021930) (lf 46731190542357)) (node (lf 9224218816401005428890) (lf 9150566939844758159404) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144036915530023070) (lf 1130500273559961622) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3457325) (lf 6125012663782550487052) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 139646433148952) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 136354743648356) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076604459) (lf 1130511269750145062) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 7453178241490100633620) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 85767678558219) (lf 7305793441184017317910) (lf 1409392645)) (node (lf 58827831877675) (lf 9371954881531346681884) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974726248130400632852) (lf 981901274113589332) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023655) (lf 6124994647185017716744) (lf 2023655) (lf 2023655))) (node (node (lf 385055) (lf 102261695397899) (lf 7305658340891777351716) (lf 385055)) (node (lf 35737416572945) (lf 1026943867054456872) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510733439179) (lf 1130511267736879112) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211535) (lf 891813890416492552) (lf 3211535) (lf 3211535))) (node (node (lf 10256777031044682629126) (lf 126450682626072) (lf 107764488405060) (lf 10256777031044682629126)) (node (lf 17114341535) (lf 139650460008506) (lf 17114341535) (lf 17114341535)) (node (lf 15369789635) (lf 1130500273828397082) (lf 15369789635) (lf 15369789635)) (node (lf 3473729) (lf 972854491231813644) (lf 3473729) (lf 3473729))) (node (node (lf 14966579355) (lf 864776894657396764) (lf 14966579355) (lf 14966579355)) (node (lf 48933166964745) (lf 981886980462428218) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324327) (lf 134701583761450) (lf 69826438324327) (lf 69826438324327)) (node (lf 3342703) (lf 6493992585651732906004) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1105927) (lf 9060401192) (lf 891797393312579610) (lf 1105927)) (node (lf 24741897609229) (lf 1035922479140667432) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 123152416637014) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 7305604282303086018568) (lf 1007675) (lf 1007675))) (node (node (lf 1695903) (lf 1026937269984591883) (lf 909828290805055524) (lf 1695903)) (node (lf 1466515) (lf 123156845821996) (lf 1466515) (lf 1466515)) (node (lf 6510321693) (lf 1130494775330652172) (lf 6510321693) (lf 6510321693)) (node (lf 3162395) (lf 8781541966586139164680) (lf 3162395) (lf 3162395))) (node (node (lf 50031738740763) (lf 15033171992) (lf 972885278631592004) (lf 50031738740763)) (node (lf 106115557171377) (lf 15435874376) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074083391570215076) (lf 16845832224) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391821) (lf 7969759128750899150860) (lf 3391821) (lf 3391821))) (node (node (lf 2617548835) (lf 116558702215196) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 981890278997311552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958065) (lf 138004682702958) (lf 1958065) (lf 1958065)) (node (lf 3375485) (lf 972878684514615316) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 94567060045848) (lf 693636812966674454) (lf 155659)) (node (lf 125355399856260) (lf 954848888547246108) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 7114244168) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 5460866824533992112136) (lf 2023651) (lf 2023651))) (node (node (lf 9664798854) (lf 589835) (lf 999889283538255904) (lf 9664798854)) (node (lf 8707655931444491223180) (lf 1144016568389681192) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769429) (lf 9371972933313251541088) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884832141406) (lf 7969732104954111623176) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 3422773267) (lf 1144034161448697946) (lf 999900283486847014) (lf 3422773267)) (node (lf 16644571321) (lf 94565114118188) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195727) (lf 1130496974890811412) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 7969660049559096819724) (lf 3309863) (lf 3309863))) (node (node (lf 51129505521691) (lf 136347495497752) (lf 51129505521691) (lf 51129505521691)) (node (lf 6778593349) (lf 125358956118106) (lf 6778593349) (lf 6778593349)) (node (lf 9076870067985174806694) (lf 1130512369127571492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539291) (lf 828744804740546580) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1204363) (lf 139647037456408) (lf 7305658333195195957270) (lf 1204363)) (node (lf 26940786663433) (lf 1116978477548617756) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 1117018059967332424) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 6124985639985762959368) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 15436177510) (lf 999906875724562464) (lf 95118293049477)) (node (lf 1433771) (lf 1117009263874179112) (lf 1433771) (lf 1433771)) (node (lf 16644833497) (lf 1103464381204840456) (lf 16644833497) (lf 16644833497)) (node (lf 3178761) (lf 7305676339897124077576) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670547) (lf 981870486713761816) (lf 101166479114282) (lf 117108525670547)) (node (lf 12953559213) (lf 9150611975841031946284) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 1130511268676403222) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244337) (lf 7231817308207136849932) (lf 3244337) (lf 3244337))) (node (node (lf 990895282651873420) (lf 1144034160575987736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217785703672605851654) (lf 139653412798566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288167125515646877738) (lf 1130522264866586662) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539301) (lf 738671705165398036) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630683653) (lf 1035913685262712860) (lf 7969885235038023893014) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 1116978477548781596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530437) (lf 9150593983432754987092) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264583272) (lf 7231799291609604079624) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187979) (lf 1144016569262653498) (lf 828755800930730020) (lf 1187979)) (node (lf 11215908654132681310224) (lf 1035953265466703912) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9224371956933029675210) (lf 1103500665089097736) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 101164197412872) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346069) (lf 94562832187416) (lf 1071965575314260038) (lf 48929945346069)) (node (lf 17114292399) (lf 119859653066816) (lf 17114292399) (lf 17114292399)) (node (lf 1035953273856082082) (lf 1130511268944838682) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162439) (lf 7305649320498383061004) (lf 3162439) (lf 3162439))) (node (node (lf 35736342749209) (lf 981870486713860124) (lf 35736342749209) (lf 35736342749209)) (node (lf 57729259970569) (lf 1116994970223198266) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324271) (lf 1130512369932877872) (lf 69826438324271) (lf 69826438324271)) (node (lf 3424627) (lf 828753600833699860) (lf 3424627) (lf 3424627)))) (node (node (node (lf 581639) (lf 136348502523944) (lf 6272631660065350516762) (lf 581639)) (node (lf 11068532859376786292772) (lf 12885426216) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 65427317907479) (lf 1144039658134208598) (lf 65427317907479) (lf 65427317907479)) (node (lf 1007725) (lf 738665108095631368) (lf 1007725) (lf 1007725))) (node (node (lf 1140957193) (lf 119856096297046) (lf 8191237164420267802660) (lf 1140957193)) (node (lf 12416606375) (lf 136350985551916) (lf 12416606375) (lf 12416606375)) (node (lf 15101305051) (lf 138001058463756) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 8191327221019652587528) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897477251082) (lf 16643981336) (lf 909835983359918150) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 14227783764) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 138002265882656) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 7969786150348663422988) (lf 3375445) (lf 3375445))) (node (node (lf 11476967587) (lf 125354795368476) (lf 11476967587) (lf 11476967587)) (node (lf 119860593516682) (lf 9150593972437638709312) (lf 119860593516682) (lf 119860593516682)) (node (lf 958563) (lf 134703328591940) (lf 958563) (lf 958563)) (node (lf 3473789) (lf 7969876226739257507860) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 102258473893899) (lf 891795194289324054) (lf 548883)) (node (lf 56628003266595) (lf 1035913683047874588) (lf 56628003266595) (lf 56628003266595)) (node (lf 1827023) (lf 1026940568519524424) (lf 1827023) (lf 1827023)) (node (lf 2056403) (lf 6051162634893771505672) (lf 2056403) (lf 2056403))) (node (node (lf 221195) (lf 14227767307) (lf 891803990382395424) (lf 221195)) (node (lf 1433647) (lf 116553870278696) (lf 1433647) (lf 1433647)) (node (lf 66526426865689) (lf 9150621013826612281444) (lf 66526426865689) (lf 66526426865689)) (node (lf 3187075) (lf 6494001586253917896712) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 125351439925259) (lf 7969885243834116915238) (lf 14161191059)) (node (lf 1414197357163462682) (lf 8412670155297269645356) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 140202833862815) (lf 1130514567077117972) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522857) (lf 675616912067182604) (lf 3522857) (lf 3522857))) (node (node (lf 10478164982626875818004) (lf 1035944469373550616) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125908377182341) (lf 139652607492186) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 134701181108260) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 8191029990041315360788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 10470088732) (lf 7305703369191469744150) (lf 1597587)) (node (lf 57727649128485) (lf 8486484144393913319452) (lf 57727649128485) (lf 57727649128485)) (node (lf 14295916739) (lf 136347495776328) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 7305577260705321746440) (lf 8523800679) (lf 8523800679))) (node (node (lf 774704907479523466) (lf 1138794) (lf 999907975236206624) (lf 774704907479523466)) (node (lf 1958063) (lf 126450683002920) (lf 1958063) (lf 1958063)) (node (lf 51133398212635) (lf 137997836353544) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293449) (lf 765686710423339016) (lf 3293449) (lf 3293449))) (node (node (lf 116558702747794) (lf 1144000075715018776) (lf 101166881767472) (lf 116558702747794)) (node (lf 1581243) (lf 9372062976718496792620) (lf 1581243) (lf 1581243)) (node (lf 15101321433) (lf 1130522263792844822) (lf 15101321433) (lf 15101321433)) (node (lf 3391803) (lf 738667307118886924) (lf 3391803) (lf 3391803))) (node (node (lf 2214846491) (lf 1117015860944044056) (lf 2214846491) (lf 2214846491)) (node (lf 1035941177349128326) (lf 954865381221662778) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742765) (lf 1103512761730449446) (lf 7315742765) (lf 7315742765)) (node (lf 3342697) (lf 101165002129428) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221568645) (lf 1116978478823964700) (lf 972859989864153110) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 837764092583575592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510599237829) (lf 1144030862041235540) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905708437720) (lf 8191029983444245594120) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1695889) (lf 119856096297032) (lf 765702103586127908) (lf 1695889)) (node (lf 106114751766673) (lf 136347495776296) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956382669815962) (lf 137997836943368) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162391) (lf 7969876220142187741192) (lf 3162391) (lf 3162391))) (node (node (lf 18143619751945) (lf 1026915279751708696) (lf 118759604682840) (lf 18143619751945)) (node (lf 1144019870952046750) (lf 12885770304) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 107598678076773038304280612) (lf 137999044902938) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293511) (lf 6494001588452941152268) (lf 3293511) (lf 3293511))) (node (node (lf 35736342700049) (lf 1144000075715117084) (lf 35736342700049) (lf 35736342700049)) (node (lf 99135754527523827993837576) (lf 1035933474257174592) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 17114718439) (lf 1130534360165761072) (lf 17114718439) (lf 17114718439)) (node (lf 3408249) (lf 7305676346494193844244) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1630343) (lf 11543863340) (lf 7453250302382673575962) (lf 1630343)) (node (lf 97318390292645) (lf 14630469672) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777753) (lf 136347495776342) (lf 1777753) (lf 1777753)) (node (lf 2056413) (lf 882780298318970888) (lf 2056413) (lf 2056413))) (node (node (lf 3288473609) (lf 7114244107) (lf 8191327236412815376420) (lf 3288473609)) (node (lf 2023609) (lf 864785691287486508) (lf 2023609) (lf 2023609)) (node (lf 15101304989) (lf 1130512367516958732) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 1071931485487693832) (lf 3522845) (lf 3522845))) (node (node (lf 120407060603027) (lf 105558888153112) (lf 999907975907491910) (lf 120407060603027)) (node (lf 13356277955) (lf 126458065109076) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 16845176864) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 7305793435686459179020) (lf 3490133) (lf 3490133))) (node (node (lf 12013854883) (lf 139648446742556) (lf 12013854883) (lf 12013854883)) (node (lf 5033730061) (lf 116554004594760) (lf 5033730061) (lf 5033730061)) (node (lf 974899) (lf 134703462809670) (lf 974899) (lf 974899)) (node (lf 3383707) (lf 891794097059708948) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 9060401176) (lf 6272631657866327261206) (lf 1138821)) (node (lf 10847144907794660253702) (lf 8265096193911231774748) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16040714443) (lf 1144034160575987784) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 7231754255613330292744) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 1138774) (lf 891809487940616224) (lf 1269899)) (node (lf 3154468903) (lf 125351037042728) (lf 3154468903) (lf 3154468903)) (node (lf 66526426767385) (lf 9372063008604333998182) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 7453232278088559411208) (lf 3252619) (lf 3252619))) (node (node (lf 12013756563) (lf 136348770959466) (lf 999890383721447462) (lf 12013756563)) (node (lf 103916399583387) (lf 981879282807259180) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008928926708908190) (lf 137998775877654) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260715) (lf 828744804203675660) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186389) (lf 123151745466392) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276495052932) (lf 136354475212896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500738601) (lf 1130496976098770982) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440993) (lf 6272586620770541846548) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 85771235688476) (lf 909828289865531414) (lf 872488965)) (node (lf 1400875) (lf 8412724189696705167388) (lf 1400875) (lf 1400875)) (node (lf 981901281160872082) (lf 116555346788436) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130791) (lf 666607518621007880) (lf 16712130791) (lf 16712130791))) (node (node (lf 385041) (lf 17046790270) (lf 118754235842592) (lf 385041)) (node (lf 35737416622121) (lf 1035947767908483112) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584825608357357895706) (lf 1130500272620437512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 8191147077034557440008) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 4832165912) (lf 1071953475720249392) (lf 1237015)) (node (lf 1581231) (lf 123157785346106) (lf 1581231) (lf 1581231)) (node (lf 6913040483) (lf 137999044313114) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 101164465258508) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 139646433312792) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 1026922976333332538) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941733) (lf 1130511270018580522) (lf 1941733) (lf 1941733)) (node (lf 3457387) (lf 972858889278324756) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074183301) (lf 94560953106443) (lf 765696601867157530) (lf 11074183301)) (node (lf 837765199679471754) (lf 94563771711528) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9003002018649834406084) (lf 119853881704534) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 6125012661583527231496) (lf 2056315) (lf 2056315))) (node (node (lf 1302663) (lf 139647037456456) (lf 7969786163542802956324) (lf 1302663)) (node (lf 864788446912544912) (lf 11543314476) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 761947) (lf 1130485979237498892) (lf 761947) (lf 761947)) (node (lf 3293463) (lf 7453376393276635529224) (lf 3293463) (lf 3293463))) (node (node (lf 10330573015638421438472) (lf 589848) (lf 7969885260326791331908) (lf 10330573015638421438472)) (node (lf 175926222913568) (lf 704584) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307497435301) (lf 138000118136864) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490121) (lf 747674510937079820) (lf 3490121) (lf 3490121))) (node (node (lf 87046201075363972919820304) (lf 8043555121041219354652) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6107553867) (lf 954868681233039424) (lf 6107553867) (lf 6107553867)) (node (lf 17114718383) (lf 138003206307928) (lf 17114718383) (lf 17114718383)) (node (lf 3506553) (lf 8191147083631627206676) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79790579942186610048679940) (lf 1026915282369413164) (lf 101165405372442) (lf 79790579942186610048679940)) (node (lf 103915728511141) (lf 868392) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106603545) (lf 9371954915616207143002) (lf 48934106603545) (lf 48934106603545)) (node (lf 1941725) (lf 999873890375434248) (lf 1941725) (lf 1941725))) (node (node (lf 1187981) (lf 1008926169741606923) (lf 828755801064947750) (lf 1187981)) (node (lf 1466535) (lf 8486367059599694495788) (lf 1466535) (lf 1466535)) (node (lf 69825498701915) (lf 1130525561656688652) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 6051198665889813790732) (lf 3277089) (lf 3277089))) (node (node (lf 6862900449933387776138) (lf 1144019866924613656) (lf 999910174930747466) (lf 6862900449933387776138)) (node (lf 13624729795) (lf 14630469718) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 1103475378200330276) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178841) (lf 909804097522712588) (lf 3178841) (lf 3178841))) (node (node (lf 1351717) (lf 7822284264148849655836) (lf 1351717) (lf 1351717)) (node (lf 1495254456089526284) (lf 1035944469373550664) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 679987) (lf 1130525565817438282) (lf 679987) (lf 679987)) (node (lf 3506559) (lf 972858890352525332) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 9060024344) (lf 7305604289999667413014) (lf 155653)) (node (lf 125905692565637) (lf 864776897476165660) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 123151745466440) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 1130534363252768862) (lf 2007251) (lf 2007251))) (node (node (lf 79174032212100) (lf 12885426187) (lf 882795691481792544) (lf 79174032212100)) (node (lf 130303739076749) (lf 1035930175722176552) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106505241) (lf 1144034160576118874) (lf 48934106505241) (lf 48934106505241)) (node (lf 69826975227999) (lf 828752500516749320) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1543675923) (lf 119856096428122) (lf 891813892429758502) (lf 1543675923)) (node (lf 2023575) (lf 981879282807144492) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664121374) (lf 137998641659924) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 7231790286609372577804) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 125351037042712) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 16643981398) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 1103489671851704356) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440987) (lf 675621310113693716) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204359) (lf 126452897726488) (lf 738672809240461334) (lf 1204359)) (node (lf 26940786663461) (lf 981870486714236956) (lf 26940786663461) (lf 26940786663461)) (node (lf 1843345) (lf 1144037459110920264) (lf 1843345) (lf 1843345)) (node (lf 2040053) (lf 5534689829625983565832) (lf 2040053) (lf 2040053))) (node (node (lf 3020136461) (lf 15301640203) (lf 122058139484192) (lf 3020136461)) (node (lf 1450159) (lf 1008922871206674472) (lf 1450159) (lf 1450159)) (node (lf 15034163412) (lf 666607519493423112) (lf 15034163412) (lf 15034163412)) (node (lf 3449251) (lf 6494019600652427411464) (lf 3449251) (lf 3449251))) (node (node (lf 10182728842672787832836) (lf 85766739034136) (lf 7969786166841337839658) (lf 10182728842672787832836)) (node (lf 12953559227) (lf 1008900881645305900) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 134702523662358) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 6272586616372495335436) (lf 3522861) (lf 3522861))) (node (node (lf 846763051944411276) (lf 1008926169741606936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630151028807) (lf 139653278580836) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261609034) (lf 1103490771497566246) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424613) (lf 7969687075554907602964) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 85771235803164) (lf 8191237156723686408214) (lf 2483134469)) (node (lf 58827831894059) (lf 1026906484061798428) (lf 58827831894059) (lf 58827831894059)) (node (lf 102762974726246480931749908) (lf 9150566961834990714964) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 6272568599774962565128) (lf 2039929) (lf 2039929))) (node (node (lf 647199) (lf 102263910383674) (lf 7453232293481722200100) (lf 647199)) (node (lf 91880723694654925561987088) (lf 1035951066443415592) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510733373595) (lf 1103490769484300296) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 909828288926007304) (lf 3244303) (lf 3244303))) (node (node (lf 86871553228934) (lf 7113867288) (lf 909835988728627270) (lf 86871553228934)) (node (lf 1532079) (lf 12885491776) (lf 1532079) (lf 1532079)) (node (lf 15369789603) (lf 134702523695130) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 999876089398689804) (lf 3506497) (lf 3506497))) (node (node (lf 1302679) (lf 85766739132444) (lf 1302679) (lf 1302679)) (node (lf 57729259986953) (lf 9371927876426256826426) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076833871) (lf 138000118644778) (lf 61030076833871) (lf 61030076833871)) (node (lf 3482023) (lf 7305649324896429572116) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73735) (lf 123151745089547) (lf 909811792090497050) (lf 73735)) (node (lf 59926403964941) (lf 94565113888808) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232775720983) (lf 1117015860944044118) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089211) (lf 7969687068957837836296) (lf 2089211) (lf 2089211))) (node (node (lf 1695919) (lf 116555346771979) (lf 101166076461092) (lf 1695919)) (node (lf 12550824099) (lf 125355869110316) (lf 12550824099) (lf 12550824099)) (node (lf 761941) (lf 1130496974353940492) (lf 761941) (lf 761941)) (node (lf 3195163) (lf 7969903241739952013320) (lf 3195163) (lf 3195163))) (node (node (lf 50031738707987) (lf 15301640216) (lf 8781623064364780814404) (lf 50031738707987)) (node (lf 106115490054320) (lf 868424) (lf 106115490054320) (lf 106115490054320)) (node (lf 1099008066820014244) (lf 134703462531104) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440973) (lf 765688909446594572) (lf 3440973) (lf 3440973))) (node (node (lf 2885984291) (lf 10469687324) (lf 2885984291) (lf 2885984291)) (node (lf 120410416439491) (lf 9150566950839874437184) (lf 120410416439491) (lf 120410416439491)) (node (lf 1941681) (lf 1103490773510832196) (lf 1941681) (lf 1941681)) (node (lf 3391869) (lf 999900282278887444) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286731) (lf 94560952975371) (lf 738672804677025814) (lf 286731)) (node (lf 1026915284114751620) (lf 85767678918684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 136347495612488) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 5534653800828964536328) (lf 2023635) (lf 2023635))) (node (node (lf 9664798852) (lf 1138760) (lf 90166933094432) (lf 9664798852)) (node (lf 8707709976289488486540) (lf 105557948629032) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287332377) (lf 9371981940512506298464) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884832075870) (lf 8191093033839028895752) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 10134659219) (lf 1026943867054456843) (lf 101166210678822) (lf 10134659219)) (node (lf 1531963) (lf 1116987273641525292) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 1130500273425743892) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326247) (lf 8191020978444014092300) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 139646433034264) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042054213) (lf 126458467762266) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 1103492970386636836) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162463) (lf 7305586274501646270484) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335435) (lf 139647305891864) (lf 747680008495218710) (lf 1335435)) (node (lf 57727649128487) (lf 1144000075715493916) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107603027) (lf 126450951569480) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 6493920521460625080328) (lf 8523817079) (lf 8523817079))) (node (node (lf 6346382602072256233604) (lf 868359) (lf 107759119400992) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 1144030862041055272) (lf 16040452267) (lf 16040452267)) (node (lf 136354476007636) (lf 1130485978969063432) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211529) (lf 7453250292487068925960) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 1035913683047514136) (lf 882798992432857130) (lf 117108525670533)) (node (lf 12953559197) (lf 9150620983040286703660) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517664) (lf 1103490770423824406) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260721) (lf 7305604284502109274124) (lf 3260721) (lf 3260721))) (node (node (lf 8117414155484147122316) (lf 1026943867054456856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768226848774) (lf 16643981418) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941613) (lf 1130525563401519142) (lf 1941613) (lf 1941613)) (node (lf 3359079) (lf 747678904554356756) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9463472261) (lf 1035913685531148316) (lf 8191246163922941165590) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 1144000075715657756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307530389) (lf 9371954912317672259668) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988264583256) (lf 7305586267904576503816) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187975) (lf 105562445103168) (lf 7305676355290286866468) (lf 1187975)) (node (lf 106114751783085) (lf 1117018059967332392) (lf 106114751783085) (lf 106114751783085)) (node (lf 9224371956933029675162) (lf 1130522262853320712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 1071957875511640072) (lf 3178773) (lf 3178773))) (node (node (lf 18143619768329) (lf 94563771711512) (lf 972888582535184458) (lf 18143619768329)) (node (lf 17114292383) (lf 123158187999296) (lf 17114292383) (lf 17114292383)) (node (lf 1876069) (lf 1130512368456482842) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 7453223273088327909388) (lf 3211591) (lf 3211591))) (node (node (lf 35736342732825) (lf 1008892084880736284) (lf 35736342732825) (lf 35736342732825)) (node (lf 57730333745161) (lf 9372062984415078187066) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503584176538450182222) (lf 1130514568956166192) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3473779) (lf 7453232284685629177876) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1122439) (lf 136348770959400) (lf 6493992588950267789338) (lf 1122439)) (node (lf 11068532859376786292748) (lf 589864) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 65426780905495) (lf 126450951569494) (lf 65426780905495) (lf 65426780905495)) (node (lf 893021) (lf 747672307484590088) (lf 893021) (lf 893021))) (node (node (lf 2214731789) (lf 125353654517846) (lf 882795693897973796) (lf 2214731789)) (node (lf 12416606359) (lf 139649520484396) (lf 12416606359) (lf 12416606359)) (node (lf 14832853205) (lf 1103489670241091596) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 972852293282758664) (lf 3391773) (lf 3391773))) (node (node (lf 87421711769747) (lf 17046683672) (lf 8191327255104513048646) (lf 87421711769747)) (node (lf 5033746499) (lf 119860995244116) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 138003205521440) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 792710507210866700) (lf 3391829) (lf 3391829))) (node (node (lf 12013838499) (lf 126454307012636) (lf 12013838499) (lf 12013838499)) (node (lf 119860392116362) (lf 9371954901322555981888) (lf 119860392116362) (lf 119860392116362)) (node (lf 1007735) (lf 1130514570432561222) (lf 1007735) (lf 1007735)) (node (lf 3506557) (lf 7453376399873705295892) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 9060286488) (lf 972859988789952534) (lf 548899)) (node (lf 10846892702916925472774) (lf 1116978477548503068) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1958095) (lf 1035947767908483144) (lf 1958095) (lf 1958095)) (node (lf 2056371) (lf 6124949611188743929864) (lf 2056371) (lf 2056371))) (node (node (lf 352267) (lf 14228217940) (lf 999890383049900064) (lf 352267)) (node (lf 3288719403) (lf 5771952168) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769417) (lf 1117018059967381604) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 828753600028393480) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 1117018061242564708) (lf 8191246172719034187814) (lf 10403111059)) (node (lf 1414197357163397146) (lf 954857686116761644) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 140202699612367) (lf 1130525562193559572) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162411) (lf 6051207673089068548108) (lf 3162411) (lf 3162411))) (node (node (lf 10478164982626875817996) (lf 1117009263874179096) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125358554259650) (lf 125359358771296) (lf 125358554259650) (lf 125358554259650)) (node (lf 66527500754985) (lf 137999715991588) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342687) (lf 675621314945531924) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597603) (lf 10469212171) (lf 7969786155846221561878) (lf 1597603)) (node (lf 57727112224777) (lf 981870487788011548) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916691) (lf 139646433312840) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 7453151213295266594824) (lf 8523800663) (lf 8523800663))) (node (node (lf 774704907278172292) (lf 16643981323) (lf 108858631045152) (lf 774704907278172292)) (node (lf 1450033) (lf 136347495612456) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 1130493675550572552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 828759097586614280) (lf 3326217) (lf 3326217))) (node (node (lf 116558232961156) (lf 94560953106456) (lf 7969885249331675054128) (lf 116558232961156)) (node (lf 12953542831) (lf 12482838586) (lf 12953542831) (lf 12953542831)) (node (lf 15101305049) (lf 1130525562327777302) (lf 15101305049) (lf 15101305049)) (node (lf 3473723) (lf 747674506507845644) (lf 3473723) (lf 3473723))) (node (node (lf 2214846487) (lf 1144037459110920216) (lf 2214846487) (lf 2214846487)) (node (lf 126457193447558) (lf 102260353335354) (lf 126457193447558) (lf 126457193447558)) (node (lf 893029) (lf 1130534359494672422) (lf 893029) (lf 893029)) (node (lf 3359083) (lf 882786895388737556) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000375941) (lf 1144000076588236828) (lf 999881587628425238) (lf 10000375941)) (node (lf 783720904639398026) (lf 864785690750451752) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510599237781) (lf 9372062998708729348180) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905708437688) (lf 675614717875765256) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302667) (lf 125353654517832) (lf 828759099465662500) (lf 1302667)) (node (lf 12953460909) (lf 139646433312808) (lf 12953460909) (lf 12953460909)) (node (lf 1810525) (lf 1130534357481406472) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 8191237149027105013768) (lf 3211543) (lf 3211543))) (node (node (lf 48930482233365) (lf 1144008871808172056) (lf 122058139566174) (lf 48930482233365)) (node (lf 1581121) (lf 136352327729216) (lf 1581121) (lf 1581121)) (node (lf 107598678076771388835266596) (lf 1130534358689366042) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342663) (lf 828753600296828940) (lf 3342663) (lf 3342663))) (node (node (lf 53330676293657) (lf 94568469331996) (lf 53330676293657) (lf 53330676293657)) (node (lf 12101532535098123534344) (lf 105560230395968) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040911055) (lf 134703463465030) (lf 16040911055) (lf 16040911055)) (node (lf 3424633) (lf 7969759133148945661972) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122313) (lf 94567060389932) (lf 7305703371390492999706) (lf 1122313)) (node (lf 97318390292621) (lf 15033172008) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348821) (lf 1144050653250650198) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056381) (lf 891787497707929608) (lf 2056381) (lf 2056381))) (node (node (lf 3288604689) (lf 9329000534) (lf 972867686445547556) (lf 3288604689)) (node (lf 12416508055) (lf 864785692227010604) (lf 12416508055) (lf 12416508055)) (node (lf 14832803997) (lf 1130514566540247052) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 5534689831825006821388) (lf 3178785) (lf 3178785))) (node (node (lf 120409073885339) (lf 1035933474257109016) (lf 8781650087062056714310) (lf 120409073885339)) (node (lf 13624713411) (lf 14227947604) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 138004682096672) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539285) (lf 882782499758440460) (lf 3539285) (lf 3539285))) (node (node (lf 15235080355) (lf 8043618171436002656284) (lf 15235080355) (lf 15235080355)) (node (lf 6241738765) (lf 981901273039798344) (lf 6241738765) (lf 6241738765)) (node (lf 1007715) (lf 1103512763877933126) (lf 1007715) (lf 1007715)) (node (lf 3408255) (lf 7969903248337021779988) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 5771558923) (lf 6493992586751244533782) (lf 1204357)) (node (lf 10847144907794593103878) (lf 8412670146501176623132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972615) (lf 1026943867054456904) (lf 14966972615) (lf 14966972615)) (node (lf 9224480056518695862450) (lf 7305541231908302716936) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1400971) (lf 14630469643) (lf 96764002959392) (lf 1400971)) (node (lf 7449468971) (lf 126450682888232) (lf 7449468971) (lf 7449468971)) (node (lf 103971162662587912732344344) (lf 1144050653250650218) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260675) (lf 7969741112153366380552) (lf 3260675) (lf 3260675))) (node (node (lf 14161240211) (lf 139646433312779) (lf 8781650069469870669862) (lf 14161240211)) (node (lf 12550824107) (lf 1116987273641639980) (lf 12550824107) (lf 12550824107)) (node (lf 1144037465621479582) (lf 1130493676490096662) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309867) (lf 7305586270103599759372) (lf 3309867) (lf 3309867))) (node (node (lf 121506572230805) (lf 126450683002904) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276495052932) (lf 139653010145376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731139051561) (lf 1130500274633703462) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490145) (lf 828747003763834900) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409359877) (lf 954848888546885643) (lf 972878684648833046) (lf 1409359877)) (node (lf 25841543503907) (lf 8486511165991677591580) (lf 25841543503907) (lf 25841543503907)) (node (lf 1744981) (lf 1117009263874195540) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 5682272789415183171592) (lf 2040055) (lf 2040055))) (node (node (lf 647185) (lf 954865381221548043) (lf 122052770775072) (lf 647185)) (node (lf 35737416605737) (lf 119853881704488) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584816600607743361050) (lf 134702523547656) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260685) (lf 792708308187611144) (lf 3260685) (lf 3260685))) (node (node (lf 10256524826167014998022) (lf 5771690008) (lf 891820490707484740) (lf 10256524826167014998022)) (node (lf 1581215) (lf 125356808634426) (lf 1581215) (lf 1581215)) (node (lf 7181475939) (lf 1130493676758532122) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 882782497342226444) (lf 3375425) (lf 3375425))) (node (node (lf 6375596055) (lf 1144050653250650136) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 1035930175722291258) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941677) (lf 1130512369530224682) (lf 1941677) (lf 1941677)) (node (lf 3506539) (lf 81370840039444) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13221666949) (lf 94567328481320) (lf 792718200034033690) (lf 13221666949)) (node (lf 1417261) (lf 981879282806915112) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 1117012562409111638) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040507) (lf 6272586614173472079880) (lf 1040507) (lf 1040507))) (node (node (lf 1433735) (lf 116557292945492) (lf 792723701350400036) (lf 1433735)) (node (lf 1466419) (lf 116559775957036) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 1130488178260787212) (lf 6241869853) (lf 6241869853)) (node (lf 3326231) (lf 7969885227341442498568) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 14227767320) (lf 891820485338775620) (lf 1269787)) (node (lf 12953559225) (lf 14630469704) (lf 12953559225) (lf 12953559225)) (node (lf 1099008066820260036) (lf 138000520839200) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162443) (lf 828755799320117260) (lf 3162443) (lf 3162443))) (node (node (lf 87046201075363972919787536) (lf 102265050841116) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6107521091) (lf 9150539929242110165056) (lf 6107521091) (lf 6107521091)) (node (lf 1144045712428351662) (lf 138003608961118) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3539321) (lf 792714905257377812) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79791760533807327459983364) (lf 1116987274916986924) (lf 7969903251635556663322) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 16643981352) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348809) (lf 1026940568922259546) (lf 53332287348809) (lf 53332287348809)) (node (lf 1941693) (lf 74773770272776) (lf 1941693) (lf 1941693))) (node (node (lf 11879456905) (lf 1008926172627337306) (lf 828759099599880230) (lf 11879456905)) (node (lf 1466519) (lf 864785693569187884) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 1130534357749841932) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293473) (lf 6124985642184786214924) (lf 3293473) (lf 3293473))) (node (node (lf 8043492070650799079562) (lf 116553870278680) (lf 999917871512141912) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 15033172054) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1130496975964553252) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227993) (lf 8781559983183671934988) (lf 3227993) (lf 3227993))) (node (node (lf 55528357437477) (lf 864776896133988380) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124504285399777292) (lf 116555346772040) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 111830139851395718072385586) (lf 138002266128458) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3539327) (lf 8781623037976501747732) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286725) (lf 2684551179) (lf 7453178242589612261398) (lf 286725)) (node (lf 94569074278532) (lf 9150449837458353291292) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 125351037157448) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 134706147213416) (lf 2007219) (lf 2007219))) (node (node (lf 79174032212100) (lf 12886040640) (lf 891802890870751264) (lf 79174032212100)) (node (lf 6936768500368374268044) (lf 102261695397928) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882073) (lf 9372063002007264231514) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884496544902529118) (lf 7231862342004387381256) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812111379) (lf 1117012563684425818) (lf 909828290939273254) (lf 1812111379)) (node (lf 1107986675349635222) (lf 1008900880974020652) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 105785658228184424395685918) (lf 1130493676355878932) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227943) (lf 7305577262904345001996) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 126450682888216) (lf 18143888236565) (lf 18143888236565)) (node (lf 4899512387) (lf 17046683734) (lf 4899512387) (lf 4899512387)) (node (lf 1108012517094375590) (lf 1130511269615927332) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473755) (lf 6124994653782087483412) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335431) (lf 136348502523928) (lf 6494001593950499291158) (lf 1335431)) (node (lf 22542605918217) (lf 1008892084881113116) (lf 22542605918217) (lf 22542605918217)) (node (lf 15034073232) (lf 1035953265466703944) (lf 15034073232) (lf 15034073232)) (node (lf 2007269) (lf 5682263782215928414216) (lf 2007269) (lf 2007269))) (node (node (lf 80999653353768227677749252) (lf 15301959780) (lf 12348882976) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 1026937269984591912) (lf 16040468655) (lf 16040468655)) (node (lf 136354476007636) (lf 1103463281693196296) (lf 136354476007636) (lf 136354476007636)) (node (lf 3514795) (lf 828755799051681800) (lf 3514795) (lf 3514795))) (node (node (lf 83418980732527781374738436) (lf 954848888546885656) (lf 792726999885283370) (lf 83418980732527781374738436)) (node (lf 12685107373) (lf 9371954890327439704108) (lf 12685107373) (lf 12685107373)) (node (lf 53332690051105) (lf 138001058545686) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178801) (lf 6493947545257412608012) (lf 3178801) (lf 3178801))) (node (node (lf 990878240020267148) (lf 1035947767908483096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 15435907174) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609002) (lf 1130512369261789222) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457381) (lf 8191048004439824875540) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 981870490002604060) (lf 882787997316579350) (lf 4630618117)) (node (lf 58827831861283) (lf 9371972895929856196636) (lf 58827831861283) (lf 58827831861283)) (node (lf 102762974726248130400518164) (lf 8486511196778003169364) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440295513) (lf 6493929528659879837704) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 647215) (lf 1116994971498381370) (lf 747687705076613156) (lf 647215)) (node (lf 11215841098488869093392) (lf 1117015860944044072) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610245066907) (lf 1130512367248523272) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 972878683709308936) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768341) (lf 11543085080) (lf 972886383511928902) (lf 18143619768341)) (node (lf 1532063) (lf 116561118134336) (lf 1532063) (lf 1532063)) (node (lf 15504007363) (lf 138001058578458) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 76972793528332) (lf 3522881) (lf 3522881))) (node (node (lf 14966579351) (lf 954848888546983964) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745221) (lf 1026922976736215098) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076833839) (lf 1130534359763107882) (lf 61030076833839) (lf 61030076833839)) (node (lf 3359091) (lf 7969732111551181389844) (lf 3359091) (lf 3359091)))) (node (node (node (lf 188423) (lf 126452897726504) (lf 972862187813208090) (lf 188423)) (node (lf 26941055082509) (lf 1116987273641295912) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 1144037459110920278) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056411) (lf 8191047997842755108872) (lf 2056411) (lf 2056411))) (node (node (lf 7600842271574581133446) (lf 1144030862041055243) (lf 1071957877390688292) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 126455380754476) (lf 12550824083) (lf 12550824083)) (node (lf 6241820701) (lf 1130500272888872972) (lf 6241820701) (lf 6241820701)) (node (lf 3244315) (lf 8191264170624869285896) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 15435874328) (lf 999906876395864132) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 16643981384) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 138001997414432) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 828759097855049740) (lf 3457357) (lf 3457357))) (node (node (lf 2886000675) (lf 119857237147676) (lf 2886000675) (lf 2886000675)) (node (lf 981897982089117834) (lf 8486511185782886891584) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15973843120) (lf 1103500669115629636) (lf 15973843120) (lf 15973843120)) (node (lf 3416479) (lf 101165002719252) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 1105944) (lf 792716001010778134) (lf 548875)) (node (lf 125355869642884) (lf 981870486714122268) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695947) (lf 139646433149000) (lf 1695947) (lf 1695947)) (node (lf 2023603) (lf 5682227753418909384712) (lf 2023603) (lf 2023603))) (node (node (lf 1138699) (lf 14227767303) (lf 792724797103849504) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1008911876090232872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526426865737) (lf 1144037459111002208) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114718431) (lf 738665112659066888) (lf 17114718431) (lf 17114718431))) (node (node (lf 10403094675) (lf 123152416636939) (lf 1071957877524906022) (lf 10403094675)) (node (lf 32439015923739) (lf 1144008871808401452) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195679) (lf 134702523645972) (lf 123710025195679) (lf 123710025195679)) (node (lf 3408169) (lf 666609717644263436) (lf 3408169) (lf 3408169))) (node (node (lf 18143888187405) (lf 116554004594712) (lf 18143888187405) (lf 18143888187405)) (node (lf 6778691653) (lf 14630600794) (lf 6778691653) (lf 6778691653)) (node (lf 57731273498697) (lf 1130514568150859812) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244383) (lf 7453160227091591118868) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1597579) (lf 85770966990876) (lf 6494019608349008805910) (lf 1597579)) (node (lf 57727112241161) (lf 8265123215508996046876) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107619411) (lf 1117019159478976584) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 828743704423596040) (lf 8121147495) (lf 8121147495))) (node (node (lf 702640716170477700) (lf 1106026) (lf 909835981346619424) (lf 702640716170477700)) (node (lf 1433767) (lf 123151745466408) (lf 1433767) (lf 1433767)) (node (lf 1794139) (lf 1130488177992351752) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 7969759126551875895304) (lf 3227913) (lf 3227913))) (node (node (lf 85771907383428) (lf 85769020735512) (lf 891806191687614506) (lf 85771907383428)) (node (lf 12684992669) (lf 1116987273641803820) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401323098144) (lf 1130512368188047382) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3309873) (lf 7453178237092054122508) (lf 3309873) (lf 3309873))) (node (node (lf 990895282651824268) (lf 1035951066443415576) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217821735768159698950) (lf 17046683754) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742821) (lf 134701315325990) (lf 7315742821) (lf 7315742821)) (node (lf 3424615) (lf 765693303332274196) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000343173) (lf 85769020735499) (lf 891795196571336726) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 9372062967922403770396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510330785989) (lf 9150611997831264501844) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693419988130267224) (lf 7453160220494521352200) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1302673) (lf 116557561364552) (lf 7453250307880231714852) (lf 1302673)) (node (lf 11879702701) (lf 1117019159478976552) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956933029609626) (lf 1130525561388253192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 7305793433487435923464) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233367) (lf 981879282806915096) (lf 111063023288394) (lf 48930482233367)) (node (lf 2089135) (lf 125357211287616) (lf 2089135) (lf 2089135)) (node (lf 57731139018789) (lf 1130514567479771162) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 7969732107153134878732) (lf 3227975) (lf 3227975))) (node (node (lf 53328528777241) (lf 1035913683047612444) (lf 53328528777241) (lf 53328528777241)) (node (lf 12101532535098123534404) (lf 1008911876090298432) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13503516619794991923246) (lf 1130525564072607792) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3252619) (lf 747678908983590932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1237127) (lf 139647305891880) (lf 828753601236353050) (lf 1237127)) (node (lf 11068532857727317475340) (lf 14227767336) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038939215151174) (lf 1117019159478976598) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711434936395595868) (lf 792708304429383688) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3288473613) (lf 126452897726550) (lf 7969885242734605287460) (lf 3288473613)) (node (lf 1515687) (lf 837764093523214380) (lf 1515687) (lf 1515687)) (node (lf 14832853149) (lf 891789699885613068) (lf 14832853149) (lf 14832853149)) (node (lf 3473693) (lf 8781623031379431981064) (lf 3473693) (lf 3473693))) (node (node (lf 120407194837147) (lf 102259413696536) (lf 972886378143219782) (lf 120407194837147)) (node (lf 5570650179) (lf 123159530176596) (lf 5570650179) (lf 5570650179)) (node (lf 57731273252903) (lf 122053643190304) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 972878683977744396) (lf 3424597) (lf 3424597))) (node (node (lf 15235063971) (lf 10469851164) (lf 15235063971) (lf 15235063971)) (node (lf 981897982089117834) (lf 1116998268758081600) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974947) (lf 1103500669249847366) (lf 974947) (lf 974947)) (node (lf 3539325) (lf 7969885233938512265236) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929048) (lf 82470351667222) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1144000075715379228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 119853881704520) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 6272523563778688778248) (lf 1859795) (lf 1859795))) (node (node (lf 614411) (lf 1106006) (lf 91266444738592) (lf 614411)) (node (lf 3288719399) (lf 119852807815208) (lf 3288719399) (lf 3288719399)) (node (lf 53332287234073) (lf 1144039658134257764) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 7231871349203642138632) (lf 3219847) (lf 3219847))) (node (node (lf 12013723795) (lf 1144039658134208523) (lf 891803992664358950) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 9150539918246993887276) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699612319) (lf 1130534358286712852) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195179) (lf 6272568601973985820684) (lf 3195179) (lf 3195179))) (node (node (lf 10478164980977407000588) (lf 1144030862041055256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 116561454579844) (lf 126458870415456) (lf 116561454579844) (lf 116561454579844)) (node (lf 57731273269289) (lf 1103512761596231716) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375457) (lf 6051225691885624573972) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 10470121500) (lf 792716004769005590) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 9150566931048665137180) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698569923) (lf 1144050653250650184) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 7969660047360073564168) (lf 7986798679) (lf 7986798679))) (node (node (lf 139271) (lf 16644137080) (lf 999910174259494944) (lf 139271)) (node (lf 26941189365801) (lf 139646433148968) (lf 26941189365801) (lf 26941189365801)) (node (lf 104576584825608357357961290) (lf 1130494775062216712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 7305703361494888349704) (lf 3178765) (lf 3178765))) (node (node (lf 954848892909928580) (lf 327704) (lf 891809490222497840) (lf 954848892909928580)) (node (lf 12953542815) (lf 12482953274) (lf 12953542815) (lf 12953542815)) (node (lf 123709958095064) (lf 137998776467478) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506491) (lf 765688905285763084) (lf 3506491) (lf 3506491))) (node (node (lf 6375612447) (lf 126450951569432) (lf 6375612447) (lf 6375612447)) (node (lf 126457663250566) (lf 981886979388538938) (lf 126457663250566) (lf 126457663250566)) (node (lf 7315693613) (lf 1130500274902138922) (lf 7315693613) (lf 7315693613)) (node (lf 3391851) (lf 891794094777696276) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074117765) (lf 94560953106439) (lf 738675003700281370) (lf 11074117765)) (node (lf 837765199746654346) (lf 94562832187432) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119311307415701) (lf 1026940568519524438) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521802424) (lf 8781325793804024987656) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433739) (lf 136348502523976) (lf 7305703376888051138596) (lf 1433739)) (node (lf 11879686289) (lf 1144050653250650152) (lf 11879686289) (lf 11879686289)) (node (lf 6510321755) (lf 1103463281961631756) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 882780300735184904) (lf 3227927) (lf 3227927))) (node (node (lf 48929945329673) (lf 12482723864) (lf 130854232637544) (lf 48929945329673)) (node (lf 21475369008) (lf 139650862661696) (lf 21475369008) (lf 21475369008)) (node (lf 107598678076773038304034852) (lf 137999715434528) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375433) (lf 7305658327697637818380) (lf 3375433) (lf 3375433))) (node (node (lf 87045020344130017658339344) (lf 7822194192156302082076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12101532535098123517960) (lf 1116998268757803072) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040911023) (lf 138001998348358) (lf 16040911023) (lf 16040911023)) (node (lf 3449251) (lf 7305703368091958116372) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13745036271621) (lf 981879286095626284) (lf 891813891624452122) (lf 13745036271621)) (node (lf 95119232770189) (lf 15301640232) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106603593) (lf 1008926170412744794) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007277) (lf 909801896485847048) (lf 2007277) (lf 2007277))) (node (node (lf 9731940489) (lf 136348502523990) (lf 999889284209819684) (lf 9731940489)) (node (lf 16577405095) (lf 8043645201829859950636) (lf 16577405095) (lf 16577405095)) (node (lf 1826911) (lf 972854493581082636) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 5682263784414951669772) (lf 3211553) (lf 3211553))) (node (node (lf 120409073901723) (lf 105560230330392) (lf 1071965570348154950) (lf 120409073901723)) (node (lf 14161584323) (lf 136353669906516) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 1103473179177041956) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 7453376395475658784780) (lf 3359063) (lf 3359063))) (node (node (lf 12013887651) (lf 8264979100320919928860) (lf 12013887651) (lf 12013887651)) (node (lf 7315480589) (lf 1008922871206674504) (lf 7315480589) (lf 7315480589)) (node (lf 1007699) (lf 1130534361642156102) (lf 1007699) (lf 1007699)) (node (lf 3441023) (lf 8191264177221939052564) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 9328836632) (lf 7231862349700968775702) (lf 1335429)) (node (lf 15503515811) (lf 954848890023739420) (lf 15503515811) (lf 15503515811)) (node (lf 16040714439) (lf 1035951066443415624) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 7453115184498247565320) (lf 991349) (lf 991349))) (node (node (lf 1663115) (lf 14630871130) (lf 108863999754272) (lf 1663115)) (node (lf 7449468967) (lf 7114129448) (lf 7449468967) (lf 7449468967)) (node (lf 103972048137830297584074776) (lf 137998776573974) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3285391) (lf 8191102041038283653128) (lf 3285391) (lf 3285391))) (node (node (lf 7748434236364146507923) (lf 85764591550488) (lf 1071947978162110502) (lf 7748434236364146507923)) (node (lf 12550824091) (lf 8486484153190006341676) (lf 12550824091) (lf 12550824091)) (node (lf 9371954918371161129118) (lf 1130494776001740822) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326251) (lf 675616916899020812) (lf 3326251) (lf 3326251))) (node (node (lf 103914386186381) (lf 7114244120) (lf 103914386186381) (lf 103914386186381)) (node (lf 125358554259588) (lf 126459138850916) (lf 125358554259588) (lf 125358554259588)) (node (lf 66527500509225) (lf 134702523793446) (lf 66527500509225) (lf 66527500509225)) (node (lf 3514795) (lf 7231817312605183361044) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 954848892238331932) (lf 999900282413105174) (lf 2483101701)) (node (lf 32438747504683) (lf 1008892085552283676) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972254741) (lf 8265123246295321624660) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 675614713043927048) (lf 17114783975) (lf 17114783975))) (node (node (lf 253963) (lf 981886979388424203) (lf 6494001601647080685604) (lf 253963)) (node (lf 26941055115281) (lf 1117012562409111592) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610379350219) (lf 138001058430984) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293453) (lf 8781442887394336833544) (lf 3293453) (lf 3293453))) (node (node (lf 84023517438318590189256710) (lf 119852807553048) (lf 909834889216999492) (lf 84023517438318590189256710)) (node (lf 2089153) (lf 12483117114) (lf 2089153) (lf 2089153)) (node (lf 7181492323) (lf 1130494776270176282) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 891789696731185164) (lf 3408193) (lf 3408193))) (node (node (lf 10671579287) (lf 774704900767809564) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 1116994970222919738) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 1130514568553513002) (lf 15906676909) (lf 15906676909)) (node (lf 3285391) (lf 6125057704176870785044) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 327691) (lf 101165404782618) (lf 13221798021)) (node (lf 26941055131685) (lf 1008900880973791272) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002017000365523092) (lf 1144034160575987798) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007723) (lf 6493947543058389352456) (lf 1007723) (lf 1007723))) (node (node (lf 1695879) (lf 116554004594699) (lf 8781442902787499622436) (lf 1695879)) (node (lf 1532083) (lf 11543429164) (lf 1532083) (lf 1532083)) (node (lf 6510321749) (lf 76973665943564) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 8191246156226359771144) (lf 3424537) (lf 3424537))) (node (node (lf 32437539397651) (lf 704536) (lf 909834883848290372) (lf 32437539397651)) (node (lf 12953559217) (lf 15033172040) (lf 12953559217) (lf 12953559217)) (node (lf 1099008066820260004) (lf 16443179040) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195211) (lf 7305676342096147333132) (lf 3195211) (lf 3195211))) (node (node (lf 87046201075363972785569808) (lf 105563585773596) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 7181393995) (lf 1144019866924793920) (lf 7181393995) (lf 7181393995)) (node (lf 1958125) (lf 16443179112) (lf 1958125) (lf 1958125)) (node (lf 3187075) (lf 891813891221798932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605864921497911300) (lf 1144008872681259052) (lf 972862188887408666) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 17046683688) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526963769431) (lf 1035947768177016922) (lf 66526963769431) (lf 66526963769431)) (node (lf 1810621) (lf 6125057697579801018376) (lf 1810621) (lf 1810621))) (node (node (lf 1187977) (lf 1026940568519524363) (lf 7305703377987562766374) (lf 1187977)) (node (lf 12013854871) (lf 9371810775139363586092) (lf 12013854871) (lf 12013854871)) (node (lf 69825364451415) (lf 1130485979774369812) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195173) (lf 6272559594774731063308) (lf 3195173) (lf 3195173))) (node (node (lf 8043618172539944263818) (lf 5771952152) (lf 1071975465952804952) (lf 8043618172539944263818)) (node (lf 15235342531) (lf 15301640278) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 1130500274499485732) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277145) (lf 8191327223218675843084) (lf 3277145) (lf 3277145))) (node (node (lf 10773096719422698307588) (lf 8043645193033766928412) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1495254456089477132) (lf 1117009263874179144) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 2023669) (lf 1130534361910591562) (lf 2023669) (lf 2023669)) (node (lf 9059893259) (lf 999880488116797460) (lf 9059893259) (lf 9059893259)))))) (node (node (node (node (node (lf 548869) (lf 9328459800) (lf 7969687076654419230742) (lf 548869)) (node (lf 125355869642914) (lf 9371810766343270563868) (lf 125355869642914) (lf 125355869642914)) (node (lf 6375989319) (lf 126450683002952) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 138004682096744) (lf 2056439) (lf 2056439))) (node (node (lf 9195012228) (lf 1105992) (lf 909817289648668704) (lf 9195012228)) (node (lf 8707709976289488486564) (lf 1116994970222805032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287332425) (lf 1026943867457142880) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884832141422) (lf 7305649318299359805448) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1812127763) (lf 1144034160575987723) (lf 972878685722574886) (lf 1812127763)) (node (lf 16711688377) (lf 1035922479140896812) (lf 16711688377) (lf 16711688377)) (node (lf 105785658223678075989245982) (lf 1130494775867523092) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260711) (lf 7453151215494289850380) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 7114129432) (lf 18143888236557) (lf 18143888236557)) (node (lf 5704851525) (lf 123159932829786) (lf 5704851525) (lf 5704851525)) (node (lf 1108016365720617126) (lf 1103490771363348516) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490139) (lf 6493929535256949604372) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597575) (lf 136348770959384) (lf 828753600967917590) (lf 1597575)) (node (lf 57727112241189) (lf 1026906483659030556) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 125351439925320) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 666607513789169672) (lf 2007253) (lf 2007253))) (node (node (lf 95118293082253) (lf 15435874315) (lf 891820483057057824) (lf 95118293082253)) (node (lf 11745452199) (lf 1035944469373550632) (lf 11745452199) (lf 11745452199)) (node (lf 16644776148) (lf 1130484879457419272) (lf 16644776148) (lf 16644776148)) (node (lf 3383707) (lf 7231889363602151653384) (lf 3383707) (lf 3383707))) (node (node (lf 10182981046451145187332) (lf 85767678558232) (lf 909828291207708714) (lf 10182981046451145187332)) (node (lf 12685107357) (lf 1026915280154820652) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018337) (lf 1103489670912180246) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211569) (lf 828747003226963980) (lf 3211569) (lf 3211569))) (node (node (lf 990895282651873428) (lf 1117012562409111576) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98530627489893313900199942) (lf 136354877866086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261412394) (lf 1130514568285077542) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506533) (lf 693635713455046676) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483200005) (lf 1026906483658555403) (lf 7453376400973216923670) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 9371981903129110954012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510599237843) (lf 1008922871877861460) (lf 121510599237843) (lf 121510599237843)) (node (lf 13872496543863466164312) (lf 828744803935240200) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 81605370723245044590002182) (lf 1144016568389681163) (lf 8781397866791225835556) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 1144037459110920232) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245001371) (lf 1130514566271811592) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 999900281473581064) (lf 3293455) (lf 3293455))) (node (node (lf 13745439023113) (lf 837764092583575576) (lf 108864000032838) (lf 13745439023113)) (node (lf 2089147) (lf 12885606464) (lf 2089147) (lf 2089147)) (node (lf 15504007331) (lf 1103489671180615706) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 828752500785184780) (lf 3547567) (lf 3547567))) (node (node (lf 1826975) (lf 85767678656540) (lf 1826975) (lf 1826975)) (node (lf 48933166948361) (lf 9371981919621785370682) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324303) (lf 138001058758704) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391859) (lf 6494001592850987663380) (lf 3391859) (lf 3391859)))) (node (node (node (lf 319495) (lf 126450682626059) (lf 84669374922778) (lf 319495)) (node (lf 11068262641749675245580) (lf 1144008871808172072) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232641372183) (lf 125351439925334) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056379) (lf 693629116385280008) (lf 2056379) (lf 2056379))) (node (node (lf 1187857) (lf 119855827861590) (lf 7305793448880598712356) (lf 1187857)) (node (lf 1515699) (lf 11543593004) (lf 1515699) (lf 1515699)) (node (lf 761885) (lf 134702523580428) (lf 761885) (lf 761885)) (node (lf 3293467) (lf 909801898499457032) (lf 3293467) (lf 3293467))) (node (node (lf 85232590831888008332066826) (lf 868376) (lf 1071964470836527172) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 17046683720) (lf 4765294659) (lf 4765294659)) (node (lf 65428391796839) (lf 111058526748704) (lf 65428391796839) (lf 65428391796839)) (node (lf 3490125) (lf 7305703363693911605260) (lf 3490125) (lf 3490125))) (node (node (lf 11208532131) (lf 123155772080156) (lf 11208532131) (lf 11208532131)) (node (lf 113263322349706) (lf 1008911876761583680) (lf 113263322349706) (lf 113263322349706)) (node (lf 974965) (lf 1130525565414785092) (lf 974965) (lf 974965)) (node (lf 3441021) (lf 7305793440084505690132) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 1138712) (lf 101165136347158) (lf 286739)) (node (lf 1368103) (lf 1008892084880998428) (lf 1368103) (lf 1368103)) (node (lf 1695943) (lf 1008926169741606984) (lf 1695943) (lf 1695943)) (node (lf 2056419) (lf 630578716770140168) (lf 2056419) (lf 2056419))) (node (node (lf 106507) (lf 14228185172) (lf 101166210138144) (lf 106507)) (node (lf 8707709976289488437388) (lf 1026926274868150312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972287513) (lf 9372063005305799114848) (lf 48933972287513) (lf 48933972287513)) (node (lf 1148555360443678942) (lf 8781388844198808289288) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013707411) (lf 1144037459983581280) (lf 7305793449980110340134) (lf 12013707411)) (node (lf 1414197357163462698) (lf 954857684774584364) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 140202833862863) (lf 138001058529300) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424553) (lf 8781316788803793485836) (lf 3424553) (lf 3424553))) (node (node (lf 51129505521677) (lf 1008922871206674456) (lf 51129505521677) (lf 51129505521677)) (node (lf 125908377182403) (lf 136354072559706) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498665) (lf 1130525563267301412) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277151) (lf 7969669061156398088212) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335443) (lf 85771235426332) (lf 7969759134248457289750) (lf 1335443)) (node (lf 26940786647049) (lf 8412697168098940895260) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698586323) (lf 1144040757645852744) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 7231790284410349322248) (lf 8121147479) (lf 8121147479))) (node (node (lf 774698310208405636) (lf 868363) (lf 972886377069330464) (lf 774698310208405636)) (node (lf 16040452263) (lf 125351037157416) (lf 16040452263) (lf 16040452263)) (node (lf 52233044189259) (lf 74774642688008) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260681) (lf 8191120055436793167880) (lf 3260681) (lf 3260681))) (node (node (lf 954848892909928580) (lf 1116978477548142616) (lf 909820590197129258) (lf 954848892909928580)) (node (lf 864795044787617948) (lf 1144008871808679980) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101321437) (lf 1130514567211335702) (lf 15101321437) (lf 15101321437)) (node (lf 3359035) (lf 7969687071156861091852) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 123152416636952) (lf 1302559) (lf 1302559)) (node (lf 113263053914246) (lf 139654620758136) (lf 113263053914246) (lf 113263053914246)) (node (lf 893035) (lf 137999850209318) (lf 893035) (lf 893035)) (node (lf 3457383) (lf 792714901499150356) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074084997) (lf 85771235967004) (lf 909809595080851478) (lf 11074084997)) (node (lf 102815948431523) (lf 11543085096) (lf 102815948431523) (lf 102815948431523)) (node (lf 117112149942421) (lf 1117009263874359380) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775325369) (lf 7969669054559328321544) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433745) (lf 9060401224) (lf 7969759141945038684196) (lf 1433745)) (node (lf 12953460911) (lf 1144040757645852712) (lf 12953460911) (lf 12953460911)) (node (lf 9224362949183415074970) (lf 134699302060040) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 7453367386077380771848) (lf 3227925) (lf 3227925))) (node (node (lf 48929945346057) (lf 1008900880973791256) (lf 999917876880851032) (lf 48929945346057)) (node (lf 2089119) (lf 126456722931776) (lf 2089119) (lf 2089119)) (node (lf 107598678076773038304280644) (lf 1130525562596212762) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260743) (lf 738667311682322444) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293661) (lf 1116978477548240924) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101460469257547055112) (lf 1026926274868215872) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13503584176538181550126) (lf 138000521297968) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3375481) (lf 6494019607249497178132) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1368199) (lf 11543085067) (lf 7305658335394219212826) (lf 1368199)) (node (lf 11068532859376786243596) (lf 704552) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 103367511432038939215151126) (lf 1144040757645852758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056429) (lf 101164196823048) (lf 2056429) (lf 2056429))) (node (node (lf 2214731785) (lf 126453166162006) (lf 891802893152731172) (lf 2214731785)) (node (lf 1515671) (lf 837764095804915756) (lf 1515671) (lf 1515671)) (node (lf 15101305045) (lf 1103490769752735756) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 999873891047030792) (lf 3490077) (lf 3490077))) (node (node (lf 102814874558611) (lf 1026922976333217816) (lf 8781623065464292442182) (lf 102814874558611)) (node (lf 6644392003) (lf 125358553464916) (lf 6644392003) (lf 6644392003)) (node (lf 61029808136231) (lf 138003608223776) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 101164465848332) (lf 3473749) (lf 3473749))) (node (node (lf 11476983971) (lf 136349911810076) (lf 11476983971) (lf 11476983971)) (node (lf 6241738821) (lf 1144019866924957760) (lf 6241738821) (lf 6241738821)) (node (lf 974931) (lf 1130525565549002822) (lf 974931) (lf 974931)) (node (lf 3359103) (lf 8191246162823429537812) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 116553869885451) (lf 6125057705276382412822) (lf 1106053)) (node (lf 10847144904496058220550) (lf 8043735265026314502172) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14966972619) (lf 1117012562409111624) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 6493884492663606050824) (lf 1859763) (lf 1859763))) (node (node (lf 1155211) (lf 704523) (lf 891806189405683744) (lf 1155211)) (node (lf 7449485359) (lf 123151745351720) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769369) (lf 1144040757645885542) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 7305658325498614562824) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 1117019160754192486) (lf 972868785957175334) (lf 14161207443)) (node (lf 12685107355) (lf 9371900847131911159852) (lf 12685107355) (lf 12685107355)) (node (lf 1144037465621479630) (lf 1130488178931875862) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244331) (lf 6493929530858903093260) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 119852807929880) (lf 86322065875085) (lf 86322065875085)) (node (lf 125357547602052) (lf 15033253984) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500738633) (lf 1130534359360454692) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408225) (lf 6125012668180596998164) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 85770967253020) (lf 891813891356016662) (lf 1089541)) (node (lf 10920940892388331913224) (lf 9371927859933582409756) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14698569875) (lf 1008922871206690900) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 8191020976244990836744) (lf 17114800375) (lf 17114800375))) (node (node (lf 253969) (lf 17046683659) (lf 111057654333472) (lf 253969)) (node (lf 35737416622125) (lf 1008926169741606952) (lf 35737416622125) (lf 35737416622125)) (node (lf 104576584825608357357961242) (lf 1130496974085505032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 7969786148149640167432) (lf 3195149) (lf 3195149))) (node (node (lf 116558702747780) (lf 105557411561496) (lf 972874283515314224) (lf 116558702747780)) (node (lf 17114341563) (lf 119859250413626) (lf 17114341563) (lf 17114341563)) (node (lf 1859683) (lf 1130534358420930582) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 792710503452639244) (lf 3522875) (lf 3522875))) (node (node (lf 2080595991) (lf 136347495776280) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 1008908577555415098) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 892973) (lf 138001058709546) (lf 892973) (lf 892973)) (node (lf 3441003) (lf 909808493555613716) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221601413) (lf 94567060045864) (lf 747682203089240090) (lf 13221601413)) (node (lf 837764100167843978) (lf 954857684640038952) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510330671253) (lf 1035947767908483158) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905573990584) (lf 693629111553441800) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1695883) (lf 136348770959432) (lf 7453277329477995986980) (lf 1695883)) (node (lf 12953460881) (lf 105564659515436) (lf 12953460881) (lf 12953460881)) (node (lf 6241869909) (lf 1130484879725854732) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 8781532959386884407304) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233353) (lf 12885426200) (lf 7453376426261984362564) (lf 48930482233353)) (node (lf 21475368992) (lf 14227767368) (lf 21475368992) (lf 21475368992)) (node (lf 125909316706469) (lf 137999849668640) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 7453232280287582666764) (lf 3457353) (lf 3457353))) (node (node (lf 87046200935750735069642768) (lf 774704903586414620) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 8265096213702441074752) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 138002266783818) (lf 17114718415) (lf 17114718415)) (node (lf 3473785) (lf 7969786154746709934100) (lf 3473785) (lf 3473785)))) (node (node (node (lf 40134926082057) (lf 1008900880973791243) (lf 972878684917268506) (lf 40134926082057)) (node (lf 130303739125901) (lf 15435874344) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426882133) (lf 9150593986731289870426) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007229) (lf 972852292208558088) (lf 2007229) (lf 2007229))) (node (node (lf 11879456909) (lf 136348770959446) (lf 1071946878650482724) (lf 11879456909)) (node (lf 16577405079) (lf 8265006130714777223212) (lf 16577405079) (lf 16577405079)) (node (lf 53332690034775) (lf 999876090942701580) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 666609712812425228) (lf 3244321) (lf 3244321))) (node (node (lf 120409073868947) (lf 1116998268757737496) (lf 8191327257303536304202) (lf 120409073868947)) (node (lf 15235326147) (lf 139652204838996) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 1130494776941264932) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424599) (lf 891789699013197836) (lf 3424599) (lf 3424599))) (node (node (lf 15235113123) (lf 864776895194464284) (lf 15235113123) (lf 15235113123)) (node (lf 1495254456089526340) (lf 1026937269984591944) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 811091) (lf 999910175803162698) (lf 811091) (lf 811091)) (node (lf 3473791) (lf 909808495569223700) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597573) (lf 123154362794008) (lf 7305649325995941199894) (lf 1597573)) (node (lf 15503581351) (lf 9150539909450900865052) (lf 15503581351) (lf 15503581351)) (node (lf 16040845519) (lf 123152416637000) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 7969624018563054534664) (lf 958565) (lf 958565))) (node (node (lf 1155085) (lf 15033171979) (lf 111063023042592) (lf 1155085)) (node (lf 11879702699) (lf 136347495497768) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930389) (lf 138003608412254) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293443) (lf 747672311913824264) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 774704900767711256) (lf 828759099868315690) (lf 1220629)) (node (lf 12550758555) (lf 981879283881033772) (lf 12550758555) (lf 12550758555)) (node (lf 1144037465621381278) (lf 1130496975025029142) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391789) (lf 6051225687487578062860) (lf 3391789) (lf 3391789))) (node (node (lf 121506572230797) (lf 136347495612440) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 15301689444) (lf 1630279) (lf 1630279)) (node (lf 13282196222757233557544) (lf 138001058676774) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3375461) (lf 7305604288900155785236) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 85770967367708) (lf 101165136936982) (lf 4630585349)) (node (lf 58827026571307) (lf 9150593952646429409308) (lf 58827026571307) (lf 58827026571307)) (node (lf 102762974726248130400632900) (lf 8412697198885266473044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089207) (lf 6051207670890045292552) (lf 2089207) (lf 2089207))) (node (node (lf 253959) (lf 1026922976333217803) (lf 828753601907441700) (lf 253959)) (node (lf 35737416605713) (lf 1144034160575987752) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610379350171) (lf 1103489669972656136) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 882806691161735176) (lf 3162383) (lf 3162383))) (node (node (lf 10256777031044749778950) (lf 123151745089560) (lf 972885284000301124) (lf 10256777031044749778950)) (node (lf 17114341551) (lf 136351925076026) (lf 17114341551) (lf 17114341551)) (node (lf 15504023779) (lf 1130496975293464602) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 909804095509102604) (lf 3440961) (lf 3440961))) (node (node (lf 1302683) (lf 10469310492) (lf 1302683) (lf 1302683)) (node (lf 57730333745223) (lf 8486484160886587736122) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 1130525563669954602) (lf 1957999) (lf 1957999)) (node (lf 3309935) (lf 6272631656766815633428) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7231862348606289805445) (lf 1138728) (lf 882790193923620890) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 1026915279751708712) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834291348) (lf 1026943867054456918) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007707) (lf 828747002958528520) (lf 1007707) (lf 1007707))) (node (node (lf 1433759) (lf 981901273039798283) (lf 891813892295540772) (lf 1433759)) (node (lf 1466531) (lf 119858310889516) (lf 1466531) (lf 1466531)) (node (lf 794717) (lf 137998104789004) (lf 794717) (lf 794717)) (node (lf 3522841) (lf 891787499989942280) (lf 3522841) (lf 3522841))) (node (node (lf 50031738724379) (lf 14630469656) (lf 8191327254005001420868) (lf 50031738724379)) (node (lf 12953526449) (lf 15301640264) (lf 12953526449) (lf 12953526449)) (node (lf 1099004218327990436) (lf 12349038624) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293515) (lf 7453250294686092181516) (lf 3293515) (lf 3293515))) (node (node (lf 1335331) (lf 10469572636) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 8265123235300205346880) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960177) (lf 16845832296) (lf 16040960177) (lf 16040960177)) (node (lf 3219847) (lf 909828289731313684) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605869320014209030) (lf 12482723851) (lf 747687700647411744) (lf 79791760605869320014209030)) (node (lf 130304007577741) (lf 102259413696552) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348761) (lf 9371981937213971415130) (lf 53332287348761) (lf 53332287348761)) (node (lf 1126034063100707004) (lf 6272631650169745866760) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1450129) (lf 1035947770391609434) (lf 792724800862027814) (lf 1450129)) (node (lf 1368215) (lf 954857684640268332) (lf 1368215) (lf 1368215)) (node (lf 69825364451359) (lf 1130488178797658132) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227941) (lf 6493920523659648335884) (lf 3227941) (lf 3227941))) (node (node (lf 8043618171440365453450) (lf 119852807815192) (lf 1071978764487688286) (lf 8043618171440365453450)) (node (lf 14161633475) (lf 15435874390) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846534) (lf 134702523777060) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359067) (lf 999876090070286348) (lf 3359067) (lf 3359067))) (node (node (lf 10773348923200854310916) (lf 8412580074508629049372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 1144030862041055304) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 134704670769240) (lf 2056437) (lf 2056437)) (node (lf 85770966892568) (lf 6493947550754970746902) (lf 85770966892568) (lf 85770966892568)))))))
set_option maxRecDepth 524288 in
private def p34999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c010827b1ba209d46e2805505a219cc333866306a20d8c34e91b119a51b4e36980d3243d1b4e67d802124ae35cc075808f0ce619c433792591b8a0a3490f81c7038606fc7018d371aa606a40c386d30296051468a46d3820e019491292390cc64944063813b0da21b4c34886950de61b8c0eb816702ca13e41218a4aa43f008492b82a30cce198c90f4d159a2a334c02c91aca43f487c1a8525b8fbe1b8a92cccfb0042495c6b980eb24720a8c047825b0cce1994331827104b2365c017803300861cac6a98187014a1ad434886e124b20d4407081c703860fb47018d371bfa041c2598166a4b3008490f92578ce619bc333828b051e026c1548de085a30084339866f0cce198c06480cd019e0d4416880f905160a3c6f0c1e904b11d263ee8748804300846f052558de6075a928c10700ca4942927c6670cc60d44072835307fe0754063922d0de549263338665245302640be42458c26181c036806f060900865288dc50cce198c1228021004601ac06580d901b6483c66983511aa60d7c6b992290d3a3742122c6670cc649241228dd106be0d44920c0cd05b109165288dc5048a09746cb825f19f6015404b82932492199c3328d732472493c669869d030602ac066817d05de0bb46a98d371b66041c0f292408d3b018c07992390526024c34e81c7038606fc7018d371aa648940a59253820e031c928c6bf0d821b0c34886950d321bcc37186d503ae059c27b813c8d3b0a4c333866306a20bbc17683531a6e36cc0a5869ca49f0154926c0f501011cae0df920e8d3b08a4079923903aa1be434e872b059149260678a511b8a09141518dd104ba365c12f8cfb055a36cc0f2829101be0bbc9248d36a497019c10987010d221aa407892392482052c0018078a4930154102802f241e354c0db81071ae64904921c08119a54906033814b045204ec109923d8dae48ee3de8706a45704ec03c8b038da21f7435448758dea1a2e3ef86cc848b1a2c6f0835f1ba2091458182071b2e088c1768db28d171a2c333866324560d42345c68b10e948ae1228b03055a0a8c6d98dd10446081c6cb48758cca21d406681c7038606fc7018d37245637f48e98df508ce2c6290fc35f1bc129463338857813648ea42ac6a10e111a2e33280d301c2071c0df8e031aa612cc92042458cca198c5338a5b048a071c90f8e02848b298c3338a5110b648f46e28243048a2c0c57185ad0a76215442b88590cca296c3318a67041a490c1a880cf055a0a8c6d98dd104261c1434c86c30d16031c07680f119f6334c923c04b01011a2e32c922507be1a2c2d192458fe61ed63f287b4a48737841a98a630cce294442d923d1b8a090c42a88590cca296c106835f1ae63744079923107fe0f7c920c3e91bf948fe38480c70d421b1a919c6670cca48ca91ec66724770aa412a420da47235ca103c207003a083291cc1af0cce19940d881b31aa634dc91bc099246502fe06080bf246b07941095209a41234da919c113030148c6161922f818e1c94916c7dd0d7d48ae6a98d73245219cc3388665096627640d481a700a602ba914c183030a061c68a8cfb244f014c05552258cca101c2018df523a637f2911c2a30bc948865338a5b243f13f452c521188aa04ca703c36306a12c0e33786650c1e17fc2ae855b1c0e0f9458192111611381e02e921f1c0e183c30383c31bea146c9058580a43f020c669521d803e486e0198204a4330144041521789fa2c6a90ac63124271a1c353c7ef0d4e1f863f0866ca4230f746fe520f8cce1994906c0990301464e3159192a4170bb46f0520985de37820f9c6670cc60ac42ed80e106a107c60f881f30c35481e31685910c8d06460af8190a40b18ac8fb46a38fa61a8c39f8354a407038c28f46558c76188c18386548d4b1e6c35292018e860d5a8ffd1b9006947f60e98356a3f714a43b587e50f2d47e60e78356a3ef196c34451f58d461cfa325c61d0c951f263e485fa8edb1f543b6477f8efe1fc437451f380ee120c72751f18f0e1e7439a51ef8ed247b63f8877e8ca3188c32851eb88da1da43bac7f10ee947a68f2861aa3cf0b5c16780e4a3cb00bc0188548a3c70cac33f51e1854e094a8efc6090c02127c32851dd8a521e663e987d50f31476e3108475085210fa8ecc01b00620e528ebc1eb03d2472a8ead1cb013607a41548252a3a7027420a837907d94746096802f0411473e16291cd8e021f7439243218cce0c9419051cb8cce0c828e4c0cd01a214628e3c3290cfd471603883aea3871d3c8e0c7bd0dad46fe06b80dd006946f630f8555237719b43d187d50fcd46e60f581ed0c3546de0388415075d46d631b8516a367107c07251b180d602023c5c7dd0f1546be085812e8caf188c32b51ad80d646ae07d8084a35314bc33f51a7998e12cc66643e5813a0dcc1f2451b881e01c41b883b08a2f146c0708516810701ac07e808287cb10341f251a5881e0eba8d1c66d06aa1f8c3f2873ca343136432f83dd0b5e12d4336877f233f1fc43f0519d855609528cdc61d0c9215448ccc7d10f431f943d051978cda1c843e187e8a32b197c26c83dd0975464e324868723231f3c8c7c7f10fdd463630e862f090a192a8c5c11b02f5462630e859d092619328c3c431086600d28c2c4d50cbe13dc21684b4a30711ec8c046478c3a191a8c0c3a50799) (ReplayFast.packedGroup 6 0x19c52886650cc600bc014803110b2033407081c70bb60fb42b2817d037e02ac935820525ae0b443328a5b14c648bc1ef92aa82fb00a4018866501c20fb40178295041e019c0b5926b040a4b5c52d8a63245e0f7c0be4859806200a401792bb05624b0405f8295041e019c52886650cc6199c1a88353040a4b5c52d8a6310b248c41ff83df0bb60fb42b2817da55636f205fd2bb05620a5452886730ce219943318667035e02dc974835105de0d4c95e8099241e05f40178023003604340d68205249a4b5c92180bea5db35a40d98d2ea5d708a41158cd0a57b4af468b81b11a314ba60d78d59036206cc69f92331a3d4b9e2c491d325554aee15992baa5cb04ec083810319fd1c4e3ee8712a5c7071c29052e180d603f404452df8cca36f48e98dbaa4bb019c14b925ca5bb026c154866704b2077c91c52db83ca15bc10d52d98f9a1c1296bc223045232ca96ac6730ce2006c025804f009a1cac92b8cdf035235546818d390316099411189bca5a71bdc964c7cd0d594ae6033822925711a6617780b525224b2468e86990366355a948c667011a02440498d3d1b3206fc94852c981ce03c465a806b25911a6605a8d1d00ca08349678297018e1b0c34c86d51aae4b4c0a58145196a341c043c06b009a021a969d2c725a3019409d52cf8cca101420492cd9b4e474c6d252cb80ca031c93e8140a59303c40768cb5248e3382963c101020e4b1a397c7f10e5d4b1e3958d3ca58b1994961c09d07d14b0607980f119614afe04b80aea57b06cc0db8d38a57719bc2f252b9807601e295bcda70ade37aa35bc7df0d6d48be91782c4a33f199469e8d4d0ade474c6a547c58bf619b48cf87c48d4f1a9c34452b580aa02aa958c0952562019c0e192ad1b7e4ace0dc92afa55e031a958c06d01ce03c40768cb7248e338a957c6c30d321c1410c47038e061f7c38a52ad88364a4a955cda7198e4a7407891cea55319cc338804b009a06aa94dc40d25351a8620284091bd51a4638087090d221a84354875124d94a9e36180c6a54b031c35f86c30d221a64354874d24db49b403e52a38f9a1d32950c7090f221d4294fc1df04b14a760f28214a537025c94cc66507d14a5e309860706094a561b5846707594a4e33286630a414a4690782a9251f00bc12c528d85520962945c665080a1024931cdcb23a63722919c099246502d605a925714a20bb49318db6a4f30404083872b1a7d498e10682ed055a01bc33986670cc6024c941836306a20bfc06681af038e06fc6928d6124c649e40a28081009a343a944c079000604ea943c3ff24e54a1605282c30d6e1f7c393528385da371a940c04d0101381e04e840d01c90b463398671035219946718d7b1a7e35646de8dbf04ca061c25989d8816b0bb405a82ad041a482c70381af038e070c0df82d0a4ff49dc063527b8f9a1b52168c09705a2371c93d805500de0202931c2971a4a35846a28065020e03cc09d926324fb1b543e686c2a4f749ac6929279997a019414b80f11ac23514931814b020e49de36291c1027549d693a8cbc9c0f0ab433986670cc6381a93ac2351bbd49ce06386c7058e49c6350872ca4df49bc6a781bb1a2d49be0db81b91a6549b600383a8a4d702440498d3ea4d3079c02a8204816b0ab433986670cc602d41a8926785da0d8a930c5c115c9492e69f81b71a3d48b63ee86d0816b19cc33782ad012e0b44143806f041a03340d781c7038606fc92f8093053648b405a82ed248e492a916c06f1afa346c69d8d551b1e03cc205922d24a605140a58d051966014c040522d812e060c0c280ab00a6341205ac20d055a025c168925f0536024c0e181c7035e0334339866f050e02d46ad8d211b9a102c9168cb9009602ba929c06524a548b6032803d01de052c34ac079018e48b435440b5841a0ab404b82d124be078c0df81c3038e06bc07086730cde0a1c12e82ed24c2025c33280b501e61a541f48d68a4cb119c0a052618536024c93087250d221afc931cd251bb6019420580c6a4c30a6c162525f85da36da34ac29b0126199420285a1163e092438a86950d82031c0798d39096635ba925cdc7045e32f2905c6730cce198c0668e069b0b025c07c80ae8da7361465983bd1b111a76333866304822a242e08a8285a3199c0f78258841b482c010c69d1b2e1b4c1688db3004208949254021841a0082928c3531a29490e8e682c280431a746cb8db303c2019c369809705a2008433386632486374415182731b8a024c14c925124be0d441af82130e0a1f3412286c301ca0ffc063525f80421b4c1398dc50532024c03381c71c06489492ec0c70d86496634c8705246949463698d7305a203bc925ccd3009646c2921c69d1b2e36cc0f086d3012e0084339866f0cce0acc14382a904b200bc3958d530122490c91c80f31ae5490e33382a90da6025c12c802505a20ffc91280e5038e380a91cc29500ce031c90fc6c30d321c14109469d8da60b44010827504f601546e28dd101260a4c34e80d9035e071c0e18e031a6e35cc912806501e6031c36186990e0a482c6d992350452490a34ec6d30d3a060c02a82d1015b025c0565209836e04ea34ecd730d3a036c904921f19a5482634e82ad1b661b4c010827b1ba208a413a8dc503ca0a4c9259208a43f1b4c02a82d10101345616191cd042533ee3ee87008d3b)) (q (ReplayFast.packedGroup 6 0x19c40df81a901be018c03c8229044a4a646c6932fa602372a94cc0e101a64a62996c1bf0306052c0d780e101a6018c3328d3d0122041c98b86d50f9a1b940b3932d07d2369a996c4b32657071c6d553298126023c04a932799c64a6c6de532581c2037c3318401080a37bc70193238af6176a912c063007e0f2403d4a578cca295a6c4c4030816101c91285db0af60fa46f546d381c2034c03180730cca36348e983ed1b120d941b984670da60e9a990c565044149b607080df00c6198c2ed857b0aca34b469a83c324d94a7e06f80d30cce48d4109929f1ab148ae03192890f221c24109800f000a48aa944c0630d621b64944531f8816489298ecd930bfe370a392c0c70d7e1f7439282c8a50f347c2d09286a637096c16c531984e6336298ac6650806101c69791d31a594c3e14c81e50126198c3628707018e086c2b285c30bb648947014d0f82a2052c6878d2525ff042c8fac06d0386050a6bec6671afa36d46f0c09b1bc1371e0858d7a8bff07a42ff4d7b80da07140a14d6b83d20a2a6aac6c907561d4e39c875284e7025c333827304a9342e02a82751a0b07a4102496f81364bd24a8c183030e4ad467445ff8cce026c138825685a316742cc822d046608d46aa82d10bfe371c1768d451a1e358417f81511a1517fe168815b1a06473c04c85ff0c1e19bc3338dc725ea35ac68d8d7d0aba34146bd814712de0b4c4a84dc79b3e0d7c6cd4d6ba3ea4bbc1028d6b04f64a0a6b5c09925ea19bc8fa92ef040a19cc169828a85a324cc168495184822542168d2ff05a2371c1768d9a85a30d4c1af8d451b3e36046b08d2505a209ec083814b19d2061c8d54d319ad634c2168c05905a14bfe17792fe9aab16741168233046a4c546aa52e580c603a498c4d558c86355497292ff85fe367a972c6430611355697f92bd263a342c1848d25028e343a685c6730ce2069c66f8d0b257a018c987807b26361abc8e092e499bf03bc0748d5b1aaa4ad466f531b8bfe183c3378d1d1a3634840f3931b040a081c02e855a9a1700e401d8d0519ae4ad4685530fa57a018c6928d611a1e4c3c972531d8122018c309860706120c146c08dc71a4a35840f38059020e03bc0a582050276096c13d86d119d21f740c380390d6a029298dc09100c6096c13d82ed1a3a355c670931701de061c01c86d7014a1ef435d5319814a01ec96486b8a62f041c09d53158c8608d498983091b8d4c4e3318667262306fc1518350a61f03bc368803b0fba1aa403d530d8126091a96ac61d25a94c1e2e9860f0c0e4c1a985d20f021a06b2977c02f0e550d6615d8358a3eb026433986710cca199c00d805900aa4bba387d1f50e1d4c1e207857ea5f30a7c12c52f58cce4be26b9c5e11ae54a1e2f08d36a4731fcc398c7e50e6146ae03180ef0366075409d8cfda4f61bda590d20f021a473c5908cfd02a23462681ccff12ce473c6818151029648e2681d1cf1a32051c4998d0299ff29e48d58d4119fe32b41148d4505da34f267fd287010e33fa8d5d28719fe4bd4035804d23554bd665692f51a2e34e40a58966a5eb4a1c67f810b14f219cc33893071a7a089469d8059025a06a404b80f725e94c261168d50a60f0bcc6a2530580e2103c1b883aea60734ec980c0f704f60b6297fc3091a894ad604b80f704f64ad297ec0cf019a0d4297dc7d30e7d4a1e4b392871a894be60f782a704b14bde4b38b73024227b297ac27b015d4bce32492f18cda1f443f287e2a5df06b40bf52eb8f7a1b126b5cd6b1a32055c6554d6b829e05346584d319a6235ac0a58ccaa5ab18ac32452cd8d32366a954c7f30f031f943c052879a7205141778d16a4f316fc2f247d38faa1f4a932c6c7018d490e2088520a473345c4998cfca467473c6a2476b8fca1daa913c35f1a891a2631984fb0d11488604c866704ae095401780df241d485e2c5919aa39f06f49194b218296051c68147ef8fe21fbc90246cd8d9a1f7c35540bf817e293a160cd3f0b42353205fc2b3058202d405f8d9f0456377a27fd1a7195905860b084ff1a9d0b0633382b10cc60b041a880bf0ce60acc1b14afda42e2c82160c2b1017e294415986730cca198c07081af037e070c0e385db24d60d8c94b857b15fa37546ed9221080e0ae41608d251a8a119c08392ca95fb19943318afd15ea2bcc27e8dda99b7104c072494d85260a546cc491f80ca36fc6dd92790376499205fc0bf149e253448f82ed010e32d411a8dae94af101c20192cc923f0bbc17686730ce2069c68e8d571a7a341c0a28185123d2536395802f00360bb40418cb5040a08bc6bb4933821a1caa168c1e70409083e06680d3244d05f60be820f19ae061466d420f831a061c67f417d9a0634e40c58cde817f05f405f92bb14a20acc33986710bfe1844041801b00960134027805125aa1cac17781a908ba03cc168893324d6088c10749339a0a051468d420f94a2083c4de8a5702423422168c9330446199c4a38665129a013c9548d3b02be247a0bec0bf257629443398671258205f400d872b24d60bbc168820f04524b5c6588cab00aa01640d48ca1194e06340a2891e82fb0bbc528817d0e5649ac95d92c1017e0b44975820e90b34a1c2ed42d1996e356468f8229029624ca107c2b1052a019c33181e524720ffc2ed8565239e4a720bed2bb05624b0405f8295041e) (q (ReplayFast.packedGroup 6 0x35541f68d3506e635226abc063029604f26aac07512de06fc160cd030582354a69bc5a107c134d636187cd0e9a0d940198063077a4c841d44d219a3610241064d1b8bc202ba678c2ed1ac133861768dda87570bb469240af80ea06fc0d780e101be018c33180af1a82070c0e380b51ab634846e685db0e0e052c08385651b9e37241e1840708ce04f48e183aa8e0f198c991457b846a0f0c2bd46e7a58a37aa2bdc063254902be373807501c2037c33185db0af6159405781bf12de49ac0d78063038e35646b88d651ade0a4c0e183c3080e346406384671aa91b9e05a80748db3474c6fc46c5829646aa057c66f015e1792350c14b262d1a0e3508df5080237f2057c6c5037e01d44b7926b035e038406f80630cc6176c2bd86d904b61b9c149825d04be1c1c0e38e010d0633e4057929b0d5237e43ee932519bf1afc063470780ea1c1c0e282f31bb51c1e0a58cd924d2346a057c0cd01a6018c03f8079078600dc0578cf08dcf01d4362896f0dcd1b6603a86c512de1b64373c1c71b7d1b6633780750ce625bc05f828b25361b1414981c700ea038406f86630bb615ec0df896f24d606bc03186831bde37e4200922e8d8b01d407080df01a619943318d890cde179403a82ed00ea070c341896f0d8a0a4c6db46c5837e01d44b7926b035e018c06386bf0d861f743e686a90e9a1b54936814b262e3512341c07500e60bb493a4075838601d20c4d26b1a7e07943564075838e01d40df81af01be034c03186671a2e347469980910d3e4c540c48d1f04b200cc0f48d1b044a1a0c69b829d0d8a1ab407880e926323482362c0e101b215942b783b71a591a0e03a81bf1a2e071c69980d301c2199c06f81891a3e096468e81e91a36089498a869f012206bc03186630bb6159436286ad052a1a0a356d23f0429062603a81c71a664c5468e869f037e345c04881af01c2037c03186630532062469b85db0aca1ab410a87090f221b1c06386c581e21a0e2f08d20831301d468e8299038e34cc98a869f037e345c0488c9d035e018c33286590cc6199c94c8d2f096616846418bc10d060c3468c80ef018e1b043ef86e30e2a1d7412483e10b6e00441b6836f0f8a06240b346ad845a34d234fc0df01a6199c0ef81e504b2347a34cc29501c2037c33185db0aca085415cd1cd0591085e1698a5080eb085c0df81c71a720ae410b8075045a35c203ac2171ade0ae410b8075052a0a746b98d5a80eb018c08386991ad212cc2018091035e038406c8073253e1c243c886c70d3e1b6437380c7262e05040b392c100ea119c0c18d6519be07841d7836500291a660d780e101be034c332866723a60fb46b2803308ce09640a08d590dae0a6491d92348573355c10bc6990572085c0e38dab14ae4b1c94881bf1a7a052c07781af01be018c98b91ab0dae061c3de8ce10d8a09cc0638d99053617846d94699838e0ae410b8dab258e052c0778139035e038406f80630c1e181c3318d9b252e1a642ed8daf0b0a08d4356807f00f248941e58037007636846d48d070da30dc422a83948d5b1aa435687dd0f9a1b4437b813d0e0e076a69dc22d1b9d339602c812c8e0f199433184f709f62afa10bc1bf035e4c0c3838d411a8a0d7c10b4707835e4c0c0a580ef00c60244083931723561b4436b8183030e1f743de82170d521b143838ce9265e0d7c6724ce980c6089401e807899cb33a495a8d808e334b2439442b986a6052c07781bf035e018c99682171a7a024498b86d10dae1f743de86b50d521b1438c80c7057235dc01e8079046636ba15cc0ef019a034c03182b900f200dc01c8ce1256a02ac6cd827512990ae60df8d3d01220d4c07780cd01be0ae46cd92b505b2338412d8039261d1c6652b932a842f052c07781bf035e4c0c38c8d41042e34ec2ff8d3f05324c249154217829603bc0df81af01c2037c0318663044a07849159289053a1e446a98709042d1c660d793031b26052c077806301224c5c36886d70fba1ef435486c50e0e1c64672932f0072089403c5303829603bc114829524551c66031814b035e4c5c36b87bd0e0e1b443ee86a901de038406f86630e324c749158079053a001401e9303042f085c998c5650bb54c76112822d26394c3e0c380a4a60737142ff8d968e33018c0a581af262e1b5c3de8719012203bc07080cd01be079414c82d904b609240e3930e9b27052c07781af01be018c9818091262e1b4436b87dd0f7a1aa43628707266208a4112822d265e4c046c9532f835e038406f86631afa079414c80c704364a2c2b285db1ba14cb61a981bf0ce619c40d4932d260602443398671037e06a4031814b035e4c0c98b86d10fba1aa436b87bd0e0e4cc411282290daa1f34372810703064cbc0b384b32666071c6e6533381be4c040e38d8ea663052c07781af01c2037c0318663245601e414a8299053a001401e8d7d042e09cc2b285db1b894c0e0a580ef037e06bc06f930324560a5414c8d4104e634fa981c1bf01be08a41129302a65f060c0a580ef037e06bc03186650cc64cbc3de86d70df24c5c09f81d71a9a148c8e985171a96119c6a7532f829603bc357932f26614c0e9818d40a65f1c1c3398671037e06a407080d30cca0fa401e800501be36349998229265d4cce0a580ef035e038406f80630cc648ac10b829d0aca176c01053318ce6) (ReplayFast.packedGroup 6 0x18c14e856f018e4abc35f82250fba35846c086f31a1e25440ea472d83721cb2690c299246933e607f882a8ebb1f7c3ae482b81360a7c072482785aa0392168c20d0cc60ac42ed80750cce0d44332851d00e619cc30786070cb214c421183630caa161417780711a620394403882b104e187416891928e9b031c93e813c82bb0574332866300ea33e42904007818e1afc36187dd0f9a1aa43a6807b000e0e9a68dc15b05fe4af2689c2a30dad34463328d07813a0fb267cc41102b9338614b829d1b352a1603782a101c9083e30786070cc6083a38ac2af0e0d083e152820e8e13026c36087df0d261afc3ee86a90122018c3338259003a00bc0ef81e91aee00f4117801500fa04141e083bd1a0e36a49088da08dcf1b9c1d78dba8dcf0e7c20083af1b791b1e15586d284e7107c290415d8dce05720b1ce030e120a6c204809100c60794363856f0d5a08a46e6415d82c605740778d6e82c30a7c139415d82ba058c7018df9080a084c6df85a102c21c266708daa82c305740b18e03042636fc048815b0cc6199c3638dcd04522b4c92e816115091b1e03a86630cce0a8c38a835084270244031866701364bd41548dab04b20a740ef81e91b1e089410987090f221b1c39680c687d3027420683e899e34b346cf46d7813a199436b416382c61b9e20692c48daf103407f86e707d9173e36a891f1a3e0bbc6db41638966057498f81b9012237f40b185cf1b7a0ab415183df19e1173e15481628763031c36387910f7e173a0b1c15d096637f40b18dbd05364c7c0dc809100c60ec406383df81de35a21d8c15d096637f40b18dbd053606e403a80630cc6199c36187cd0daa1c141a883df0dae369a0b1c15d096637f498f81b9012233e40b183b099f303c40748dcb04e633ca678cda71b962f0e114925c8daf0bfc12586a11ad10ec6031866701364bd412c8da7004a00cc0ef81e9053a363411286ad0aca0ec495b43df80c648d41148dd706be372a0b1c0d702ba12cc6fe931f03720244031866725ea09646d381df03d20a746c680c7044a487a0aec66502ba058a126c4192589058e15884130dae37e40b1809100ea17846e686d31c0236fc3968293046a03c433185db0aca018c2bd8def0e0e36ac0f2929d0d5a1c141ef87cd0e2e09322bdc0f1080215ea396c1b11add0ae611482b924691c561af8dda8daf0ac436b46d981e2101c2b6857a8daf12cc0dc809100ea018c33186670826176c2f085650da64b146de8dcb1bf60d440788293046a0d4c16487290e5a1f343c887050d8e4a740638da7080e1c1c6f546d38cce026c12c80250ce619bc333809b04aa096407281e90da5058e0af81630dae1b641588d3300ea198c333835106a61b146b746e7804e039236cc66502ba1b62371c25d017d1b6625986d702c6057c03a86630cce092c158835106a61b146b446d78dae0bbc6ed46d7896619940ae82ef1bad1b4e07c828e8d93199c04d82ab04b200cc332841907d90ebe209860f0c0e198c04d92f50556083e2c285da82bb027420c83e8815f1c1c2f08dc880eb02bc0778cf100e902be03a81bf01c2037c332815d015e352c8e987071aa902be0e3807512de02bc68d820d0536497a057cd1b00ea02bc0ae86d305da083436b86c90cca474c0df807512de49ac0d78063018e1b043ef875d041e0ebc69b8dd6875f038406c8365075d1b5e0ae8dd48d9301d44b78db687571b24063424b9a6612cc697420f838e083a123d2df080a3712107c15d015e06fc03a896f24d606bc03183ab0da6070c68d820d0536031c36187cd0daa083c69986a11add083e107807512de05741d581bf0386346c106829b015e1b4c93581af0cca12cc12591d31ad2091c697424b82ba06fc03a896f24d606bc6b28d2d048f052c929420f837e01d44b7926b015e057436981af00c60eac68d820d0536031c36087df0e2a19940c1815f041e092c6f7420f82be060c0df807512de49ac057815d0da606bc03183ab0386346c106829b018e1b0c3e6874d0d821f7c38a866509661b5c8e98d691a5e06140c38d1119e64ad4107825b048d1b5e25980e10dcd1b4e33285e1263e37bc99286d8849735bc8e98185030e37e46898cf90b42083c12d824a87574b7c2598dbe82bb06fc03a896f24d606bc0318d1b1a4205746a98d3f1ae20a6c063415d8cca057433383ab1782198c5e18d1b073e183c303820d0b8215fc5df43ab838e070c6908d1b037e01d44b7926b035e018c10686d3018e0a6c36b81071a3d05760ae81c31a42346c0df807512de49ac0d780631a520eac06381c70cca198c692820c8757070c0df807512de49ac0d786c10fbe1b8c0b38107075534a60e18d211a3606fc03a896f24d606bc03181631a52031c0e386d780ea25bc0d780e101a6018c332820d0536356468f8dbf08ce12cc6ab8dbd0dae0fb43de836506e61d3c1d383bd1b7134a60e386d38d861f3436a8075035e018c1768d610d42070c690807501c2037c06c80d30cca34cc2598d2f07da34d41b98d2882bb057c0ae81c71a3608340e1807512de199433186d31a4b0a6c68f8dbf08ce31642e48c5c8da7070c03a82ed1a4206fc4b7926b035e018c06386c30f9a1b546b08d251aae119c6ed4247837e01d44b7926b048e092c0f18d971b1e16843694d719a42346c03a81bf01c2037c06c80d30cca)))) (q (q (ReplayFast.packedGroup 6 0xb4404c924903021a0c0c181010bc20ae42d0820c847f083c03a86630cce0ab417f82ed06a225bc33985cf06c6199433386bf013201d40c081012492060c331835106a602bc6818b210572090c11f82d3128d1afe05782c11a7e0a4c2f08d408b9f083c03a86630cce0ab417683510ce6173c1b186a18cca199c04c80750302040492481830cc60ab417f835106a625bc037806302c62c8415c80d107fe024c92780c70da634622e7c20f0b8f0bb40578d44841f184c303820f05a2473c34185c3a6260d7c18242d181de02bc69c420f80ea199430986070cc6199c168829106a20d4c2e18099239e49240c08305030600bc080835f04b2083c15c45c38cce01d4331829106a202bc69e8295244e3502168c0750cca199c1688099030200bc94685cf0e0202bc681806300e6198c33386a1041a1b042048405259e170c2e392df04522a2412092aa8d43173c1ff86650cce0b4404c80750302008c924893305621a822e7c2d10d860aa42e78093012a36f22e7c0af1a061c0416886c305520ac4360820d00c6031c35f87dd0d52173c2d08bc31b4d1b0e3328667013201d40c08101005e49240c191cf00c6198c1a8825906a62c8415c8093018e1afc36187dd0f9a1bcc36a81d502763462168c701015e35046a68d3d0e120ffc201840505a2353a384c229015e353404a8063018e4b7436192591a7d1c0605780750c26181c331866705460d441af923306091b9e03180c70da7018c93b42478cca474c057807500c610643648d1100620dcc9078d491a82352c69e8d3f007e0ef4078822900fa1aa43ee8701048e4a72363c25b05891b066e58db50b423742350c0e50ce619c407c81ac8d0703bc0788d5a8b9f1994333809900ea060408691cf1b6a342468f8d99028e4ae20b1c6730ce219943338162858302bc16042b99a3e1b146ac42478ada35420b1c09924920604011810d01ca03dc0d6415d8e921aa2062c099251e0602057c0af01de03c46ad80af01de343a057c15d00ea058c05783ff018a0ae410680b50d06102496786d3048e08a42e742b9815e058c03a86730cc6199c2df82b106a20d4c350824d24ce03141ff82d10d820ae452b8daa8d83372c2018dcc8d4316fc1ff8075042609343738dbd0e2a100c1688dbe8d074a2c6e8421387fe1b1a057c16302ba02bc341820d016a008410986a10b9f018c03986650c1e181c331866715022afc55d85c1048216849738ab88427058c34180b500420834057815d0122056c03a80630cca183c303866304261b4c6cc8229157e2aec2e08ab90b120e7c96f92b124964aba109c1630d0602d4010820d0122018c20885cf018e06e410945cf80ea198c33380e306a20d4c057840f0822058c34180b500421b0c3e685cf0b921b046d245c980c608a42e4468382c601d433986630cce0ac41a892670cc60ac40b180750cce02bc34182930e12104c1a883530b7e024403182d11b5e36ac11a81b90e491c26057868305261c1e03a86630cce1b5e158835106a60ae603182b88d0701d4158816300c6104c12686d31b861b5c38382ff252636ec1e186828daf02bc03a81630562104c3698dc3046a198c2ed8565049a36f42df809102b6018c30786071b320b442c2894d255e4ac493746c181c61034384836b1b4d02be0b1815d00ea19940578dd1016a366c36b8dc90d82103c3698db50b4234ec55d46d385521b4a36bc0b51b36374433986650c1e181c3378667073e15bc2c48c7d177e2ae411286d7047216841208dcb163a4a6c14546d79b6a0aa46be40af82c6024403a80630cc616fc20982b11b9e1b4c2ed8db50aca1b5c0578d9b05a208b414c92b31b991b5e15884130cc6176c3078607073e4a0c2c246c18cca498a350c22919e11a0e1cf8dbf1b7a347c1b5891f08ce1b6c3a983a68043338401045c981c6035c333825904aa077c12d8d14841f253414c8d9a82c7057403a86650cc60acc107806f0542058c1ff85c9015e083407f80e51212171c48145c985420e7c36b85e10d05058e1078d1b041e0a844b7806f056605740ad80750ce619c433286630cce058c1a8835305fe1724057820d0d4203fc36b80e5012e240c0d485a1108a35a40c38cf28d4301d46ac8d1f01fe052c08380e52356025c0c38ce28b93024403185c90d820a6c06386c30f9a1b5420786a08d83104c2078df48b93103c6dd4163841e25bc0ae80750cca198c47f85e1041a1b042e4852102c523fe107896f02ba104c10686c10b9210440b146c1841e01d415082ff12de057404880631a3e1b5c14d8d2f018e23fc3ae86c08b9302443328663020e119c62c8c5d0b924b2a350cd2d0d42359247fc36b1a6d058e0b18dbe8e5b13ec62c420f80ea083c2f082a3041a4c7c20286d70d064ab46fc420f8cce0a8c03a866306a20d7c122815d0cca1cb410780ff0dae17840728da7041a026c48185a11b31083e0ae872d0bc2083433382a300ea198c1a8835f048a19941078dd523a603fc6eb80e50136240c2d08db6841f1cb433382a300ea198c1a8835f048a0574332860f0c0e0e7c107820d0b1215bc47f895181fe0392396c95108221cb24a8c667054601d4331835106be25442078dd48427084c6df4d0f80ea198c151866706a20d7c6b049518826083433382a300ea198c1a8835f1b3e01d433182a30cce0d441af83530122) (ReplayFast.packedGroup 6 0x153e30f854e8aa3187c2a847ab80da4a023d2c7d50f911e8e3ea87ac8eef1f543bb46dd8faa1b723cec7d50f451c263f287088ec31f943b0471f8fca1c7a375c7e50dd51a5e3e686968ef71f343bd46ff8f9a1bfa367c7cd0d9d1d6e3ee8cde8e8f1f743ad47458e8e1d1239bc7470e6d1c8e3a387228e231d1c38846f18e8e1bc236fc7470dbd1e6e3ce879a8f0f1e743c347718f3a1dc23b3c79d0ecd1d663ce87588ddf1e7437747938f861ee23c8c7c30f5d1d963e187648eaf1f0c3ab478f8f861e923bec7f10f651d7e3f887aa8e731ce43e047538e721ec2392c7390f251c863c887be8e371ef43be46f98f7a1be2349c7df0d251bf63ef86fc8cdb1fb433647158fd619b2384c7e30cd91c1e3f4866c8d371f9c33645fb8f9617ea00ac69b00291a5e34b80148d271a4c00a470580ce3482380c10700ca4822122c1b104891a2632d86888dc3026c8f046d780e24692059c09701651576312855c87cf02741f343eb813a0faa110c06f0441096604d825884a3026c12842538136094a12ac09b04a9095e04d82568d1f198c347445b8c4e116a265c6650995133633284cc899f199426744c98cca1322044c06b011102ae04b80aa8163025c058414380da050a2adc6250ab5158e31285628abf18942af45618c4a158222fc62708bd1166313845888bb189c22e46538c46194a36ac099231505ee04c817a82f302640bc417f813205fa268c66509a10ece03883b2876b01c41da407587ae01d2168c09b05a11b4e31c86508d8b0de48db46c38042334a360c02119991afe0108cca8d430084663469f8042331234ec02119811a0e0108cb88cb3008465b45ff804232d22e7c021196517260108cb08b87008465543f58042329a1dbc02119410dbe0108cac86db0084668424d8562336a125c15703ad09160488105030a059210bc7c30e41083607892b8834b0ca414341a3834a19f40d1417d82fa061c0c28f0682fb3cfc0c58fb682c301c41db40758c26181c03a91cf0b85020627d8b1880eb0a8c30986070cc6199c040830503860d4410b816101f60a8c303861301020c140e182450ce619c412581a9041a01d4940817d109e058a03accff0ce619c40d480fb048a1994940817d00ea28ca125c245049908361ee8081048a058407d86730ce206a4332866f0cce36dc940817d13e6090410689d882c30b04040c2a3012a198c333835f05de0d4495e80d301b203340e3824b0102199c151866306be0d4406680d902c2491c33382a30cc60d7c1a880cd06de0b620b0c1610cce0a8c331835f06a2071c0108cb509fe0db4010866515764c04659822719a10db60108cb119fe19cc3388665035232840c38a3282c3092c33382a30cc60d7c1a881c7019a036406982ef257a02541b680818bfe058452882d104b600740408021195a32c427f8cb31942041c021818701d602940b386b507db1f74370436d8cce0a8c331835f06a203341b682d901b2491c1b7c6730cde0836106828c86db00841f6424b8cce0a8c331835f06a2071c06682ef05720acc04a86650cb2347468b8c9d0d3e34cc125840305b2096c1fa8d1f250e0a645f0824919062f0438b871b061a0d543e687910e7a1c143af87e504360f843e3863106da0dbc2fd43f585de199c151866306be0d440e38d170496327468c82b30ce619c4332865902c206a466c818713fa0fd41f991a28b8f023c07682650086029209dc103028a04ea1f6ccb70bc2168466943df813207040b142d18cce4be2160c02119790ae603280671a3909ce06680d10a41093607d9246848f026c8ce42438556176a042c06b010908fe06f8520810b013c04240c78a06031c975878e841f012c035924c841b013c8d6418981fe103c0724181885a46820b1c0ff016f1044072408b80a2022a057c0e50052050a03ac4b31bb50086331866700ea008405782ad06a20d4c17f80b703024af4107841702c5060605b8243015d02de05780750cc6199c15682ed06a219cc1b180b7015e01d43318667055a0bfc1a8835312de058c123820f083e083205bc5c7015f01d433286630cce062404e80af030200c41f680e3082e0d441a9820e815f062404e8701004202dc06080af00ea199433186671a7a350411f8d3f05520d4412c8353006617241f6423f8e0202bc6a08d3d045219940c491d307ae340c3078607047e08342c4919f0d3a298494d9256847f008405b80c10e0d062603a86650cce062404c8181005e4a340c491cf047e0834123c021015e340c97485a125d908fe03a86650cc6199c158835106a609cc107c6650cce026403a8181020249240c191cf0042083c36281bb1add083e68c81b51a6506263808021016e0304057807500c6198c3338d3d1a8208a40c4809b14a20aa412c825b06a2077c9284189815e008405b80c100ea198c33382c10dae34fa010c20f0312008411f8243849a02d211fc20f0312008403a86630cce0ab417f835106a625bc04e8665047e49240c086a102c6060c080841905720a6c106423f841e06242e38020831301d468986828043083c04e80750cca199c3808189030200c41f680e307fe106401086c28313083c380866523a602bc031860f0c0e34f46a58d4104520a54123820d0b1210242b7818910ce4b72107c0af1a0601d433286630cce083c4b782ad06a20d4c17f823f07be)) (q (ReplayFast.packedGroup 6 0x26c04c815f014641a4792825d1e454a7e27881a8a53b0f742d1529b87ba12d2947c09d013213ac9475299906a203c0908892a52f3e0477981871f054a56214847908814a4629d824120d70f742d44d25812e00a400c80991a4a068a834c0970136026478f906904be41aa947c42f099d4a3600c802b04094a2e04b809920ae3e5c0c68f20a513355414652878b760a2a82cc7070f1e153a7ccc097013602647919059031a3e626b4c4011ad14a161469283803200ac1044d9b9b361692940c8710b6222c2187c661061d49f627c84b69bdf37bc21f4f4183163d0293bc2a124d549d65528389152149be2f685f708d9485632d85b10b824852187c5b104821f84397830e83eb07d40fb861aa4db186c0fb91caa4d7079c11052699b0a0cb40565263812a100c3ad525f81da03cc707525d837e0c7c0bc52598c621a1a92ac3e50996114429984aaa4a710741da5251853e094a3f7c7ef0f9d493e8cc8648a49b14ec2a9524ba466039404c91ca9a9335241d35249a55212da923c059026505960db810702c948ee15182d8a46b1e6c38a4bc380922f0a919c09b05520392366c3c7087a1b3403d52278206041c77a46cd8d9a049290fc5bb257d482e08c920c8e9b01943a6520984be079498651e180ba00d28e8c1e304c24c328e6c5452387190430d51b7881215a41d44f3f882a3cfa8d9c351063a343a8d6c679034d46ae8c78684a34f14e42a851a58ebe1e7a3fcc79b0ff1467e277867ea33b13bc22c51938c76194a09bc10d02f104c609b801b0261462e28483e69ef710bc22c4f3f86f20582701c79d0f6d38062dc867e9bfb188c6fdc32d073b16ec33f43938726007c1ce4df986e60e526fac6510c1215726f7c7710e2937ae3b283fa9bb713ac217845a9baf16b46c74dd58ed61e842a785f7087d3746271838d07f5373e217845c8b4f1f843be85a69b9b1db421f4dcb8e0e1e4c2d44dc98c2a15742ad805d06ea0e526e2c4f52409370e2768dbc9b7f1e5c2944dbd82e6132a6ddc4f9097136e63b887d90c950c562fc83149b6f18ac3254db585520d426d9c5430a8200d26c4c4e11b1136be21784c8904f0b344134dab864a19fa42ac4d710a936a62ec85d71aed369e2ec80e49b4b4bec1ab4da188ee36326cdc7930e0d366697886469b2f1d943c24d9383d2094a6c7c095012635ca6c6d2f10c953626048808f039e064a6c0c7d30c9535f62088d77884603926b9c53b0b51215621584ba8ea3019c3a892a310aa4a9c00582149ae3006c1024d6f80ae02b26b4c36b078635961d4815d00f9358603284670f82470c0a04d5b808201940758d57027648b435a4d59a06a0f0c8184d57831a02926aac6250411354627881ac9a9f00fc1de83a91a93057403d4047808e048a6a2cf7b0ade3dd26a0cd411cea03a479f4d4181de03ac70e4d3b837a044c0bc46d5898a1b52181c0a50606075a69cc1792452046c2644d3780ae4afa2efc5df0cfd34d625685189a67104428f427d84fa19fa697c4f30cfd34b61be837b0c3534a61bb83949a4b04cc690c4f30351347e19682d88f4b1e943c184b49a3b175c3474d1b80da070c0724d198f6200bc0964d1786c219fa68ac053257d344e91692549a1f0d441938cd09a13135434d4d03854a0b6267ec5e30cfd33c614d92a699c30b6466fc0e30849336600b80ac99a7014c0564cd185ba472a666c32d0b760a32665c33501c9331e15181c702c533160e38cb499830d9c1d34cbd80ba0e52126c1c300da0932181c6b70de90bee18182fb0c3532e620d8160996f0a542b585cc996b0ac48d94cb388360ed2658d2d303ad32b61b8841b23891fb696486cf24f61fb403d46d180b61b42655c3970066082200ac13d23820052141c40f08490a0614182810cfd329e1b891c49943082c64ec033072d31f6311867e98bb149c23181d719fa04f25f0c75b24a92f0e21e8124977f475c1024b21804a081258cc30d0f892aee02a80ac950346e41054a5785621a3a4fec04b015927ce1588289883a0392142c2890cf60a124a3d1bb0aa5247e017820a920747b425a48ff80aa219e07c80ac909f0dc41cc47f180a602ca3f6c12508ea04f23f5c66d0fd31d141ab437786ee0dd430d47e7830602b23f2c04d23611f8e38a879b0a511f2e076804304ca1f2a3efc3f70ece1c523eec10b02851f560a587008f9b4a841d447cb811e4a12356c0670d591a6603386988f93019c95746a78cb61a9a2bdc0950af51b6614a86d88d2301a434847c7812a34da3e1c06925b51f0620192948f7f023c97247bd8cb6464a3dcc05923a104ee0d9813a831301c40c447b383664c0a27fc02109fd1ec602c82048f5f033c90547ad8042469a03ec06300f901e6031807880f7018c03d407f80c601fa2d3c65d0b4d16a632e85a88b4b19742d245a38cba168a25cc65f097112d632f84b48aa7187c2a9416581220592124c0930491059e0488166875301a41d440a5811e02921d3c069074d0eb603483ac82d302440b4421b80ce086a10ac067042908660338218828301940a0413d80ca04f209fc065027d111631084448887188422144418c4211021f0c09507c1192630e86488d0b196c342430f8cc20c3a25dc65f097512de32f84b6862b198418a43138cc20c4a188c6610621193630e864c887f188421f46878cb61a1a2aac61f0aa9) (q (ReplayFast.packedGroup 6 0x410c9cb852f252601c4037806d00d6009c00b8849107e0efc1e28cc31c963a5c7398ecd073a05341cb93711c3620b42f085831dc215ac4114865864a05e2416d29300d601c466191a91ce601bc74b939b0456219406c807100d600943d88325065a4c6441681871cc121962ae8df510d214fc2c88864907f2124297929300e201ac41f8873273a0e7470d83b91c3121ce0358399073a388241fc06f00d63a7c424807100d64e7c41f8ede8dfb1bf4393483fa5260e649b891a9011e01b403580611ca639ec232814d036603ac41f85e11de20a74204856f270520fe035806d1ca6119475d883f27423ac412f8872a743036c0128252907f01ac73d806d1ca6119406c8325065a4c647338187107d4e7e038806b272b3b7c1dc8ed4a7071d349c1801107592126038806b1db62124917ced107763baa424c06b252614bc664839d1c3e009c00b83971dd64a4c297939f00d639dc0378e9b00e23b6c06c856d245e0c9419693191cc6061c42493938c824cf2917c06b252614bc9cf867b1cee332406d80cb245e4e5416c939aa45f01bc0358e9b00e23b6c075808f00da393c0d980db004a0a54115922f04be094c756522f80c24e4c917539f80d633240388edb0cfe3bac9b883bb1da10e76065801724d20e746c2539d80e201ac6648cc3077232fa99bc223266d4e6e038806b27354a4e06e80d925254e56038806b272a46a41b0939b9d763ad41df8eb6a72b01ac9ca8682a73305340d981da8733009c00b86270c4a0e6222bc027002e115c1ca539780d601c476e8ee9077e3bba821d339271601c403590430a623b7477783bb27223b4a371c6e30cb14e5606e806f00d6009c688807580ea1a829c9c3a110e549be9378570a0874ce482183bd00e201b4298904b2162052c4065043a7164ce4821880ca723115488d5211804e005c1ca50a9996233a2821c023002e484403685312086052c854538f9d920eec75f538ba7164e3a9c6c0711f3e3ed40d1938d1e094e3e03580711c623fbc7f883cb1fda14c499c538b81ba032c9c583c307823fe47fe853108494e360c387fea71701ac71b933900d601b47118e27270e14c471a53898ade0a7495392a3075a00449655387829a4e162328818a7071d3c95191c1254e002409e53818a464ce29bfc53b0b5a15429bec53f0ab94d469a88e9ea6f71d643ec458786560c222c1c5870c12160a9bcd37907920ef48a35379a2760f0c8a0506180e201bc881822d228d33660658cd89e573cac830818b1e793cae0c681851e554dde3128e00a6eb01c40369011028e3ed29b9c62b0d094dc601380170b720e5a99fc63d267d4dbe1938350a6db037401383e6a6d7395c7138e09030e389272bd36b1c1e062c72b536b831a0614706536989ba14aa6b2c013000a35929b3c5b90ab54ac62da92b0a6cb0ca41698362a2ff01b4035917ea6c7051473553618c760c1c329535f828a39ea9aec5bd0cfd4d6e214843e9a9f0d9c6a7471980e201bc0358e97218208bc87e42c58e320b129acc63b0ca14d5e762814d1c8d45fe8b9917f1c5a01b4035923d828a391a8bfc06d22e601ac7375173a2e6052c0a88f88a2e73ec40a3900e8283086c91e8140a237008c00b81329cf301b40358e511cf2051471b5113a2e644648898569223545ce8bf91710ad645ca8bfc56d0ade45fa8d5d1ab0f294d561aa93538e8a1fea9a8c2231d754d3e99e8398a69b15b4714534b8cfe13cc1ca53499cd608ac7365347845a08d48465093a12639e411690baa68b13b433f4fdb9fb638ac1168fc6a68701c4036806b206e3b040a5909ca683208c40983a510314cfe038806f0ba2161a99ec07100de4cee29f8584a1bf01c40358ec1044a437a99cc0dd01961092944c67725114cde14a86ac8d231a4410a5335837a050a999c4ed03594cbe1b383b9074d4cb60f0829d0429426e84d822921294cae06880cf0d1a176a992c1050316059a262c4c524194c8e1c0861aa6430074096471d8532086a15ec0950b42079415e821526421c2a15ec2bd04921c74990c7390b990af615e92a1a542173298fc1d3263b36943265319833204da98bd3130c354c563b6873ea62710641c083e6a61f1c1c3c985a2a6131e4c3c2488f92c627a40908b6e906320c4090888e815f01b4057530380de088401580e4a5f31f443d0854e8eff1dfc0c952f58c6e1942976c667064619fa975c5d10c7a1a3a974c62d0c8d4b962d992e4a5cf14ec2a752e58712165c2a752df8c56191a96ec67b0cf206a468acd15034d4b6e29f855aa59f163429c85b30a9e0fdc966c7670f4d37e62ae855b00ba37e2963c5b701464b16383876507f94ae626a84f909694ade2da81fb057609ba95ac05701654ace7499101077a440a461c65d11854a56272812125293d6e1328f5aa56307ec2aa4d21812e026469052918b5e4a42957c6370ca5243e31c865291f7243c47d84fb1211243e27b84fd121d4ab691a852a835704cc0d552ab89c636327cdcfb11f36061c7804f9989d23e62954c0970032026c015820905194a9604b809b05160a142de9282a50f0ca404b809b05a64a1a94fc32b012e026494f43b1880a0ec2950c72124c941a67d481871df11ef630e87bc9f5b217c0fd88a49f33027404c850b09993cd604d8f991e6a061c0c58fac9e6b3e6404b809b1dfa061479a4f25812e) (ReplayFast.packedGroup 6 0x3cf4795925d02f2425c185920881570af41e7839d00e21ffc0c1811f26ea01bc848820d0d6249c414a822901e2032c00b86c701551ffe038806d2022040c08f937500de424410686ab0d1600ec092843b24220e1c853471981b2032c0118017033a2194055439d81ba036c06c80cb00e201b438c81b3036206d481b900320960e74876835b062e0d442858424873b1c640d9806d00e206d48258d2b079e0af40a8806b0d3e047c99c852f10460e740d687fe8e3303740658425079e0af443086f70e322054964815101de00ec038806b0d3e01bc03688692052368c08187ed112a4442434c81502a203bc038806b0d3e33a443487ff09e20e7244ac533073921a60388017004a35546c34719879e0af40a8811f0e32354441187fe8e330f3c15e815101de00ec37b92c900f21bd435b807100d61a7c33d86770cfa22546ab825b20c2236c47a88690e3233a486a48f5802e2c8246dc0db0196345c16c489580e201bc7aa822d1eed218629183cf057a054407780d900e2008c0eb8183102a3cac0bc8317104703640c1802300e20af41e788151e5605ec274818d10464dc47b883c91eed208e0388cef19f520560c18cd8879f01c4035869f057a01b46618e4b02060f3c40a8edb1ce605140d9813d24f61bdc99c853310c203ac41148618a66148c035807100da392c0d9814519861a7c0eb818d10470e7470d482181260794349481580d601c40368e4b029220623aacddb0729118e013801709de0e521e7d33900d601c40368e4b057a047c739814508c614c476e846908e20f3c412849f102a01c40358027002e0e541c38ecc879f01c40358edf00de20842c8838310460f3c2c1933f0eaa16fc414918f0d0d118e035807100da392c76d8463090211d476e8825102a14bc328860b08b5202630a845c8b0f191c9bd83d0857b0374065842510c22024038806b057a39cc22bc06b1ce201ac1dd8e7a857b2184404807100d60af49c78ec0857b23d44308e1908ae01c40358ca50a6622547188edf00d601c434f81b5057a161c33f42bd81b601c40358061004a178c2dd85dd26da3ad41298ee11db20a54754840b0ad60af244ace1910122184299845711ea01c40378ccf112a374c2b6846711da17742c148959c32218465288090a66115c473839d112a06d4036806b1ca6388407588da999f20244308e19194a115c47388950cfd239e27a80dd01b201b40358027004619942e18d11241e119c27f88e6994b01ac01180170c4e04cc65248db811e3864404886108ae119c46d840711ea01ac0308ccf1c720db4826867f2712177477848db80d6127c76a838711b5374e036806b1c920eec729489580da01ac6e988951ca5374e03583bb1c5e161e89b858722352256233889491eb2184404807100de01ac74b8e9507763a7a430c07100de218447a83c9222a23d401f83c910c2008470c845700e2410499c85230a66445c0da91331fba374c33f90df226f008c00b812ca1bf01b4038903701de005c0128183065a32c410290dea26714cc01080710046005c6f88ff10cfe446c0968587893e161a88bc071216532c60a58cb100f14136011801708a604bc27884aaa08323d41e4886100e201b482690b3029601c440182290bc644d247ac07110122184037910f00da4104853814b11ea08b440148218b22165c41188211fcf16e496d48f590122184038915a90c30f0c1de8457101201b482284671fce42aa404ce1908ae01b4013801710120e5422a886107863e4c233881902963eea430c06b004e005c1ca845501ba032c0368e231c72119c212849f11ea167443050f380da01ac0da81bb1c7941263a2835484fb036c0658d1704fa0b62404d0491c324ce49c8853300e201ac34f839926e219fc06c80cb00da009c01180171c623e2c7da814b24d20e54782849f271a161c3ff817901460c9440450ed81b2008c906832702f50f369bd83cca093009c00b83951c32115c038806d08aa3f747c484671f6201b47c4806b1c5a3f9e0a588188db71b6c39285049d7f3afc76083c722753afe1e083b91d7d386670c80270046005c99c84f109de0e547f38135209142be317864a9fcf008c00b813500e201ac8578e31078e3f9a857c3c1077238ba824c07100d638d47f683bd1fd1410e0e7852c9d7703c411482950eb61d34354800300f1386699c84571bdb13d429a4cfb80d61a7c33f4873877e0f147664849909245641e5915a90930f1c1e4916c905b0ef41e183c122c1115e9c59339208620b44248ded077a0f0422b8873078600848b093710cfe01bc03680251a3e43cc85c911720a200f411280ef029601e43548cfb0bc245f42b7932c88af115c297915e9beb07943564deda08620b442483c1078601bc03690b9222e41443d9913690e70e646f24849a7164ce4821882d10920084038806f00da14bc4399049222242bc6f680ef029645b41e4915926e219fc6fa87b3226537d603880251a3e43b401e807100de444411680790d5233ec2f0916f0ad64cb268fc2790f6121ce4168873268641844014873905a0f2c99c938b208621242978071216601b4038904d00de44543d9913500e237c401080db0196008c00b8cfd06c2347c0964869856608a438c484980e245ac1e59170907f1fbc96a482da08601c4036806b105a3b047238ec5270e39ba416d3392716))))) (q (q (q (ReplayFast.packedGroup 6 0x31721ccc0ef073101862c580609c3319d49444dbba68e426a6b0c389259d092e077824a91db06ec6b048498b5a23b207ac09701e920860338820905b20b44244d5381f2487a6a6c4d51b751f1e20287c68f870a6c3e147c180d21f023dfc0390f7d33a62758ce88fcf07043f34d4b8b5a493269fc113266934f6078925e9a5703e493447af81ee1eba364c0910cca02546a691d31a96024c69f896f1a7a1b246a9860f0c0e34aa706c6650cce239e0df922881bb036403580710d3e199406e866311ce148436044c583821312461c66111851b560e086d49a9335246c792be9bf74b0c1f3842f1ba70dcc22e4dbda5860f9c019837f1b7a095a6c7c01d003e359612980e307cd358e33c868f0c160c7c2654d598ade1a426abc67b0cf235560b984cb0c32472a6a4c0cf01a2094c01983e69a5715bc2c488a69a23196c3834cfb8cb6197c4834cef8fa61922674c1731031333e32982ed0b01227e25d842d112d1eee2d58095011e16e445788a31b1e1eec3b383f9199e16e445184e309be224444f88890b2e163445988a719b3127c3694ccf8b5622bc2dc88a31b1e1edc3ce853b01560e244444cc383f6217265ac58f03f616d48d3470d8f421c32003c02f00360822000c007000200346a44ca98fb24ba2652c6170b092f6e078869097af03e405846919aca1a42590c41f038e1a3428e471d83ca1c724fec059026923d68a691550b4244a2476c38d2499118e2318f4120c9236e8b98ec4912b13bc22d48698c6a18bc3198c9890cb190429f857e90c3472c13891d4906339ec7108e531ab638e2262c11b098903d603580f5196920a607a89fc904b01348d7482389d2206621784ca8dc3070409b419189b60642363c61b06ee1ae62a3803488af07bc3704399836e052c68987d4863326fc4e981fb13d10af62dd82d8841b13c46fd413b82762f5c23b8be8827711cc23e8bda819711e423f8485189102ae2d9854e80c318b429c92f90c91005e036801700c202ac06583c107864142065c06d00d6393c1df8e52802f4ce4030813b01560af410683bd0786032c33d80168197032c299806d00d6170c33f93712089032e03683991a4d005e1e1853100da005c06581b520a5032e0369014802f0f0c036901507860c64065806d002e49a478e431982a203bc33b803b0a66148c036806b0b8601bc0c681d706061bdc12d92c900f2236c47a8319045208bc80b431980e201b46ac420d80da01ac03085c3015632a410687190d8e0c64705806d00d601842e18ca90156083438c85311ca243cc71e8523057a0364011804101d6063472983bb1c92115c12d832d064a355c181883102f21ad4224849f1c760fb492a932508d712cc726445780d60184036806f1c8202ac2b6840711ea38fc11381e1101a1ab4722829d0bc23952106d3711ba5018699c82bd08ae051c05583c3077a11ac03081030a4614c485580ef041a1ae222bc46b057a02ac40c814508ad206699c846b00c202ac03588190a62119c76983bb1ddd207e26b842b087d11ae03080ab057a047c06e80cb00de01ac40f846b028e208c4128e6b0ada109429888ed08ce39e2412c027002e4e4c1cb482380d639ea235c06108d6208c24f9338904704ec030846b0c9e02ac0138017104511ae030846b0951207e9c0881e90474d3c9a0481f857a051440f846b80c211c4055807100de009c00b8395072e127c40c9341104a119c2358583267a16fc31e8829102b1a148c8864a901b078499b47ff8d4619323fed2350a591f9e263817a8e3314cc33f4717840a158218cc091011e024c06d80d900d6008c01286c71c1a385418c8251065a05e2363c0cb002e49a235cc1b302061b1c93d86f703ae06347b9420d8a4606cc07780210196005c10686b90d8f1a4c8b2420d8732083235cd27b0dee1f9c0eb4061857a01840a3880c88c706340c28f2e80c30af403080ab02924e12030c0ab08c601841d0881880c3118c03582bd1cee02ac3fe81b300d6332435f810300c21ae493f80eb1c3e083491746b980de01ac74d8295053a3adc2f08eec88c701ac15e81451ced04ee15e811f22fe04ea1cec2c10cfd04ee06e80cb084a01ac036813b1c8e02ac737938710323b1423385311d8d08369b880dd0196005c212926908c619fa09dc0ab078604ec07790a4827704ec05583c3057a01c4037910b041a44c42f08583268104ee03893790d5248b415e80ab078201b4030839d214204ec81d439d873203740659371084a1abc37c806b05820af403685230a6614c433f839d201e40f40da81d7031a061478c871920010e7615e86a9245a02ac081839d21461a4e0dd83cf88ce04f21cec2bd0d5248b4030813a870b1d541f2427d83764b42055c3cf057a01c41ce909d015642641c2869304fe032c00b80ad00e2358c035869f01ba09f427884248d27032c00b92be870b01c40369011020601bc848811f26ea00ec0308027002e3cf404780e90e2e1b1c35c80a504b623d48428ce903c21aac349868b070a0494853843b07291b1e0388f3d01d201bc848811f26ea00ec363471780e23cf408f93750076060c795802301b205e418580db019601c41af925d212e4c6c03780712122079414c80e9261a1c5c363d2c900f208b485940ab857a01c41ce806f2122047c1e7937501b2008c10682950d521c4c3ff81830156) (ReplayFast.packedGroup 6 0x355450c89e114322dcc09d8d49143204ec76a4f5580aa02ca76ac3d70b5e197456d8b6f0146187c5104a198fbe355409d8a1913a635244f68e9f07ae27a46c7c38d0b5e188438a869b1eaa1d9c3ce83fb04c221226aac4ed064e355250cc13b1432363a760c37f2645363e1eb8e9f1a921c5a6b2c7070f26334250cc13b1432352694986038066007c3014cd18a7a17042d14a19827616bc32e83d7143216bc32e86210e2a1d9c1c683f697b317941508b2781fe0b6250cc62107ae2862510c7150ece0fe250cc71515c61e663b380a307f106ae3cc8d8f1a9206aa4fcc5b30b6e2c9a3efc13b0fbd06ae193817303551f7e20683e700660a9e129829f054d1c5e31087168f3300bc0188d648e2f2b9c5cf85b7071a028c38a876707f5180e1c083730e2d04ee09d83250cce180c3cc834b06921f7c4e2c4e309ce137c50c47998c06199c192813b09a631f43cc8ed509c633444fc832509ce288426f8a19258e189450d8bd925aa16644e24bd98fb61d141aa82b3050e0a2c2118aba8f33180c09d83d70472199c19284d318fa138c5ec879919a3139c50f49f989ce27e25ecc4e714391e6627384df14324b1c3128a1b0a7635cc3db879d25ca282209dc3250cce04ec3cc8cd118f91e663cc83250c0604ec81e86671d820cdc1a587df17b22dd430e865d168a27845b685af1e33073c3f54ec18f322dcc301879913c2180c3cc832502763b5436283d70cba2d148268b770b5e19b47608b6d258e17f4300862516de48d42df85c10afe2dc2760c74523f11e661a387989aef03e414547df813a13a486f83e7004e35da3ccc7990fbe2e5c96386250c422e7c5d58bad226e16cc96890408fbf0c9409d9317258e189432e862107ae3b043ef85af1e324c6e23b848d16b11f7e32e862107ae1f7a98bc7990cba18845cc8b9b0c5616bc6c692e988ee2dea3ccc3250c0604ec76a85230f320c943128dab19a3130c668503d819e038c16683e70516007c0564ed585a6373614388ff051531862e08b4e8f3304ec1eb8799172e0c9432e8621172616b463047998f322eac24486211d3e2e7c6e68bac8f3304ec1eb8799064a3b0632e862117423b54630c7150e0e0e343b3878f07f631846a547998c0612243cc89e913e214ec1c692e920791e66244879916aa2d3429d838d1d8240f23ccc48907ae4c5c3158798a62f197431087df8fbe2e8a986c5ad0ff940f6055919925bd31860fc809f0519093e6ea903c82770d1c09d824f261a3184138855d261f0e049494799839e1e64325530da61a00c4949530d8a7e15742ad820325f30dcc8df83e6a59f45641f352c789d236aa260c43702ee132a09dc13b066e04ec11c83d71d3e1302949c40d07cd405e2c5864898c3179420682428983405c31084c10fbf0e342d987de898318841698b9f24f2318209dc239064a0f5c09d84c125254ab61c68060a5274bac80b92932237188488d9003174a0e342d980608983199c311863718fa1a3c18d84c1262d446e5cf8b9d0b4f16bc88d413b8472180c192866707ae405c09d8c7d09d2188474f85a7172e2e7c4f68b51175a2e040e7847309f616cc95645a78c423d545a68b9316fa11cc967413b87ae08e480b86c5252604ec2748dab0bfa18043108e9f0b4e2e7c5c0913708520e342d98dee8b4f18842d78f550b4e2e8c2df85c10afe2e726e6c62b0b66363262fc66705ba473209dc3d70472180c80b8c5f169a2d1c5a8838d1ae610a409d8dcc98bf4a4c9638c5f25a14ba62cc89be98bf188474f8c5f259d4b465cf859914f14b3e2d78f5513d22e4c5be8ba3039e13ec95652c7a526188462f92c7173e2eb42d99040a58f16bc7aa9041174531862d785a698bf122423b8c611eaa317a949cba120062eaa944ca7714fa29e42e092588c0713b40b98602a4ff16b438452698c4a36aa92fc65d0a7616b4926d1bb0aa148d632e853b0b5a4c3a917c59d0b222b226d5c6671b55487e27e84b4a42318cc27e86a6a41f1fe429452098cb61ff26e9c09d006a04b46e949ab893226aa496c1cf1259315627d8c54a3e30ca463e51ef821a04b28d7c61d0c3e2e8246ac01711a93a6e3178e9aa2ab037c0709154a35306fc1a8517f8062007c0994d738b5a35ca8bec15b10a945be8f88854a2c31dc43d3515f88320aac8aa515987020dcc2ad41f783ee07a42ae515584b200cc683513b837a044c0bd50458cb6411289bc477170133be3158cef0f6d44ce3e8864ca23714f46e55117a002444623a8b7aa1e718dc68e50ed885621548f7843ea1bf426c68e472d89f21cb284ec01f0411426e2fe867e8f331e6429650978fde192a848c3a50ae1419696f90618c8e313e3178b84988f0e2c8ed46038996180c3328daa97b3311c50e8bd9189e30e48fc862f08fa360439f504d8c3a18845ba50458e121f4496a4dcb8cba372a820c65b0e1240f63e892de910f005c44350378c56466a814c76b0f6a10fc2fb85a8a02f2dbc5b990038c3e3d52800c48708e62d627b9c1d312410a9e15585e483df07bc15382589ee310a46e6cdcd0f6d3d5632e85ad0a76372a7a0c65b1e3318ac6c64eeda5e2193276acba10b5a2eaa769c6610cba2cf2760c59914d1169e32e85a69d3f196c32e8bac9d3711f46c64e798912122c4b44cb181de32c2717c4e7258d387e24b931e860703ac1814c5d836a)) (q (ReplayFast.packedGroup 6 0x4e4c00e93d0977f4fb42dc92d10aba01745df4e019c021102a00c65b0cba326a700c4ed1c014f7620b83e69b430e1c8ed4441a77a30f482693fd08822e3c9de8b6b27be36845bc4441a77a11045ba8b99209a10ac5d593dd234111061a38440a2374ff41ee87150f0e446a9ffc5bf0d1d11069de904d27fe4ff461e9401280612242208617275a0e0c9b34441a77a41349fe940327be30f438a87710f0e1102a01d2b916ed50065b98bad09123d029ffd3bd187a2db49fe93df1b422dea928c1e924a149f629f855e9b4318bc6d04dbf8b724df261ec4e318791cb6215838724fa207c1ee876b0e5a36fa9a3c42b07ba121c93ec387268e10fa8eec5b90ac547568ee864aa35b16dc2d78b1288834ff4193842b24fa4eb4220815b0706047c9f691d5235a15829fec5af0b6e2b9a93ed27d10aa0f745d653fb885646529fcc01d00660e529fbc387185d30f626f84d918794fd62f78deea387189429f91c2a7e7137c5fa4c838cba320a9ddc5af277549f6215927c964716bc2db8b22a7e34fc42c88593152132a63b88ca8a5d3122497453f197f2167455353ef8a860812625cc4b092e26529f6c6170a864e4a9e8c13327a14fae15d8354a7cf2d945cc848716e94f362148deea1db005c4094c4989ae43b2065cc491cf24f344c980cb1875312662492e927cd312661b8c4909022fd29f4d1c50b054f9e610847518c54f965d583dd171d1cb63968baca7c74b0c9f0c4170832405a9efc65f0cba2e329eec4f717054f6e2548458a7b3105c28f53d7a7ae256423f8b58a7af125423d895ca7ab4f4c5c884f717094f4e27d84f916f14f2e9e693caa7a30c9c0d353cf8c3a3bb29e6c49708fa124c4be53cba796121424c8c02a79726042408998a7930b8c1728034a78f0f744ce53c58fc247b48ca53c386e60f9a95cc3dd25714f06312866705c6150c30d4b2f8b5e16dc5974c0d88fa124c60653bf8b5e16dc59653bd89e6380619386250cce38029ddc5b7163d4ee61ee8ed4a76f16e463e53b58c1611243285355a6aa1a1a9d9c15b23294b462ad92d10ac512be2c892d5208a1f3c8c784af0d094ec62c28581083a471295cc4d50cba1f848f684f9257217bc35353afa372081290fc42d243d320e32d865f19054eb632f87de8d8f199c01a82e30d8d4eae23687770f054cd62d987149b03360499a53a98b7636aa9d3c5b9274b103496753a38b6a018262ac4f918a90a8615085e4a743136426f8c76a73f19042a3861aa73b13f427c8c62804f009c1f4539b89b22e1a9cbc5bb0ab54e4e8e582a904a54e465c484d517254e3e9c789e709b62e1a9c7c4d509c227929c5c4df27154e3630e8d8ca717136463c4bdf89be13645ef53898b2e2a2a8ccc62d0c5e31ba6ccc61d1b31374e8cc86469a9313ac21784591bb60dcc02d839699df16446778cd0898316e46a4413b83f629ca013c13b19d210bc27584c1081a0f9c0198027003e374a9c2c4df27094e1e27389caa70b139c51c53838c821b1a9c0c4df09ce29029bdc7b70f4615ca9bcc4df09ce279a9bac4e713d14db6275842f2683017402c845ca66b13e43fa92048c0716e430151a38576468a922c5c119a2491492c530f8c46199c16e863b0c35493e5b58b7715b62db45b885b109f23b52351c6a30c9146ee2d6924f25cd46162168c3aa23746145b44ed599a249143424dd58b6a1c226dec42918b5358e8dd92e69aaf16cc6aac38d1bdd28863ce873e8d0b170431886848fbf10ac6f74799871a375238bd185170919d6090896a827704ec1f441ab8c060faa09dc347027616ec0d5867515b63a7c4f084e7014616e45b7861f0b560f5c5104675827616e42dd83d70e2e4bac3ef86751daa27b233ac13b0e2e1e6433a47df8cf2355c6de84191ac519d633c86751aaa4bac2dc85bb0b560f5c3ef865d22364c3c5d0511b8cba4c3c4f48d5709c608e488d47df8fbe2ba26aac6670c6e43cc34783e726260dfc265831d0c352b9611c8d728f3304ec38b83d709ca197497585b90b7616ac5728d8f09ca18843cc8d5495cb139497586210b7216ec2d58ae515d218dc34785bf26692b962dd85b925d616ac3ef4717827616ec1eb81ab15ca27b42dc85bb09ca3a7c38b4ae58cba04ec2dd81ab0b7216ac1eb8ae5261e27a405184e326814d3e271865d1b1d4d069a0876507f12b96572813aa68f1dbc3b283f6a68713ec34241ab8cf206ac6ab53418c42138c383530f89c6363a572c5b90b7619d433383d715c60e3416e8ae50c824c3c20c931307ce0dfc30d530f8c821b14987857e95cb16ec2dc8ae30a7616ac81e8ae50b461edc3ce80ab0b1e293a99ec3a50b22120432587d70f2215c299cc47125e9485e29c862d242d4cde0fd8a78a66b48d46aa532d89122e52992c53d0b824242991c1d30ff94c7e27d86a6a62f13ec29452d18c2e4752966c74506b14b1e31d92ad894619426f7c6211bdd498631192eca3f32ebc2e08ba698c331845aa50df839e072c4b0503da4c22baa80bc6370d1d04ee1a3813a8aa70fec96685529dab139457389f9173e2e941c680a30a720fec3b1879d0eda02ac2c58bab25ea11c49ad8b809aab19745ce8ba10a7a1c1c31b87930d1e16fc2d147998b5e197427286210fbe1e6438a4a198c5a405a3efcae3255a2b9209dc7df1aaa286409d84e313c12866273813b8fbe) (q (ReplayFast.packedGroup 6 0x2045705435881a4f0aa13c517085e509aa19c2e1006950b62088424a6974d2c13d80a7065a16e4312942d285550c65598a930b222ac2a17ce5308ce3b7a157c2af044150b689b81f30bc950ae21284130bc911063158440a8534f545ae54278a2e13b4267816d1a65509606f85da902b18ac40a4ebb80ce3aeaa11d13728430c24160541f89be14b29a5c057269505ae0b581a6a83b05c42675239a3ee48e41894c79991a0f7463c4c6198c22d429a5c32d0b7218942ae860f0a824d2aa0dcec9226208a48855419a41a491c0d1541789e6461c01a812908b546262c88a6a98ff31fc56a8c350b2a326263fd3f12312207c55f859318fd46263b887d920032e6c5b3918914f9121e2438c4ba002312a9eccb77070e2d9a243cc3518a6121c6475001891a122461149a3a7b2268c27e8998977f40045df540b9352501e27b89a0800301a400053ed80b604ca925c4f118f9043e08781110c353ace92590fb045a3aca9e6d20d03454ece27684c8a59b2d2c5a18b49168a13e4a0340d981b20d42955c4370995497e3168c6ea49708ac11a8e92a317187423b92aaa26f13c433f50e5814e0a2a665c33319952c5e21a83e69327264c58b848f08f2302a832cb63190312045c04c5996ce12045c2498d891a12644c64b0198b22c0424c894a98b312042428948961f2c3c246847716012c3e587848115fd30e689b8bfb090230e261dc475091e257260ac42b09ae445a4c9cc3b1326120c5fe4b17931211d44cf402585ba00923c1c4d9182900963c189f9004a0d1c62c861f162e32042cb90650fa21e8464d4b1796ce2d6c58b8b58993714ec9724bffa7be2ffc5c64c7189b22e42012c2dd068e0094638878299032e345c08b17175931c662c81ab09e214d40e384210a4131660d58327085e05cc9c98033190100963c181ab068e127c596861f004a05cc62c8c7098db18c46364c5997062e3c5d784fd170606045c74025864e0b740d59393068a0d0c0128c58990313c4674918b099d31c66408c9b162e31c2870d0c921ca16848704c598842108c9254c518a76168a620c63328152ffe26c8d8c95cb19042c047838f060b940d584f1064e0c748be4783868e27e430f93b302e61e0c5728bff09ae497a5ffcc5118722c5e26c921095cb320c62c8c41071a138c9e64783a76605cc1938b170f062b945b44783a766056c3c184d924911e0e21693b302b60c9c5728782962f320c4fc8b6b09c64b323c1cb1727da46543c1879d1a960e245ff53b383560c9c27893b2a22f445c3f053d1a7a209baa0ad3530d0d504e26c84e316d550461c4859b25614b369668b6aa81f36a434751858856461274dc61d1d3550368f38362a78b197426c93c48d73151435c540ba31e13f48fb4ca180ba32822fcc5f9096d36063158d80a8131dac8ed50978c56425a9f6c1fb15554f0638f873c965b16d42d68b2c9b2f17449758cc70bc92c4e2da85ad162521268b088489207365c1fb471792061e7a0d5d3c10e2e06ac5c953c18e2e4f045cb4d8f8cba363a924c633085a13f492491f6a7831c5c30f85ad27820d1c5cd8b8716f64e6c9084ab789b22ada95cc41b0b0537de9588a788e2f0cc438b4c678eb21e9a38bd3c103561c5c26f89f9068e320c28b8b89174631546338b9f07ba009c6fb4c678e124ae43f9868918cd1c5e0d5834727824fb430f89f919061c5c95c8b8109aa187ca04471789aa187c64187e123da2eb41ee8716a8131c243f98688a7db06ac1a393c119062d245c884df0c3e27e438487f30e7a1a248fe89969b1f0f746c751aba35614aa040c4f901014f6627c84fb132d4f4e29d85a4a7830d1c9e08dc2a4db199c93693929b8713b40b98dc3099e071c9ec4d638cba358a9e8c7230f514f0621793ec98f7197c32e8c7aa77b135467753b3a7a24e4a9a3c4170a314c2698485a2851301c414446dd8dba1cfa968c7090e7a47f2624c3dd07ed2b961ee838d103e31243b7815b0f262b948e552cd97122de41c693cca4bf0e349d649f98b5e27e28c8c61f24bd37ae6f58784a2fb069c0d4911b80a604ca888d347131538062ad805d04092efe5df8bf108fe25ea6b3d111180611e44c041ab864e06ac2768667276e3802220c64b23221a1a0d5c441066e110470092f508e24ff49ef85b9277a30f419381ab172e2e1c8be8b6c83574ff49ef93bd187a06ac5b98b51259a259a0d5ce01088216e40d593df277a30f49688b6b168a0f7488d895b03a6359a991c0e108494b4697a847127fa4f7c31092d116924c8c4af52d1a5ea4f7c215862108e24ff42dc8327275a1f841c191ed27664b428bec3dd0c424eb43f0838323da45f49684ccf8a7e333a98bc5bf09ea405a966c62109164c8a927c61d1e8147ee38491db8f2e4c5a677c1d3259a19b2396c417258511063968440895f12bc677474b8d161d2a88bd1ed096d2efe23d849513191cb69de83270e5a2d745b68b87070e445c5cb83dd177e3122396d3fd187a476c8fd872d16e60f749e0924e8e5b121c39651fba7fa2d9c5b184f907ba3b549e08b60a3b730f45c88b6b16b60e1c2438b7927a647ec8ed5407870e121c8fd881e977f056c5df53c18b7218e47f393c126f94fb60b984ed064e4fb2a02c3871bdd4f0602e8dc92782081290dc05d24360e529e8c01d005e4f42a01c02f006610e29f6c619086e) (ReplayFast.packedGroup 6 0x2045918a510b722f7c5d78b2f163a10bc22e855b0ac604ac9f74a678c3a299c59284df1dd92f7e0408b23175e2cbc58e943503e52c7630e8c83271621668cc8d8c8e7719845a040819646196442c8fe7286a02040f9d427287d020632d8081277e2d4c5c793a1173207cc27c873d0e761c248c785e723ed020632d861d1b6e18ac3ed8745163a02049f593fd14e629c426a8d8c810336dc3e7918f0102481258ecdb70fa2187432d8bdf15ae2bde2db870890b3196442c8b5303e61cec8c78ba7175647e492c485995ee2c8c32c8a5118ee216458e861d17be432257bc6591ed22c8c1c186591b6e1f3c8c7943515ee3714a1f4af795ee216458ecdb70fb61d143e7918f04f5216630e8b2b107e110458e84f909b2216257bcdb70fae1d5c30e8bdf15ee43262db8f4095ef2cac57b4f6996a62e640f9873b231e1a245c14af795e22be457b918315e53d8604c809b23953d2e7a590d704be43327add11f1eb64322371d2190dc5299e533859d16192c8e8098b230b723802595cb2b160e4d2a7a6cf4d22463da413090d89e9b3d3412e82651ec13d367a6825f219d1b8e34186e30b9d4c8e0278082a617032406a82d8a5570f9c2a08df8a4832d9c2ce8591159d05c60b892aaa22319fc98581a89647196459147af81c61eba809c5b91fce486c9be4ac7819a4c8a528cac709e213cc2dc8a5124363f9c700d42b1a1750dc2f24a5194a22b1c05a85b926fa13c42798d0b286e50aa409c4ab00da005c06588129a070aec11b4ce181be4902563cac71ae213cc528865909da02d467080cd2831338627984ed1ae20b6406f941899bf4bf491d4b2381fe3382563c4f314a2196427880b50b724df468594371a05294627881aa932b16e42ae47af81a20b6232cc0b50b72196427889948cb302d43d785b909e6265205fca51017e097c32c49958c4a0cac80947af865602d42dc86250f5e265433f8ac705a6495a563c32b035206b497787b083d7185c0f58e00932b1ebc19580b50b720cc44ca82d30402308c1454995819626524dcc0cf19bd26a60df920c932b1ebc6b892470f5e35c419884ed09a602d40d1920d019a06f404283e90956086c4b48b23165e2b1c4dc8995222226a26b8c02f1ae1204e10d8812a57b01742ad47af865602d42dc86250f5e404e33f8e77835224cc0d64e4fa5d24fc262ec61d20811ebe05a87af1a1616e49be943709da15742b1942b0a824764167839518ba176a685c4ed0b7215742b185e50a82476407f8425072a3176070805b27992c8e8268b228f5f16e405a832b075e06aa10dc21b1f7238d40a58f8e8d3b040c09e43af85a60a3a10dc1971c9e05448094197828a051c73b40b5816a0cc405a832b041e16e4312869d09e619fc307819726fa158402b821b0b9e0cac1af86830dc60a1c95d851b075d086e9b287af257d065e05a86250b720cac34e84f30cfe31740cb87af27b1065e10780b50c4a16e419584f30cfe17242918d0b0cb2024c30786070c220d4c0c1835f05da1a0c2ff894d2582019c0f29441032e0bbc95e83392576076437b86f325b21d6c10d83ff266151062dc845d071e4ec42f284210e054f6602a9365257d317605a86250b720cac34e84f30cfe1994107818305820d7c34185c925824f641b784a905de1afc95d85c31a622c840838c5d0d814f6602a85b925de0814053942a8d3b16e434e91dd00ae45f61ca85410ab93b8e1698c79850e308e154825896474ff47a0485996463d02410d43315d11b8e42b86e28d3b02d41958353041e16e431280551a16208427891371846172432c8fe70d3a024c0cb836f0362491c017810b040a170c12d82d300ca1a0c14992c125760ce442c42498b420922611d17d2871208605a85b928a2029c169942a8e4f1dac9ec94408d3b342c02a832b06a616e4312867f0cca1a74160865907ea0124611820504b60b4c1f486830d420a4c17683690bfe069c960872b058e0404410872698470cac97781a6958f2b1c6118c79136601dc771437f86fe341aa28c0551b0951368fa8304a7b713cc9ed5449a30e4f6a944c6110cfd31de21793da98b74e7462d84fb18ed2c7658f85c1163931b64348c6c81bb0ab411040b5816a03742dc944d00aa08142a1855a8e070ac42ed46c389be2e6a13dd3eb251107ce57493eb14f505ae30e8c390b62411205ac0dd1fce083c2dc862504b60cb4a24816b09e244dc30786650ac20fac13a827b03e61a8432c86830d8602d414983b30b4217fc34f81e50f861c0c124416b814e03742dc816b0ac53b6e1dd8edaa89f0c248a8544d81ba47726dec4ed086e05c46de9185a7ba133a6dec4ed2766132c1f38171237d310e8c28dbd1885512e2148b7aa89316e42a080dd0ab5510e0b684caa6972cac52a4b078b262c1a0b5c27b2855037602b80970b7218949a5937d288613c4a1c832d014e080413d828122fa179406e9307071e175401a80e5025205aa8bec625065a0a048ec872b22f9511e641825b165e4e2c3845443a8724d2c05394430ba61092a22c64101b6186aa21c425081e2192a20cb77103e2e42a1fc42f276550f6182943b822e186a555caab103e2afaa19cb3f04822eaa595cb2b0b3a50ca9a5d34b287150ce2c88a6096572cac2ca8a6481b70b7ca1940d981b603620f9c1f30cfd50e602b8d84a86f033c06885da8103)))) (q (q (ReplayFast.packedGroup 6 0x132a922c509081a132283bc18d030e3f843709076858b03c4162807ca47b0174105523980ba4ec410e8204a437139409084448703185426584cf07024f72867c665219d48568c384588fef1e443fb43cd879a191a8fcc4db0e11466630e84e72089400629d878f0f2640042a84eed8c3a139c7764f4b847209847a54f6d88ee3db46db4bdb852a2f6a8c5c09b012e0a1442d4727807604140c280ef02ce1c9c03d517d880e4cba8b9c40106d60e9a8a5c1050362059a125c527036a092a891c1130fcd1b3601d86cca23f03f486cc5312859435e0a8814b1f0d20662758818a19f13b463e5021829640826d2cda5231943369a98356a193137c38441d581de0754854d2d300f5410627991e2a07b051c9af50019ed207e411c82869ef716ec16985e49edb1f443b5935a901320242b04ded828a37b2628c5ad18a13da62d693d29e83198c9bb4edb8b5a4b9a07ac1c701e905c627681708d4716f4351473b8cb61cea727c4eb1ef51fb60a487ec876302541d84e0181de42a2667c639199d37b60d9869c9bab2f7c0d54da78c3e37523fcc5290ff247da6d0c4d90d3504be02d91d9025d36362a291c494af18dc52b4d518a6a13bc278813099bf138c6d04c7f80b60e522ebc5d71b4d0d062878d1c867f0d0419f80e48a57073c270852a98ef1fbc96f42cb851e0a34165825898e3015c02d81a298db026404b81a8981b026404e84ce97ff20b47688edb1dd52f4e8bd916b07863ba25e8c2f10c352cae04c809703452bd6305860d0239299e26f939a94a315041c7855a90d345f42b1486189ae4eb241fcbd10b822f4a409c151028a3912393d25b0d5515e62bc861a8cb30cac6a84487838e0d420cdc4e327e503663208584816b10bc219920c8103121c040832d0cb202d42dc862501b220fc1018309033644dc04182c08337221c04080b5065a121c06c883f0402066c692820309e6512206cc4870cb20364040832d033634942dc80b509e60e3c3518391006a04a40d646a38a8608042ae4487833613cc528439d83ee096211fc5d504b1066e04085b903364df410082031fce0cb432c80b50c4a37241848083058219fc196808306120b0489b91d927da0e542768c5f10c1066e32c830901020cb405a85b90c4a066c243823f0406020c1ce448794a2066e32c830901020cb405a85b909a613b427884ab0336204c1008a6710d20acc3938af527ce121c31592cd1c9e1a8a57ad14b1eda0fc489f472787d64b0c01892470e4d299e4098201065a16e48ec93ed10c31c9c43482d50849204e196823e8e4f03849e6419b89e216e4700808115ea080c041820114ce0cb469284f10b72156c30b854110c21c9c0cd881295eb4774533c08109e212ac32c8309016a16e4533820301060e54700837124ee032c8838ec522a2451411683c30ada2a6a533d1d927da0cb4146831f034508fe2dc823e94a302042dc9268847f08fc43ac54313291c9e9e4803502de2182243c4870e4e1f44325864d0c5a31fc9fb93f090d30a2c4dc8258907f16e4146828f0ac20b342a182588ff721a492f427b96da207c5c3423f851a0a3c1668258810302047f3823f071e16e49be805d0a7e09ea11fd013010318942dc865914a202042388a67107e21d411f93bf09822ebc3fd8af4907f08fc4c980808ff710bc6ed84af8332133a11fc08118b2299c040847114a219642dc8625107e21d411f842f1bb63dec0cc838f230a208a11fc5b90cb22944040847114ce12bc210853509ea48143fd874506aa0acc2f2823f0bb52bc6120826890eb44dc43a8611233912be57885b7095d2c8e2c98bd0895f18745a78b4920ca12bc5a1483f94ce02042388a51164637b441f4b23a7e211dc24694310b26301a58ed31b27e1299e0408a67175e30345cd4a678cb23da49e5808090eb4864a104859a2e639bc91e8e2c81030204371c53f1fce16e49be921b071e017413dc20503ce19049d840818c4a16e40408bdf04f61cec5978baf0c3a2bac3718b1d09c62162371c6250b7202045ef827b165e1cec5d78a6709821b8c5288874963b4fc45914afb80ee0f42533c61d14fa2d9c638859d1dd909ee04084c114ce18942dc8bdf14a209ec9df8ae915ea10bca1f84cf09ea31b40ad8b3f286648e257acb8f174e2eac1ee924484f7196404084c10dc6299c5288af504f621d6217943f099e06642988dda84f736dc3ed87450f9e463c13d8afa824b21d40924afb8c3a16dc7a084d916912bd6315861d165620fc27a943f17fd2bc630e8af115f22bd457d85af095d299e32c8a6718ee337c58e4c779b6e1f3c3ed918f0e8a31dc13d862b0cb616dc5a3918b168931de315865b27fa31da533ca6715d2337e8268b75174e2eac2719214817f1a0c05f83b697ff11049fe903d17fd1b8e31285b901022f7c32c86e328464bf40424a678c56192c3e7918f0b7219642608a671b92337c9d984f523ed337e315864b0fa21dac9f8881f0c3a4eec2718f4094cf18ac32587db0e8a1f3c8c7861d0cb64ff463b827b14cd31de56d918b15b91b8e2dc8625226e183c2b08bdf19be1b8c89b4bdf8cce0c9c89b4b25874a31ca591d04d168219842db8eed09c62dda58ecb15070e2c2a533ca6709c62d12533c5b7208107ce2718ada81032c8c58e8fe7010250d40d581f3175e1cec5978a670c3a511c3e89000963b) (ReplayFast.packedGroup 6 0x496c35b80a503aa38eca1a81db1c8606fc18f8d3883b7097c1af881283ab39440ad914b24aa11aa0b2d3050892000c0759219027201042918353024e435c04786271a7e49540b281b103b21bd4379925b0d6e452c12280a503b60774034875b03aa3b0c2598ec683bb3b742598ed883b70f6477284071db1075612d830b0f5a0a4411e81d51d5e12cc75541d584a20bdc0fa4165a43234fc09382ef1cbd042607581390006010421d852306a60422093c43b0a460d4c0758003008204e40a8810983ba1bdc36781268007486404f86590272000c084803903aa05940d881b503b634fc7d2416581d6486409c809f0cb2000c08484ef0072075429a8923093e282c982844906a6059403183f5011e148c31381d90dee1bd437992c90d6e01f405284210846077c69f882324aa283411d8fe31fea1ac41ec8fd9056a1d6a11dc839106e13f419f8a1483bf0fd47c88f8b10b2101c358875b056a3e1a0eac35302ca14c428183331f1e3e040ab81b103a905960d9814b03a9042608485310a0638d4711814d1245042627785351c6e127c2249305141638c42338e231a7e38944119255161a2832001c0eb2432027c32c813906a60e0c29180031a7e0ccc238849f0a6204240ed81d902ca1bdc3798e231c6e4a8c3c5840708ce141451485010c5612b432583e50fae38cc3ab87c10b220f520b2c109078634fc0b2892702d3052c7c94165878634fc982813f9c563e4a084cd3f260a0e0c7188f8b1fde00e40d9814b1962249c497859d08d20f32001d30501d6486404f86590272023c1a984ef0a4604fc0d881d90dee1bd4379925b0d6e1e2c0018e31007202942db81090a6a208c7f78471093e0f947f584030591042612d8063036213bc29884110a06116c6ed8fed1f160dfc0ab8165020e3fac494830b07b60f6434b875b03be08ec14882511fa1000e1a980eb0272148c90c813f0362076437a86b70eba496c04f86590732000c29885031995000e65188231c6e0f942038e3306d612cc1f0816702d2000c08483f3061e02921ccc35301d604e429184ef243204fc0d881d90de61e2c37a86b724b6027c32c8039078202941d085351046127c1f283990b96070c36a81430202059a2e5c5b703623e447c6840705910e86075813906a6148c0ec83c10df61c8490c809f0cb213bc2988411038e140c22d8ddb043614841bf892712521a043468ff307420e941ee85cb1ff5332e71a8e23029a119449346d58daa0f0c71b8b0d896638ca36acffd09663fda281c4ef0a62071422d843302850b2625983f3146a493c281413fa60a3e9a09cc183030e063409c82c9260a1b5409f83331f460f047cf413f8daa04e41649305030e06342918531161a063469f813f03b706d40d98f90827f063469f8039260a03ac1a9813f1996052c0ed86f7259201e471583c3046a3f741af8fd49c573ff42338ff0827f34fc9828353027e332e7c583c31f2504fe075814b03b61bdc93d813e8dab04e416492190306061c0c684ef1c4a1b541994949895a05ea36ac5310306005c0df80990842108ca1a8ccb1a710cce27786d4859348640c18187059204e41a984ef0c4e115429a81c719fa252419192ed06660d8c9b88e2b013235f272dc25f05260b0a715c2ef26e2071c20880eb0a463c8c73181b303b61bdc37d92c924e238ac6538ffe9c5739747158e5b013635f24a4c4ef027248640c1818708aa14d4370894906b632b472f818720ee0f0483a494989de115429a81830dc2189c09c80eb2432061c1648cfd06a6148c1b182ef1cc63c8c0d981db0dee4b249828fff129239827ffc949007201e4839822905da41ba791d0071c760f2c8044e639e46398c0a5900699fb0d7467e4fa79c4a2c367cf83c31f4d1b5629a86d508b525264a483c1077e399a4a4ce63078641f2358c36119f90b26706836e8273252433d8b0d08aa016c0c380eb24320d4c2918139252e4b9c1b182ef23de38ec7ff90a90d5e1ac437c927103b60304804823505914cbe6a484cea3df2c3402d818323dd4b9e4a4867b0cde13bc3138cfca52f060c8f7929682732c3422a805b030648641a98523087647bc09c52cd88ca126a715c25f05260b1a09cc1b30272016c0c380eb252e38ac0ed86f725921dec854849b08ca4c14730494989de2c3422a853500b6060c90c83530a46189c97686e112924a5e0c38183025a042c7918e2a929313bc90c8187161a115429a81830c4e4bb4370836f238e252283bc18320ed0ea61b58401075142a601c807a9e47055c0a68e3a9c5703ac7319007007206cc0a590a903b52c360c6921909de189c1fa8e2b252e22542388f230b56063c2dd924f067a2c324a4c0a312914a5e0759219031a061c0c1809f06a613bc2918449086614d436a8e251f4600e40ab807b0d5e1be49cc81db252e06bc0a14f239e46435e24f86549e4716ec0518b0a961b028c5864a078036281a715d1c701462b62409d0d7102638aa5f5c05d006a0e3c91e4a41812602447914a3b8aae48f2092c1030249281e0188396824b06cc0a2818d008204940ed4a01809e08249cb820493f728ec49581d31401004e0268132801b003400986ac92e325c40e981cf124d25c64b881cd13f525e65208beb12f207345034a41a59a29040e589b2a59b074c0e78930a4d30dcc9ee41a58b76069292fc4e90a16)) (q (ReplayFast.packedGroup 6 0x57c1e188d09a1f026482b928b1f2e054440048c981aa00ac43c822085b3217c9b080c901aa0b641198235003200ac10288c905da434a489c85f0c764d843298913046a025c014801901320cb40968d0f04f22214407883503963ebc79b818b20b5343e68788849a7b41a47ca4d0f803200a40968233012e0264407883503963296798905503163ea2489c2ed1191242606b80d3251e127c28c48c981aa032400c802b05b20814435c22d046a08cc85e439b873621ac45a85b90c761e3432888c9012e00a400c802b0132068c47587b1026611542b148f385ba3d82464c8a9003200a4096802b01aa0884464883491d70cb469248cb8136026416e83209193025c04c8e57269a076a43ec18b1e6521ae1cd886510d621e62f0886490d703540698dbf0ba24a34435928706a1076e79581da90d7025c04d85bd10d5216e75a856d1d21212e42d884b1c22097470b484b84be098474048398b721792417c82f1096165441c486b864a0a2a429c60d1949153677c854d1e05210e27484ce903b2324484887d1e4a214a1cdc39b0f1b032400c91b08737210c40e839b115235642b4856d01aa00ac95782211d421a04177868d1c821e3474e4843903a0354069884310d621e448b486b9086232c2c7886b01aa034c43c48cb81aa034c4898879a6c20d42421c81d0736035400c809b0056026416e8321041622a42b6884310f23eb41108e7c9087163c42f478d813239640db809d1d320dac200802d0032119c25985070f1a4a8c1d383bb072e3a5240ec6411c4a358c7058e150aca0e6c06a80d30192006404d802b013238fc30b8c831c864d84329820906a2343c176832105b234f4722846711e623ac40e88cb108623a430f85ad0396136c3f54e45813a023404c8ee51cca3a2c74e8eb9080206dc4064e43813a241448c88f708ce0f747724e25813a026471284d10c1618542c282ed0ca622d2712ce151c4a027404c84e9099e182c30a8e3f8b0a0bb4329891310d6166c46b4d639c2a358a71dc18703ad382e70580d30052050a705c09d1c9a025c705802d00320fc41cb8e489c5714c43284e2581ae034c28f4e159c2a4abc48c809d01363a9476185d10b423b2a69ec0971c4a34f470b4e2581da03ac7364e158ba20bb42c1485b9c2a39fc1328ea28737216c1cd89189ac7035c06985208737027476c89130736235c1c48ecc90b7026473080971c3603540648019013600ac9b082091d0e216c14282bd051a39cc19681871069216e04b8e1b01363aa4130930b10b608c475a4d599226163c435439b805a00641cd83dd251e2412698c5bb18f933f632e85af09ce1c22665cdd31db532ae331867e93eb137c27389f498eb137c26c8c74994750541ab4c9d89c21c22622c4b3171d2c365398b9303f62b824ebc7490ef105760ae917293474bc450c49918d5201e2427c53920b120de2d68d6290471894313884e892f311424b89908f97303428c47c19346502c4d947ad8b72171c2f2478ba7c24b3a3aec10d0fcd1c5e053828e8dfb189c37dc32d1a5d1bce0fd937e8dab0c140e1943d02851af600e8c9c8d7707e48cd46b58b7a1572358c5b91b2d093e1c384e30b66165c12742c385864d4474642c3858608a411290da8587431411790fe83fb018c03280691c9503c6078829303c600f412e822f05861bf40fe46978cf219ec0d445cb8c4e1994275867e8b8f331c80b45598cf219f4145450589e64852280c4d7085614ec1c680ab07ba1c5a235c05b08b111a69ad842923d50f36216929a83ab18844ad413d879a04f40ea43db89e611721e6c18d03a90efe0c681851e410e862048d58873311946f6437f81d201f2199c2ab04b10bde20783b485930e2405542b5893e194211dc23b0316061479d423b9e52063482f41db83b63c120ecc1d91df5077e7848fa3030e3ee20edcfb5030e3e7a0eccf97030e3eaa0eacf39030a3c9a09ec18b20b904e60fd8ba0824f08a47ac40c1807a01ea001c35309de148c31380eb243204e40018455024e04f469881dd03b60cac33f81d503be0d7c11d85c704ca1aec35e86f924e2076406082c683b748640018455024e04f469884ef02720d4c291862703b6096c8e385bd056a1ee40ef42b581d6010c05286b50d761c4c37c81d9035e03040d881b31cc6043409b830b23a20ad40ab831f205d0ad692e8e4283bb4d5c0ab814b2075076e0ed813913bd076e90c800308aa049c09e84ef0272189c0ee930503b508ee11d8157029640ca11dc2b51c8907766988cfc83b7076c29a80eb06a6148c0ee81d503be171c132823b0d761be40ec81b323e6275a0efc1df02ae408211dc0eb0b8e1f2c35d80c10df207620eec05b01d60d4c97686e1025a398c01781b103b21bd437d86b724e2171c11d82571cb607720edc1db02960ad60a68eb683bb077401c8157196240ba11dc0771ae2077e744814d1c7d07767568ea9077e3ac209ec139027a24820edd0331c8a0f0481841d580b6156465541658072029209ec4ef0006115429a809f024a189c19581c122224a7c9b883391af9041e083813c821f043c096412789de000c22a8dc70a69049619581a8821307d41284003a43213bc001810902a6049429a85030435049629884490006042407592190272027c32c80410876148c1a98125024e435c27781651ca221640da81d90dea) (q (ReplayFast.packedGroup 6 0x7962a68eff03ca2204704454d99ce3bec786822b03ca3824066921923620214781854d003e477454c83bb0dae3c120f2cf0d03ca0f3e0778ef683cb339c77d822d03ca3c141e18ca7079e2c0c03f41e583ca329e0e18ef702963bca0f2c6c51e0e02546738efb045a071c7858cb7035e03840f28f0f1aba48946538f029abb339c77d8067035e1aa493182950d59356e0fa8258996f03840e38f0b080e100c7828f0706f20f9a1e7c1af038606fc0e38ef3244e0f3c785499189de117239cc409080a356c782470b82963bda356c5e11dfd0796031829d0ad61ab43ad80051321002e038826301ca48cc14882ad05463bf477d8eff03ca002c10a870b0e7232dc2d08d5b8d8a3c1a4f9d1b11c11050603782fd0c360ddc08b91870871002e131856d0ad63c144f98f0e801300240058140822b0454a1d4d47863e07ba6a1c2631e1901ae03580fb01c933e614a82991dfe33e477e4d2786ee4782691cf0105e70bcc7794d0d8ada3c32675c2ab08320f9c9618033098609649d4825299cf0bb47804cbf812637d265dc22b1e192f060798ef6959306d477b4aa788124c4c78748fb81ca20ae2088d1c8cef197433b413d827a3e6a411d0a11cde053c80747d5829e05540ab8f828f9b1f34130825d1e2d1f36789825f20351f0e4a289d302422b6a380c4ed288519de32f8661178117f61b391b68183384431380c10cee446c1698cbf19d617f233bc7010bfa00f4311862705a6096c184867701d23774119837f0d561adc0528183026233ac65f46778c460c2467345fd91f61c042f086010bfa0b343e185810afe01bc2078677081e18948e28033003e08246c187cd068a09623e6cd950c4a189c6bc86c51b161684613838d17f51f0e38085e10c4a188c16687c324ee08846c88d9500660ecc6c3856910451f0e47d87010bc20b3416987d5260209c46ad83b3105637a47028dad1b8237c41b384090f8615bc3e6482b8c4a188c65d8823985a2a6c2cc8c248fab18943138d911b2a35d46c1856b045a2b241c68aa68cef189433b82d50b76209c41580972509030631182d30612208c686810b1a4603040a58d5c818334340858d23021a350c31280071afe208c6ae80ef01821aa491687d481831c040604d0d90460b4c3118309197e18940038d7f19d70b4c31183090e023774119893902a2357265fc62306123432411c01b05aa0b4c411441d883a058265dccbb0ad615b46f94cbb9b6215a46d1492b88ee3012411d1b119751c06709870111f637a46f183c325c232fa380c8811c261c049828cbe8e03385416682630312103c70982d505a6346c0df892b19d6208c69387011a8d385670986250c4e0e4c6f44e138c460b4c1848e1107923772708c2d3110232ee31183091975356e019801f1c31349e0708ca699d7189431383931a4d24ae3118d5b0612348a411c3cb0c46189c675892b1046129c6f24d5b8c46052c1848d5c99d7470435786250c4603a401c80790b3616745d0492b8c4a189c1c98cea9047015c41148fb8c4a189c1c9401180220e9a113c22721c6442c1128ec8844f23ec11682271d0523ee85f82331d2523a60df8320824f049c4748e170456384a474c22d046a3d42093cf6b024e388242dceb3283512fe0e084bf245120c64358dbb10b620c4474822911f523a64748f5890b7216c1168235204a356c7a8485b90b608ac7208d5b1c25216e409885b1c2e06344954dbb9b764d2473d4e0b87861d4a33ac67513e135660f58206951b4b84161493f81f250b248ec227045a3a3a489c91d122524de49b907f045a39a249bc233044e39aa48ec91d03a607344e0491d951a072c4e54913927e24dc0e7891c90d73f6c4358e3904523f3247dcf6b1ab640d2474cd5b2055046608c817890d7244c1158e2885870b0c47d886b11d20b0c47d886b1d0123ee16182310466089c74848e9845639f245cc41111272b1c28f488589be2d72440c0fb011121c69da84a2906b00640158e1488c716bc9e243378a7e1744975863d1ab215fa16cc8fb11d1098e04b809904c6068c70582d90c86027404d889d11d63494438832706562204458824107ba0c2489342639c220b64231928f1c1620d494c8f3504c622149438871066e220412088b0866f203c16c928f1126124419b88b92502493a131ce0b1e6a4a3c449880f0c3a025c0e58d011dee38fc44088cb10e2098c3f54e3f86a60c2c705928f0c8603540698097013212440ef83511f321292712c3dd2005118e0148019025a05f644e883511620f740be41df88c6077a708ce251c21211627384d91089389604b8099251e382c0d1883d89ce138c41e417d813a025c04c817d1c4a418c0c68f2c9c4b027404b809902fa3e82666c0970136333270ac2051b7d384626c889c9c174a3c01480190265358e1ee85af261212d26acccad1fcd343e01680290871244e11682351f8d0b6606b802d238a0b62464c26104be3f0242fc61f246920be30686170afd1d4e01c859f06fe1ace3a986b28737138478c42d98736035406480970052006404d802b013222d49b0863b10be08b448982d9254a0af414686530412349409688c9105e4a640ec8fab1002052c1778f84905f217c116863b26c2032406a891305b24a946928019005204b415e802b0136025c14682091192343c479933b11020264947882f03b6) (ReplayFast.packedGroup 6 0x208a03fc42f0c56376c22e84710706332a038d1cb02b64922037c47700db10a41c684e3087d01ae2dd85ca8047165c2aa400d864e199c3138d2e8017197c3108c14801303cc1ef4005800a449413090da800b099412f90d08003002c77f8001052a0012000c00100123c1c006806e801333e477992e1080a100c004400d99f23bcc9708409080e002605b8f0e80030004002cce71df5000667c8ef325c23824385800919f23bcc0068b0300163bfc0048cf91de6000407380d125c23824031875b254e1a5475d86a925b2001403f8215074a15941da8f04801b33e4779800101ce4b8470480bd2455002e07f80008013000406880cf019201aa000c00900023c14038840f03ca3c34131854c80133c3c0008f05081e00249708e09004601b477d8229001500260008f0500e2079439c8f0f00123c2c2018f071c0e175479f40098e723c3c67c8ef325c20022000c00103ca0624061800c831301b477d8d0d25c238240118229052a2f043488f0c801b050c011806d1df60a549708e0904522f0477981890aca00347878f0d0d22101c05b400d831215949708e09004601b477d8ef3052a08a45e081e5074210240068017197e119c77e8f0b082248ca0c4c02300da3bec14a92e11c1208a45e081891e1e15bc20488a70f910626779802300da3bec9708e0904523c342b683c3114e2f6c36c80b780123c2a037c6c51e0901b6786806d01c602da036c06f03ca381c783818900da3c120c4c06f03ca103c0c4406d80de07940368f0b082206266a180e480db01bc786802325c238240f2826301ca104c7878569052e2b242bd40239dfe3c349708e0904c6008c2b2858500da3bec1d69277053e3be401e840f1e0a15a41e18f0f00fa106420f86a91e0e3c2c3a491731e02119c179406d8046098c0f2856b0ada3c3c78282a50511008e9708e09004601bc77d822d00da3bcc9708e090e16200a011c26325c2382400081e519ae3354011822d04663bec77c8f01150a079c17a83ff05d20f3c6938f03081e3c146a783ab1ded008e0118f0f04c607946738efb03120a8c072429d83e208820c4c29d04c64b8470481e501c60ffc14f869103123c12348c3c30d210a7e970829e8047098c0f280228b0b4b84704822d04663bec93b8ef88a9b0ac407243df852e4a9a1d6c1e501fe2a121d5c14b1a450a7e1e78e0884330f0c8db40b783ca01bc13182ad01c901960da9262804703fc2a640099dee382400480230d5900266a18008804701bc3d98efa80130ac40f28d7d0d1a0ffc28f4001806235e478283ab1dea00041ff8407080202dc785400180123c2c0008bc11afe3bfa000ccf91de62c0c6bc8f0500023bec0048f0b00ca008c78783ad083e343465380011df600a403587c8804701940008efb00123c2c1d58ef51af23c1465380230ade16143e48cbb07be3bfa032c0091e160eac77a803101c6019404a80b7816e3c1a032c29f1dfe033c0008efb19f23bcc0328ca700364a9c96c82191e1e0aac77e89f30e0908666bc8f05194e15bc65d8218853f000477d8d791e0a33e47798065194e0a9414f8f0f1dfa15bc049923f0e39000615680008b0b002478583ab1dea00c404a8f070a0f105c05bc4c71a0d00060048f0b016e0eac77a8d791e0a33e47798ca70202008c01481e508223bdc07281b301fa38240a5800108ca3c242988519098e3c1c04a86e68003002478583ab1dea35e47828cf91de6329c080874d000202541de8f071e06131c1f240b7804600a40f280e7016d00260048efb055a33e477981bb1af23c1423383ab1dea329c08085072596024c6a38efc8a0f00bc6c58565044100262838eff1af23c142c28f0f0ade0a8c67c8ef30376119c65381011b16002496545858a0e3bfc1528585075b0eac77a8031005e024c04a8efd075a3c1a2c2c5071dfe0a9465b8cf91de606ec6bc8f0508ce329c08092ca8a0f006c28380831c1100362b78cbb0019141e5e08cf91de606ec6bc8f0508ce329c1148d0d00190eb620c825902ee341a006c751001a0eb21d5c5070756339c67c815b15ea35e4782872508023c1c55385848e4b02446738efb19f23bcc0db85071dfe2f041d58565194e32ec3e44507901a3c3c011802903ca0a944a8880d08263c3a1d5c80d1e1e104c6bc8f0519f23bcc0f2880d1e1e3bfc6ba8d911e16119c014802301ca2f040db8ca7012201946c183ab0e4a00c4a1b86810a0e12b42598cda9b2300a4011932b01c9360e6ba880d1e1e35e47828023005207941ff840701ca4cac7854d759aea20366738efb19f23bcc0db80911af23c14653856f081236446ca8eff101a360c7044d95854636466bc8f050812339c77d856f19f23bcc0db8091194e0404011802903ca362c96587c908ce32ec78581631dfd362e6bc8f0519f23bcc08080230052079407380e50822103478588ed1e0d361e20885310a31360e15182a91dfe3bf45e08229197d35fe0118029198d35e62078031238927ce11489f29aeb0ac4787480d978215bc40693231df1002e0f2800b1e1935762568d0680d701ac7864cf985de3c0266dcd071e0d01ae0f2822b045a3bfc0358e08996f008c01481e501ce336a2bec5770afa186a653cce7194d15e62ba8578994f3bec011829d1e1e07942098cf8960706cc77b454d854a336a14dc0ef02ae01ea124c29b0491)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dcc214838709c637bc23481d127f90ec624f8a51076645b2127cb6301422e7c30f85390b660b243c7870709b2138c5c68b731b5e127c6a4402380462d8a0e4cb63039227b40e5824f1756008e24c8022849f2d8c31c82b517022dcc66f931506ad07262b28bad1d3e2d8c0e48bab0c721b4c15a847117022dcc3198cdf08520e1c27187691bde463c2d593fd23ee074619684fd219e2e320e4cbad16c622ac45786430c56126484b84410102192c2058b9f0fb6165c3a2931d06aa07440e48297254100865b183d5004213bc5b9848d004500865b190650042167453c402180420ec44f683d5175a3a7c1fe861d25be1f4c127402187aa2eb43218b63014202045cf85350b2e11c401043d5915a22c42108423067d093e273869b27fa16cc8e38625173d008696f87d70eae1a041fe864316c60cac0408b9f0712093c1ea8b7300420f4a1fecb630b7216ec5cf8ae70712165c25783fd0fa21e846fb44af96c616e45cf8597071202849758ba50a724b943d38759170212048c0446fa2c2153a1fecbad0c56165c640864687a7189c8cf43b193da199c3328e0d19fe2cf40af8b8c80470f4c1d88b7309de189c5d6861d1d3e028429a8967170211bca1a92191b5e2e3427e86c1131a008c4f68e2f15ce471c1fe8b5080472d8c32180810dfa2e7c57393fd004511be1d88b73175a2e044b38b6307a6190c23789ed01022e7c2cb92df0fae1d5c1fb83d488df13bc3138bad0c3a3a7c0508e2f15ce16ec1fe8b5100d6471c5c684fd1bcd0ff60e58da487a70e0c5b1896717020e245cf8fe7174a164490383a50fae1d5c1e983f780ee29e21d8c3b1070e2d8a1d8cb8109c63db45d640a193ae2eac5b184af16e60e1c27180a10a220ec2050c4af16e6138c5b1838713ae2eac0508b8d0a160ec65d68f6d170102864588421115a02844138b63095e2dcc1c38a8513ae2eac2f184f5103e1da48c783b1175a49e49b943b19162108445680a1104e108c2f18ac8814322c44568d7d052212bc5b984e316c60e1c54285310846275c5d584f511562b9c9fe8aa70d02142c2eb8b8d170210b440f862f0ede1da4234876523da1dd41d283fd07ee12dc2378ba5014206dc35883b10726458a553cb63070e2eac30e8e9f175a093c7178b9f010227b2257ca850a621084297842313ae2eac30e85e3115a22c425789ed038e35f45538ae717ae028c67a8af51c9e0e0c7174af58a420d245c689ed167a48a40af8f2e954f189c45688b12752209c55385211593175c2f24aa79c9e172c6ed842f286a4c6426744af93ae2eac5c0862f0c4e2a145b185e317be3b4c257850d0a222e3404084d9154d12be2f18531084214bc4eb88ad116235f41a680810a42172c6ed842f1a9212ba553cb9f0b2e16cc6cc4a859702275c5d5848512cd27ce9fe938c93af14c49ac498f8a7216342b849518b2a29e22f1c4f50b7216ec5cf8ae712a22e044c68bab16c60e244c786d30bc6108c5d28cb30b1a0e948ad91351a6e1af47bb923d04ca43ba4c7c49f16e6138c623876f0f1e504453c498d970226345d6402388e22eb45c0863307124cdc011498d8b722e7c5b184810b2e31da4bec21507cd25462858b8d09b22e049ef85b9173e187c2d5895117561c243e8918d12cd254631b8e2a92674db4540426f8146139c8cb826e923b187c3108bf69207151c12c48db851e0a14192833291b316dc64e48d591aa12044c648d591aa12142488bf091ab25ec23b897c8f9b2efc6b38bf5131e120c61b47258e4a1f3478a413380b611548ec8132855b0c14156829c919f423c813814b1d25219e29c80aa83e307c415747e98c3a4bca292d24f1b6e425c3ed85250fd1208e23e90ae8f9311cc03647b389e606b40d183270169005e10382090b7635aa009c2b1038e1a343d987c90132005c6be841f05621a343d981c70f92208c19581ad002e219c04c940d23ce18943118627021a0bb49f68013248e0b0c25580cb0db23792433c2b1038e1a343d987c910460cac0d689330bba19fa00bc82326c21a3427a801711aa23648769097090a233a411c2b1038e1a343d987c9083e0d440b98520901b1a3420f8702900706cc0eb47c9835204949b747b389da13c4590477b82a62f0a393c1510e4d1d6e10a854923ca4c823a8c6350eea1d7c93745f9a40a1fcc39887810bf20c4239cc17902fe07042644725813e1f3480c826520591c7604f825f1eb51c2e69691c48e0b06cc658470196be1b9e1c68b568db349d436c838715311b661c692748d9b27ac5b8812112c907de2dc81f68177126c3bc877b0e921bdc1d380c30176075a356c4070a4e11841d389d709351a561e3824b25a60a6a348c1050d9916160d48053034d15ee34d85f30a9d15be2d985af192901ae194806a8aab3d141f890aa8a9b014c43344979a5a0eca1efc4f923550f3e62d8c8e875b143438040238046165c6e943ab87560eb4736822521190eb611782231cd50eae8408e69045241fa1d0c5bb25b90bd69e8855085e70bcc88e90f7044a3bc2179c91d1d4208cc86342a5971229c456f8cb5171502ae1c680aa853f17cc8cd42898c5e2de210ac031003e04b20f2cb6b024227920eed32d092d00160028f6b1e9e09747b1418991b606247c481551c8d06260a781491c59039e668853d26f502f626c85af07ba240c1e640b783ba) (ReplayFast.packedGroup 6 0x16ec5018bf8861b247418692eb09ea10ac1c685b309b2362c28083dd0c8a12d446b878514061e4c2dd9291161514066188c3910c10c3648e842b1b1614042fd8c31185a14ec1ee85b309b2372c42f8463061a159c3e245fb8b66362c32287f88a0310ac1c685b309b2362c5d983dd0a76140476d8b1909ea1e7c3c785bf0d1e47b43be862927f616a418685fa9767362c4278c2a96330f7467a49a39b16268a2d3c4d9176224746c58bf7185210ac61385af07ba118c8d084f525d63094316853d1632169a5d8cbb9177a2ed45d8838d0b662ecc430476987ba13641c6842b25ea11c440f876f0ed21e4c8f68c51262e12d2322c53b07ba10ac1c684e31bde20dc23190030c8a2c626d1c3d12265368699c88609b2f18b43f4446f96ca2d5c5b0870116be11bc5ac4d9581664ad4029845c9b2337242644d8f97fa0e346144d8b8cba00826bfc4eb093e35fa6c1c50b0d1d319e055916100d91b8663386e09aff142c29a4bb3976611dc5d84ae5843a2b9208ac115028535e62d98c9086c70cac1b14d758b5e4a726b3c4e123a932ae2778caa9a8f083495f4d4389d6373a44ac2b5093e182c44a4937926e422c73d8225212934f625681669a6f16f437e4d2f834e34ac0d14d23865a0a1a686c0211a0f16bc3f44c918cbe3682566c1b503ad2b2e22a93ec8c0b18145658c910b3630b2565c5950b1e30a2302ca9f1596163456642a98552181267fc4f308bd33e62a181e70ab933d676d8ce79c063142652cd3d194a06340c28f1e99774f5465d8b8699bf1c8c51d4cdb84ba3d1a66bc08f012a3cb2526ca4d146a13f45144a0189de117a2bbc6650c3615d621b84350069013e02791b1019e49ac90c81e70aee15d450045778aee013c8d880cf19ae49aa2bbc04f2362033c935921903ce15dc5004aad88ee12245564cd783ce21941044cd580aa0822665c4df270d2f2e32d8661179532fe22a813080fb50bc777403980fa00e401d800099772e6c27e8b7a996f459c89585a122b906ee0da81bb20292a1e09c8a86996329f4653c1fb15d5282627384e31411324e5c2847716ed2326464800097a3036c5e84c85834606b427689a898ef00ec077815100f1319e9e58c2108fe2622596c0ef01d23cf217ac5b5057607ec17a46e1a796267c605849518c512fe26286e1097e116a594cb2d165216c46494c4787ce30de10a8dfa8ea31d443ca852898330cb44f74c158b1a14e416445898e161622607c61f106d2f3e5e78b610b3a29da3cec5970b661e725f3c62d0b2619225edca110b26270a2fcc4f90bf12f3e2c99188978305347114bbf86ae4bec96a46758cea2dda5d6c031003e04d2547ca8f0b3216745e74a8fa7122a3a5d5c5af23312e965d286f68bf3057c26d85f8974b49ec08341e583ca257a5cfc96913de04845ba4b97a31e49625c6cfbb207a40525c0c6170559046608c91e902f12dce3108a6c96c7073c65149af972627a40e78b4c915722ac5f38a3d039626ba4fbc9f703a6283a302c60d0c0a184c30c8d5a96a3185c30682f90b012cf639c84ce88db10b427e846c964310b49d583cc960713dc05e4af198b632120dbc1b1036d0f462d983d08e4f06c43934695807e1a5253cc633268528ee2d88af0879b13641e64601805e29e2012c54b00490c5e1ae8316892f180424b493f8a5e24fa05fd257017d07b60f68a3a86ff03a485441a585a6069201cc03906fd2bd6230917c8ff7190c3fd43af8b760eba573c4eb1b5d29060478a40959306f491b4aa781f235ba542c5bb1dc51fb608187ec85970ca416544d789ae363a2a9c5b30aa529e600d8dbc944319cc73b4a03a67e365a0cbc149032d1fee31587fa875f0ca41d7499391aa264a4f6c2df273d275e2cb922e931b0dc41bd845c92eb300460c84fb181d259e30e8b8e92a301648ff41b781d638ea083c1b7020d059612f8164925b06fc91948b186ba19fa2fec3bb0bf9125e30486170c1e125a457c12b02521ae2237c5390b1611dc23748ad86e20e5a18bc317262122ae45581cd03a6280a455c92d12e91e7630e869b1b321e742f692e48ff3162c61546a5802e0a3a2f1cc672305161e27d87f88043259c2f18021172e137c2c38b510a5b074c352852c8f3316ec37e45e38bc62e022c3c021172e161c5c084fb067a2eb22c3cb810042178c2c38b97067a2eb431987f88eeb144c68e47598b760b4c00b83ae88df11bc9ad45e380422e5c23f89668b0f008426f8b96895f32d451083588917074c245936887fb18cc1aa935323ed045e24f81430216045c44a43f789b6057c88b43d583960d5a1e8c4e30f310ec630e904483a313c429a40a18c4a4d72010c02103a2028497a8baa81430744050802125d62e945b1859117020bdc24083a522d90746050802125d62e945b181d116e6127c5c08bab07fa0ec41c18389173e156c31785370c124ffc99e43b183a22dcc24f8bab12ce00845c080a125d62e945b18591074a18bc23883f70b0d07464b38471014200849758ba516c60e1c5c08cdf074a1dbc3ab8a7900ee16541e840218042259a0e4c5bb238d008e24f85348043008c5a8802126c22eaa011cb630392008c5d581d113da072c5c083570e7a1dac66f8b73049f18ec15a41d196c607442418b8083a32e940118bab16c625442788bad174a18c474f8b63049e16e45c083a50762)) (q (ReplayFast.packedGroup 6 0x13cc30a88af08b505c697580d90db2189c3218263061212a49e581af0c5237644ba84f302e210bc727846b123907f607482331ad106be321830909524f2c8a740d981b211c40d785bf0ba2110460841af81b214c43208c1b08421b6406c847109de189c9758c111b6e1f4439881af0c260b6c16e882f0dae007c4c68215041a2f646c281a902b60c4460f41af81b211c49758c110c82306c10f86430db20c243138263090e331406681af01120b04385857f0a8a240c1f38d1b235207f43dc8859184d1ee684b8441081636dc3ed87450c860c24547856504c622bc3dc8cd306ae0d5452082b301e60a5c93285e5050a1c842d585cd249e43842738318890f190460d821f068a331206cc6d918aa33bc06c85d11821036636c8c5501b233bc2ea8ac109de098c34084870c320ba417e846b106e03348d880b7184d121e24386270cce15e421782730f89036632093b119aa0362677c6410afe1b5c66ac43106e2467262ac4ef0c2a1514235839723392b06277853492eb30444ba859d0b2e31545604c298b06160420d8d8c95230a1c66a828a925730a4548859912552a4654984771521306e2c185810a8a1b5a36cc6431326129c36c4bd98cf60cb45ec4629a1422a3c48985990b3a18a460d4cdf803602a46424cc7810e0b02662c26318a3108c0724c3799fa324450b46d98726190c184913f0db216642ce8b5e88d711ac22d4c2d93f21c22614c59d0b2e12345524c2792b2165c4b14c2592a2117260fcb330b2e2cea608cb670b2e2e8a499c42f126526ae249859713553026207870a9807071c0724c018cc2369a137c5b704dd2fde10e80d89267189c332893297eb196c9094bc58cb6197464a4bb78cba2f125dac33b01c9283627384d914192c16217932e925724ac5fb4aed8cf2179253fc5ad200125d64ba84f909fa300a4b6c11716cd2426a1a8ae6896300f4382411789624d8408b44bf986e4f7225bc1f504ad045e1a381168233187c82c4117823212c431b8b05022e189c3ba84b716be12fc4848b42897f18dc33185d116a24abc17684be921325b4535890914fe163c5b04a7f95b207ec15d856718562ed44c3496d976e29fc576896d17762ed60e984ae960b12c425b8b5f022e2fd45a185b30c3e2ed45824bf58ba24bac0e392af05da4ae428c4bb58b6629ac4848bb509aa2d6a5dac61f1b162b646778958960b362c5db8a7f15da2ed49de896c92132c1460e858b183d12fe3858582896f04640a484b0822f198c08c84b10f322d7c08b89df16862d7430f8d8b0b660e6a0c8c6d325d6242450141179afe2d6c331879913be045c59941498c6e0ad208bc15f1afe139c33184ef093e1e645a18b5912b214d421681cb09ea144425f84b7022e4f8c010878907ba1bc483d900502920642258c33d0961260e313904091a71e640d548d188361c2a3c1ca9709aa2a52258c4b112b117ee2c98c24896312c42738b5f09622d0c2d985fa8eff1dfc25d45fb8c3e362c0e587ea896312c44428c08896330244ef85fb068e2d9408c86270cc6083456c81190f0612c45994783a51e136446844b18ff2142c3c1824109621f448c684d9180112c639887b51ae60c4c2588b5a8bf7234c4c1866b0bf62fd2604cc09181716cc5af4c09a35e362c38487d116ca46345ac4c058e4a053c4254bfd8f3e1df47b44a0f89ce137c5074bf9870633fa4c1cc29130612146024bf59b1630a46028c110c5e13649c64bf39a922b9a5f8cd3f034d2fae60e847d180d162630a86190b11221e31787e881ef03dc0584577910e15da2bac8870ae92546443895097a3221c5e848af910e22ba496c88712591ae644386b8977b221c7034bb9910e349a47dc88711f52ece44394449763221c6d946b1910e1ac22e3c8870b8d1eb644387ac9633221c5f54505910e141219fc887067d175e44385d6962f221ca0b4aff910e503a06dc88701b5268e443940c8d8f221c363491d910e4e0a466c8872465209e443882690c3221c6d44837910e35f23e2c887198914064438cc682c7221c0b140e5910e039201ac88700691376443918688df16ec5014119868e046221bc20d00490c36090895882332d5c186811909d2134c5af846f123a1c04280830d08de2d7c08c84d309d2137421b443583f2464208cc91d061a11bc21a8b5f02321f1421b870109ba14066048a93180e0e34280470189461b4a26ec5b309b910de6018429183e16b438041198c6e1dd431186630a164bac3b681bf02f210dc08c476d8a16497c58b84cc886b10d45ab44dd88e610a46c58d54886b11bc186891d16be10d45ae85b309ba362c34d876d0f922d62380c38d1b164ce46f74435910e13b431b850b1f32503c0df83ad099a10d4949446f861a11bc5fb85b30e02066c5fa8bfd1b163a6c5f84701919a17ee28587f888df24742378b5f09c6032c38085b31b161a6c6f7876d0bde4e342fd446f96be16cc271830d0a164bac23747f9910e18fc1a7940e8f8b139426e8a0e8c8b34e4266462983a6260a2fdcc210f92302a2d3c4911b45159e2b3937e8b1732d40fd82bb0acf337c3d4430d96ae0c345af84b516b514062c78836896b0e342d98da0885716642c58a9a861b24746c5830d18222fcc60b85b309c61a6c3b6806f18010c365d8891d09b2169c2d9830d17f623345fe83dd0a76372c1208aff1346) (q (ReplayFast.packedGroup 6 0xed600d8391076a22ba0c4c1010c86036404085b900ea13bc0c492410cb611041c191dd1ae20ed2220c61d0b222f6c7178b0714a90ed6528862504c6156c30a860f0c1230920c4c5b914a219047f38dbf0a7e48e20a0c2eb1a5101d608088150c86036404081410b72108403a87030bc901d608084210846205432180d90102050492093f1031216e435182a10c4a0acc248808504f24aac03a8719076a2c74220812f0eb20c244564441888236dc5ff87db209220fa248c1010842098c40a88270c860364040814124824fc40c485b90aba0c2411fc1c30b2d062606c85b926ca1d6424888ec828303642dc8dc90d46189432182630c823f9c6df853f23b204bc02e852b1bf20dc462f933b10ca08fc027859d154e15641458b3d0ce605048e182e91326129c0c48ec5228a0f0c4ac459d81b23f9c1b888788b2318742ce859114c238bc4e6481581b2190c04090131212490458e8814921328242ce859109ce273240ac65b0ff627ca150c221055e0a8210fc6410baa087c2c0464b8b5e00822fdc9fb0396073c4d64593839e507a295c5b90a0b4d9c65e855c85ff112430d41018202190c06c808124820bfc2fd862b0c9620543ec85050f3624242c98c1d180e14ac508490993862a4c2958a9691a3042c0968059115d17ee2fd88d10b262faa468ca9308fa2a5a2fdc4930bf52056315859d0b2217ec55889cd09f6359a385d3dd004d17e655d828a8a0b2c8c54542ff8202490417f80d90b724f2c47642ff81b2190c04081010eb22054385890926ca16e43ad92410c3a247430a82ff066217e46b8810b044e376c22d88d109a614122fcc0d90a86182430b860f0c2a16e43128263115e2ee42fc491d8b7215746b88ac7028524262dc875b016d1c2e06c85b90202490432180cb11da1c2c8ec80d90c8602040808759102a242419d81428e170364321808102021d6440a890923ba0cec9b2870a921316e43ad8131031123b61af9279088117e606c85b914a2098c45786250c3a156c3078bb112a24db422e833109a623442828593183a304c50885f91775165e30b85968a0b196c54d8a9d0a0a2a52468c59d0b2217ec54189cd0bf22ae2457c2630ac615741c88bb083d7185c0f548ad9d8a3f840a890a08eb74c8c90c85628eb31d642c9859d13091d6649c859112811c2e6b881428b2f18242cb41eb83d615722cbc597060914ae27d852a8bf716742c88ac28b2f33e406e41018c8603647f38dbf00ba14fc32085650b72098c2cb8a512762036c10e804f0f721b6401a851707ca4c1c35081010d82471417f869f11da170a2cbcfe71b7e017432085b9072a372425080cb06e24cec02786bf05f2470a21bc667086d14162d783dd1ac9121e2d990c881b303640fe442b89d219fa16fc661176d05c640c841703a1043e3ad810e82db0cac276816d02e10946019825083fb275c21589d70bf62a620b8cd150249036606c81710676108c2108263067203920b8c0d9066205c419d80d883a310bc275819b967a0434267417181b2165c4fc833d182205c4043873b0c86187424384a9279636dc3e981d122fe0e4c0cd86d717fd074606c864113f20cf4608873b02e2098c0e888af02561c2c2bf8ae5115a14120cdc19b0d350746468813709d62c120b8c171066203620b8c1fd01b20cf416f8c110c86129c495875913f205c40e884f5212d05c69278a090b3a05c23accf7b0e1716fc22042df85be07f406c833d0c86032c56385971a661cec2438c1113f21d643858207090e30f44ba90f123aa2c32385c9f907261c2c10780f90506493c5ff819a8eb327149c6470b86564cca297c4d9142d0b7e32184a503fb07f46a180d9067a3044315865b0c4e1904297842109de117422f86110c2a186421884710e164ec42bf821d0bba0b7c4c189f911a114be06c852f0b2f24ec16983290b7600743ac80f9285514be0fe8d4313f2036419e8c110c56196c40a8cff2796234228ec3290eb107f606c833d182218ac32d86270c82187435e81fd09ea1474297853105be376c62a9305287215fc32c89f90b7e23449b987f30e1228342ce859709022aba28ec41109ea2b1c28e8ddb08e2425a0fec6bd01b20cf4608862b0cb6189c0fe84ef286a2b9c16f943913f2196446884710a690b7e1698f7b065216ec48e8a9083fb1af406c833d0aca242440a893b040e50e40fe84f327960b7a0fec3e52432098c22d930512ea4f2c26e916b1efa43c48bb8ee9006e07f249dc2d31ef60ca42dd8a91066208fa16fc0d9067a0b7c608491d9b5608fa468d38d141a16742cb8a7485bf27e416f924e902b190c25447b98c4e1994217861a817f01d405f4783803e0f9a36cc62709ba2eca314c2b30bc91666550847d154515161a680e4868b19ec2f2434386860d1407244878c5618bc634859915690b7e9c28597141d06be2408499127505c6504859709c62a9206cc6d901b206bc2df85d10ba630440b8861905c20b7c24384f50a2e147c40a84eb038211c4235845925f2133a243c1af0ba230442df848708e211020b8c1af0ba230442df80d902e213d49e58814890f06bc2e885bf01b21b64608865b0c3a2fcc4ba9373102a1fcc4d58c0b16be1c242cc8782835f2d440d743118a3e070426741af81b21b64320864302e212a4313864304c60c249e586291bb206bc468857e835f) (ReplayFast.packedGroup 6 0xcec19c8c5092130cac4844c1f89be0ec2484c4f31211090e209824284f72db45ae838704f530762dc8625226e183c4ca4afb8cba341a19fc421067d2a6654c802081f703ec1474a899b161c220afcb7902be278a523c21502e128ce3308a88945b139c51945f58fa632443e8865d19fa28b438442cb8bea1c2211fc2cb047e096250bca170b6e46b440f85af163d24c65158931148e0e9457d4c0b8b6616dc52f41dd83ba4f3a06ac0d30136032406a80d7260646c46054c1b8136302a608cbb10aed302e1318097181507766cb81dc98170014161918a8a9300ac01685488a8b05a4418880687030d3c2a2417987022cf40bc80e107cd2ff61ee89a6939f273c0518a6484d309a49e093ea97db2ff49bf4be397da0f745f147178b761c5a55bc4df156d154e1ee855283eb198c0fa8c22980f139c26c8a34960f07ec5834b1b81462c6a5ffd08b2046052c746480181fe109209ec859027a20025f9c3a513112c965928c34826f066c1f393dd01c204dc2654bbb9776363a4a3c61f128d2fae0008e0f028e3c425f4c1db07864daa5e4c6610cba2f22409c8131f5e39b40a3900c958305147244a178c3a36643238a1709c61f443e98ac097b723247df4bd9869e175a5e9c5ed160d15ce29c8572947f074c0e58a3e971b16cc3364a05971a25dc0e98a3e909f187c427497792ee2e34502425381be094c5064a3d89c6355a0f7c1ef147928360df91ca93631c940a3884a925f26c4497416982d2283471c4bcf884602122a8c5390ae246942a84b138cca4d12588cb1316212eee1c4838718992c462db8b10918b21ec12088c497734a4c2684b8d839a072c5f449b19362073c4bb442b8cca10aa583c61f249925ce2fd897295e3055c85248739d9242940a5903e879f316c1e78af109ee31ca1b7c1b103660dbc8e785c283b307649b54169971a05440b4482d97fe20b44398b06847716544e7418783b64dac1de823b00022ee40c38f9c97733ecc1de8fb4966313cc1c94afda5861cb468e4a0da07a394a112c5b90a8615820eccca5044a0762370cafd1661125637093cb092924a627791c6924f3afc506456b924e15ac2b69148924f440c2b4910c83bf077c5e98927125213f44984bb7a1723bac0a59050960b0f245824b51a17e3d4c13090f896132c2465b8b05877a2c12591c27124a12c86673937e963b2c2459083bb16392c867538ed70b423b3a58eced91dc216847544b099dce3ac42d08ef0960f20b49ca41279b76000c0934b05a2ea45a42d0912c892b2c1424a847b133d2c164d8848318c52bbe6599253202d2836506913e946f07ec2b34a31933e318c0e68a28941b3b141de9144860b037418240a18cca13b40504645941a191426c84e7146e288c9928a30956b13644af49d589ce27524ecc4e715691db627384d913b1191626c828888330d3c31f84e9068e142c6c1864508320f9c3b6803102f12abe2178aaf06e6133a35cd1cd0d722eca572c62b170928ce26c8a328af719243e887d30f4215ea561c20f1d252b062d78c36957716ec9544717999a209c38b80e4901319f433d8808945b137c5164ab589b2279223ed2e916d211f45b64ab18cba187493f4aaf885e461440c49238cba1fa2240c9270902248a556c5af07612a96107808703592a8e095812917612a869f58ae2953b24d40fd8944953319749e74a9794d207ec56b4a95848217047b44a93a6f21c22547c0a701c92a2e7fc8eeb02a242e252ad0df14a92886331879891a70e9489646058cce234a0fec1fd0c0911b6319846c82cb03a40b2429f8bd60a7a300c0310c010c6e3388a2085a3024466b42a986360aa2146c6730cde0a3c168828c950b19746cd457b8c3e15ea073c5c101cd0f7e26a83de8fdb0ca4542471d80761fb214fc669053d1a46159871c82ab05543484a8389b2358a04fc09f1e9529567b989e683a345948b883bd1ddd05c60e883e701c204dc0b84a3d8666160a517c61b06ee113c63f49a1890226824bac4e712e905b6066816c943b138c5b843f7885a13f41fb481589ce205250dc4f7164114be273852e942f139c2718a1c8a5f138c2974a118a021a3a4ebc5bb0bc917e62d78c86834b0ca42dd85f9034923a6413827111d121f601384cc877f076c2b681d983b20efc43e9056939b138c2738a1a9387170401049ada43247724d5c5b90c4a478a4c1c4df09c62db24bac4df1479250627184e713c124ee4b1848516f924ae2fc8286923b07e48ee49099e820202476cd77285522be0e88dda90f316dc2d78b0890cb13645ad483f89ce285240ac4d9145d1a1e31586868beb17d421f462989d22cf2237c26308dd16762df862906a9160635c85808b33137c5a545978a7e098c528855b2762087408042ff8c4a155c17f45918cc219745774559865a0282295c62f0c5a2dfa20ec41d19721a3a248c62f16d1015602a80590359036629f933b06e24ec203ac26300ea03643588bce82030e3c080444189e2478a156c6090c2e183c30a862525fe0ab211fc0cf1add06265568598820314fc1c886d880eb03640808075031216e427783b50c86020421180ad09221894210844104c646c418482c107a608fc2f2942509bb0ac4072423f8b72098c4138279047e1572248c4210b7213bc1da82630d46137452880db2386495c2f091c510c911061699257238d)))) (q (q (ReplayFast.packedGroup 6 0x57c9bc841913b1057e2d980750c3a303c3f493cf070617bc31784711c9e2cd45bc815f08c512362d98941181e1fa41c68490888b00842d985eb091a111427389d913e2291c03f44458cc20ec4222448d8b6625041d8848d0af517ae4ed9199168115ee30e857b0bda17ac82c464581460f747bc45fb89c6139c49245f589ce27aa2c9c4e313a912fe2758aae882f105c25f45898cbe1e922c3c8d10261157e26d877e80ff13ac03f41a585a60692297c3530bf514ae1968cde898318cc2c341e583060792073c63101cd035600c80d4835b06b408689a882db0cf40b64481885a2a0a1d5c47117f105b61d58a7d090205b2246c38d16ed120616983af26ca083c22bc2ed0585111662787e8875701d40b683ab25aa1f5c19485bb05a6008493c8a7e875701d40b680430756111401083af00d61e641078b8907d20f743504445808627a45d5802087574b543e8876b00862dbc2718a7505a60ebc9b2820f07262d7c98d82ef05da258c1c3807707562b0422242ad853e2f4c3f4416d855a05b403a896b08ae1e3c3eb8b670932418222bca7d194e0cee03a82cba6fe00820bcc5b500ea4b543e8865b0c3a08fc0bc42ad82da01d496a87d10f420b2c1568a6a85970b2c11fc075047d0b2e03a92d50fa21e8456c82ad9936008211fd2d50fa21e84379802082db010c5d1804305962b8c156823f0b6e01d419d88a509e6189c96a87d10e620edc26c8b89085e0cc40b68b3b248a199419589a30042180417382410d720c4c0ad8584876f01d41d8423f80ea08fa165c07505950cee60f8b928597010c96a87d70f2218ac5ce8b5f00424c945be42ad95c601d4315865b0b6e4dd43f4423f8b6e0ec42718b6e83e707cc1d84179a19229ca050c32d014104de332928f085e2eca076c4e3091a0e1c0ff40439b7e03b49e5864300860c24076807502f103b609b834f0c7e010c3128643069a0d040f180c9132a02bc07641e3906e2bfa0eecf990a162bfa09bc1dd026d04f60a39010826f04f409b93ca82ef18bc31688ee827b192c0f1804300ea190c09b823f095210bc2758ddb02e2393c23582cf025904de02181e302ee16e43128643069e1064655813707220d1c47383092432091c0148097025a050c09e42478c7e0d041a7834d18a108fe30e864d0bea190c4ba88ab279e0c246af417782ee316403a81770c96282c1d8417783c6010c03a86430ff6191c3ec879b059605dc9c0823f07060ab412387e8855b0ab464142478b5e2fbc5259043191908fe3fd86470fb21e6c11f93810fae1d5c57d8c971866460c64641778596078c2dc804300ea190c0bb82470ac204dc30783d2848f192c1c1873b0ff6191c3eb87571dda285449889d082ef078c2dc80430c86199c1e981370596078c277862527522cbc03a87fb0c8e1f5c3c881771906091c3f4417783c60e44277928f02ee2ec44ca4137861204da167c4eb02ed0b2e03a864b0762139c01089eb058f17043de42ad8952393a123c645145905de0bb8aae81db0c24076423f98ca2f742c98a2a83ff18740ff87d10c8e17ac9fa41ff8ed60b2a0f1c1e303fe08fc4e241ff80ea192c6c581fe847f106429741e391aa1fec03a89410c96078a112c5c1115507fe29587e883c73a7c6cc40f78c2a2a8c1ed40ed8c2a183c5c04043867a190c04080ed05a6010c07b93ca82e322bc6ed8e4f06e605c207bc1e301da220427780f7008618942dc84811602028c1db88b081db190c04080ed00864f2c02181e308e20cc458085b70902139c2778bd700ea07fc06f80cd04aa022429a81c5076230144d0898a83ff010c0f18471066213bc26088af248614d20f1c6431326010e19e804303bb190c040408b89e604ac0d640439b7e010c16980750086022c1af864302f312a48a8408b811613bc02182d7011216e407b86251162183c1db85c900061582045c04305a64774045833d066201d439d89c527fa0772097c84324d2132a045d1d927f204bc198804305ae0b3c045822106ba16e41c180f700ea1894215833d02fe19dc50b8075175232a455540439b7e010a078ca471a85017e320845704aa091c25b80e30b11010e32180431212017c076c3310b7a0ca414787ed154e089202fc33d01da010c2dc84c101e2189427792ed00ea017a09bc55f055a2022078d28f15ce142419d40ed866204dc260804300ea190c5eb80f101d904de4dc825481e312a445740ed89521fec7a6873b0eda4ff43f4405fa7fa1fec39d89d90fd1010e0218643067a0202021c05f008502ce1988c2280bf0cc402f40438662010a02fc8750fd9010e2dc864300be12ac1a9887504ae010c95a8562808704c42a58f4d0f8600047e28fd31fae010c0f1829301da0b1c39486ff03fd017e60e85b9047e15842a1833100be0ca463c405f847e15842a1833104ae04c402f801b0166020c078405f826e08fc198833d026215842a0854300ea2f5c211808900be00d441e928118ba207209bc23f0c4a15842a1833104ae150430a84e902f204dc5eb8423003646c40784179885613a41918178847f08fc60ec32b183908fe2dc93f9184a0ca41438331047d309695a812f27f2108c04580f10662095a078c3530c86129c0784aab955607644f84a178c564b7c3e8876b142d03c67a687c31fae38d47e280f11fa5282e2738481890212642428a0a8677) (ReplayFast.packedGroup 6 0x216c0858d7b22121eac749908f036a075c37b92c913b60dfa022c85b008a409c26380c30f9b41b432b852303860f1c1bf86af0df21a560db908e898f0114813818310b6423c1f891050f563a4c34a9109074f131c1f440c38f563a4a022c04508ca0e9a022c6570306030c3a78045074f262c88140c38306195c29181c30df2200c847404586ce0ee40228523038636741d3917301861024882910d211e200c18186f724f6178408390fb20da097c67590f887430e8463e46579416195c3e691069417195c25149ed88c211948848dc7204d195e42d8657220227b41418425285a104c8848ae71416021c9599429202e12a2505d1092206441c1dc846116b127de1f88f52932f4f1c4cb49ed90b6103421249eb9af6442232bc85b0506115421284132216195c2c1856b00ea2e9a0aec3c102ba0dfa0e1c1c3211d25d698291028387070c467ce9310b602220e1c073119e070c039897493b7042c565910100e6262c95949d584ea364a4d8c18d1a2637b242dc0fd1d26216c4ea9305136127567499103138b0f0c88549b1a202268e1e4910a931f0f2c885485b81fe03f442d898f127126863f3906c931f03f4749908f019a25d24c5c6c512ef0fc48824975919e05443ee8fc88aeb15d4a0e803492e708041018c1080ff01fc4b940bf817e0bb4160451d86de17221d7c4f106560ebc02a851c91e7277c186c30d16ad23be27d920f14f11f666ae81668dff104460146fb8c2a185c08e46d588f211cc4b046b98b76348a308ca550fd5177e21688ee8bab26c43ec8bda8ba7024c67840138f8a025c0094589895a145a09cca7b02722ba22bdc4fd16b114be21684fd0b1112368668688889f07e40b643fd8c821894333810105ba34a21d6c075206d0eae30f8b5e85fb192496a862d185d0b161018201006909f6081827c845713ec1fe422982d224d210ec21d04523b7c1158e96845308d41149114843b44d475a822d21f906be559847b1589022e58681d3152e2d3203fc9fb0a5e07345f2403d80ea19042a5807f065a00f4045816d05a6017400b8799041e0db2045c07f0c860c240d7832d0c4e0834160808b010506be01e8383043a19940d7421d94ce16cc2bd41af8c4e01fc2dd86fa807b01fc19685bb007a13cc313928908b901fe2a589f9007a06bc2a580210cba087426f84d9161a2024217807f075a0774658421d8af60eac9e741af8a96081c0b686430612438a01ec643007a0cb419583090a96081c8718a9d010e4bfc439403d825204ac313854b0c86087422786ff05fa0c2401e8cc713da4be461188f5004100f6321854b043a113c17e83090c4e04ac09486ff08aa13cc2ea8ddf13da177c6ad8209091a438c894913122a23b2412e8293045e00f40d782c4891b04ac04142fd825612342ea85d312e90876279854b0c860bf422c8611043a05b43cc8206843b13cc22c84310c2204ac31383090daa08746368b1685fb34842a5844b11e6190c24683090256331c09486270d7227b4043854b0412438c2c082fd27b608344398a9c891b12340b648f38c4e04ac094844b0dfe152c32185d50ba625d44bb46ff8cce23cc37f49778612174422592fd0256189c8d882c127b6177489b497582da4a0c103851d014e2ed212ac1ab04a9207640e8a6a829f01d4156414d829a053c73d491780ea18ac3f447d5922e0eec1e48e72863b1b0423385c284370c749054011a45a1d24233840700221a4a0cbd4032371054e10d87d512ea065c0a98e3c92eb1f545e08e26883b34b420e493192e22662492cc09105909a615d8268922f429c1e18e708b8f17842e348f79d824a4a435d1c9285903ee2dd820f01f60222129c25302f64e4a409c81302d221ac6dd82350456051472048d793ee07340e58bcc91a71e941d948c59966494c34748ad892a12a446290a1115a24ba462c4950952231410a83b32289231624a84a9214225dc5188a3f17e614ba3dec2e123d11b5630586d485b3440c203910882c301d43de409d81ae034c33186650a42027404c86c109fe0b62016c0d7005a0584131809b122e23dc46b88d3118a246248fc1fd000909be15d826e921301d41e748ef89ee2a0a3d7cce10f5e1482468ccb31e7e0ecc1bd84c8919317045cd47f78c661a143fb9324916310bc332862726da4eba457c2612241229624b851b0ab521d60e58a2490931ecc1ed483d872643aa243c61f090d20760fd8ad8823337bc2fb8118901329c40fd8ade8ff72be41d28af28fdb196c51947d9800223241328fce8f4b08544c64115822a47940a1479b9d820faa3bfc28b051e07a40594469871611a236ac6150c321b5220cc8490831178e1c485e318291db62148a3c8e77196c8fd4469874a18d49ad84690ede13d43c8873b0d1d1d5e5928c988e7716fc4c74729838234ca37fc2dd0d71022e054808a8de7037c07085da8c0f181c84d45f5806642722f6c54b0bd7081c0b6454f8b6a2c1a248d1a7172e1e7a246cf7b040d118e22e8059123e04b2222d3790fd10186030804326ea010c03080750c960ec45be862f0fd219845d183471675110e27e848088330e34221415f81464ada030c15f068e057c16e84191282139c2d9807513e2276496a87d10f421114030854f0bea14dc32087b8888b0e244ef441980ea010c2d983b10af60e244b6415f80ea00847698445091a)) (q (ReplayFast.packedGroup 6 0x3d4a007c009220a44240078401220600fc6569100807f44240258009220a003c2009103080a443401f80451f92014c74983ff10b60fc41ec8f530e4e025c83681c109b902968808009220a083c4fb403fa20e32b40889100801f012c88391090012441442d81c70822233487c800f22020da40298e9300c60f1c077803f0d524b243a383f11ea6025c3e2910d0ba61f1c0d881b3095a41b481383431591014e0079101221200248828053221a03d44fb4053801e440488481c710b61044466804b001244140298501012e27da029d0f9001244142d085bf008a3f248839101087a442c1e28aed08be2fea007c1650096441c00783c112e9003e07780451f9200ec88481c710b61044466804b220e0a6c35586b7001e3d4c0c680a516a20864885400f8d561a2c3548713008a3f2401d81c710b6104446690f9001244140e1809728722a9c3e2825b03064434124800f0245012e884885b21b1010618885168013423c00486c50081002602280eb1ea6055402580530012059c88040098316060c0298379082a02ec8368009221206e40228fc9020a441c0e18bc30d960fb43ec418b81d63d4c0aa804b10b602b2029c0eb1ea60554025885b015a00248849107220605540228fc9017641b408281c30306014c1254155801244241eb8e9304a203bc84740098012007c9ee4009a4d244040758f5310b602b40c1908f008a3f2488380bb20da04140e18bc30d9e00240e281b6817703ac7a9885b081a02ec0c182b081770e9c884840d220e423c1f38527008a3f240e1836506e60de48809103087a0ee423080ba81d7423c075910902aa0e9c8364155a11e03ac88480451f9206348838105036206dc0e280090d9e1dec0aa91010dea0f9492d8d3c81d70f5c16c80451f92441c0e180eb036a063429381d7048a1bdc88092a303150b6674980e904a344142068e932786441c0228fc90076070c88083c700f61aa43a4818b95ea062a10cc16503860dfc3df86a90e92094487d85e1221a50d4882821922060dc420793e90a3508661b5821884a3096c02e825f1a0a43e20b3c3730eaa474a083c2d9211d0106881840d10b636746cf804102ce3a4c88f84252212041c7a9804b257e083441441678082440c20680451f92216c07781670d521abc3a486f904a2060c0c68f5305631e0c056425190b60944880910b0bfa443415881bf17790b660e185230a62075c0da910884a310340e1885b06e6141c21291090a462b320b3c0ef008a3f2401d91030386271403d4041a20601147e481c320da04140c281b100823a4c01d80ef04a21bdc37a92c924b601ec0b3823d2565094688180411d2603bc0228fc920da06c40c2840d0386216c0eb852308490106836840d008a216c88f8425221214cc0208f53009634bc0564155808a3f240c281050386441c0aa8bc31d26092e12291008013216c5de8009054643ea004c0451f9204140d886e502ce12b442d8bbd0562443400491d3220500260d8809100d21024004424586e601441c24155808a3f24077824b02aa44248808cad07ca440c25683c10e4d06de0d880451f92041481381b71d2603bc38e81550dca44040b3823d895a0f920dbc045204e3f2408281c3243244045e186cb245a0e640c5c6c52205057608184670db61a4a083c523211e023c2038069008a3f240e1885b036a03ac0c68be103ae0a4437b8bbd24f606f481384670d3901060228fc90082023c20380690a46070c08281b90316423c07581b706062f8437a825b0522496c0b38245095a0c2c11e83eb04a243e2029caf50e962f0a022c1072206103c8e281072206057402980450cae0dec8ce8bac82230f14885403f807e0a6a083c15d2202014c88380450cae148c0e183b905b210ec277845902220d9c8138465259a1de43a4922d002245cc0839109134244121b3c65705b213bc0ae805308b2044421d910106ce441c1dc81c3211e1ab44f542d982ba4404022885b19a63d4c4bb885b008a334c7a9839f00a6441c32b852303861274813846509360b6484784c70eba41b2263cba5036d1276029910702ba44041dc804503862094749837f0d521d2457a910922461f3224dc04500a6441c0ae91010772195c29181c308ca33043a791c10e36041c24e906d00c204344fe415d80a6441c02281c3260a440c5538f530936441490c8e9313da057224dd3052206014c88392191d260f0402992191d2601145538f53260a440c02d910703860dfc35486af245a1be438d849b087604d4085810d204e41b423281068937014c88380450cae148c0e192cd0936409c230810b22121f9c34a906c80a7014c26386d12201131e2638f5312ee1b1402944c790b601146694053808a014c65f910080a7195c84785312212216c3f28e9301de440c0e183bd007e01ec354801125fe409a022cd9f1b3a195c0228f5310b6014c6a34165a4323a4a022c80320da066484787ab1d260114880865709e2367c0b2910708aa131a0b2c0990306070c42d930522060f041bf86ab0d5e1adc37c824b22121044496850121f2059487d4803a11e1eac74980452202195c29181c3036e1bdc964837f0266263c88347ab808a486488044c7a6ee0e4a022c04501d6423a022c657008a409c04381830a46070c749908f10061bdc061d2c9244a442a022c045220e195c0c185230386) (q (ReplayFast.packedGroup 6 0x4e940318e751d861a840168423001218942778a51076a1b5c0568ed91c3a02641dd8ecf00060c2204cc9891426072c0518bd512522c2a031c02d0b724e94004810700c6026485a80b314a21b5c85683c3182e15ec61a40b382622e7c7db4099820e002401685b9274a018c04c815102ae2d941e483c3016213bc52885350dae455c65f8fea816304c42538ff28133301c4c489b7134e26ec1e483c3079616bc62487630eee11b44cf4063805a16e49d28009066e018c84f809913120f241e1913d0a36450a04cc15102963f7c2c3903880c70cf4184402d81320cf404c802d0b724e9403180c7020e45e4211800901621a8c05981a4816302c40ea8f7881330c240164063805a08c41b685b90c4a018c118810702d63bbc73d800901320db42dc8625024e072c5f1817d1c7204c42a689291c42042c0ea417d9cf6047c0c281692276399a0b5c009013200b4118810702d6047c0a881692176031c89d8c4520cd05ae01680c702d63eec08381310a9a13bc29a8cbf0aa905ae0048099005a08c41b68157018e05ac277853302623fe20b5c12703962f8c1ad9376824f29241ee8a34821700b41848009084602c42dc93a503820cfa063c23106da16e4312806388820c22016c23106da16e49d28009020e189476490a5229a02644398af102a245447f285330266018c08585631fce156c5ef8559248e00b407b409997fa26da031c1310a9a13bc7b7853502660fc48a04009808602642dc8625046201d41b6820d00c60c249d28009164609e42f083d30e3223d461c91508013010c312823100ea0db404c820d11fe10842dc80090406041c2f287031fce1904063867d0a6a0364253844905f215e2063c5b90c4a0f4c14582a91a51018e19482d311fe1dfa004c0990d461894118807506da083408385b90a460cdc21082a1259e0cf434080750b720c241a683471d9242948a98009229a239c1ce8063036a03bc201809520f244a42598299018d026603a81070b72049c19b863f068e1a3c33b85bf08462f6404c8019250222a4316816b09e234bc29a813308e2156c32385370fae1e442b8888b074a22620b5c8450fd1049e371808102fa010c1988231020e05ac1228127008602047aa80751ae248740bf83b3094e2a2c7fc81df11e5049e021823100ea0db4040817d048a16e47aa84ef07a6012c11a82051ae2079c093835d0bc9049e2dc804309de012c2ad80750de617840a18127045105f6040804302fa091602c8d1882fb0204118807506da041c0b5824526ee1084211832f02fa0d0a122c67d048a513a0b5c07508e205ac29a42458b72189438c4235a57a1572118cbcf1359075652680a30dc105de2d883b6820f041c0bb85b9038e490c287882710c21792083c1d5067a041a0eac17703aa16e40bb82730f5e1f142f2417781ae034c2908231066e13d40bb423181ae034c290822f9b0e4bd210cc33d261505de13188b502ee19243e88781004222641e6889c83e300842e08bae83ab14441a68836838b0904134416b89de134c62c816b161d070e4168b648383098c43d88511232191448241bd87ba3f2a0dcc6310c6a31ca0dbc5410ac106c69d28d908317139c2db869a82cf00f40304165974e2acc1d28a9e82ab07a41534123953a258a088c3010539041e20892e2820b3e4c2b68f8481eb06a42c28d5281d70084061c075237502ee0e7931c80cb255c0328954817318dc667896312b61c046c184b512bd029631b8c3b08d1026e55a84df1b06258203dc0750c921f443da80210a7616b44a2807b0b5209041a3895480f7008403a91bb0c921f444a2865d07de369a039c0750c86255c407830900e636fc8718963153a16ec501896b25aa1f3c3ed918f0e8a167434340738042203c0fc807312c6081c2d6853b0b760eb4501896a80e701d440786b112d64b543e7918f00e616fc34340739fce14fc32093050afd01964b081d512b6260c33087e1231e01944ae868912d64bd403987ea80cb39e4032407383a607544ad8a5508e2260c33087150cda1f843b88723231e2574344896b0cc601cc9ad895f070613b41c689630ab2251401089350576247451d407389ee1f8a032c96900ea4f3c4b4405380ba0e5a025c6150aae1172024c0751245011603a8886807f0b0c0f8803f008a3bc411790f6808b08d41188e8e807f44e475e823321b9004618f8c2280130024847400f9aa60a0c0568d2b226d0026008803f22020024882800f080606d404a81c3008a3d4c02480531d26018c06192a6809303bc5614045807e440400489768023233c01f9101134600fc0398065017201147e491010092003c0e1885b00f61abc37c80112206103c36b837b084a041c4c8830c8023070c0228fc9009202e403d86a900124414201839f1a9e0044813804b21f617842b5910a80cb3a4c880800f008a3f240e191070a4e10f41e38981140225ea029c03f0149012e42d8293052e43e4886809b049900fe01f92191d26442c1e18974807f00fc025906d0132014c0de8165001244140078403036a01147e481c310b6018c01d80ef00f61aa435787490e8e019437c829103ae0394209840f221a440c1b59173075213dc2e283e080a7003c0228fc90386409c90c8e93007603bc03d86a9002225d2025c00f001244140228fc909661c9c0b2403f808a3f240c1818d154e) (ReplayFast.packedGroup 6 0x14ec2d6861f067a255c032802d09be2a12016c96109be09044a286630f32187c32e85ad0c21008e4b4802300e62592011c02112d228643e7918f004625ac2e086868047008429d85ad00ea18b48cd81f901d601ec030838d1442256a000d3a70001000e52987fb043900062dc8001004600b4274862525da19940e48015099218a400d8d71000621a2016c00109d216e40118c0d002a1894215802d04b64ea4351803711a20a842108423274a13244218629033614342988d3b003600c46ed88271a5646c41ca8153105a20c449c40378c4a000427493a9002a16e43328fe7238604bc9d282e10e7100b62dc8015000213a40118c0d0c4a10ac210842306860cba00ac5b9000213a400a80810c76194415a85310361008e2178dc8802b0004004c50b1f321fe2001c53102e100060838003005a0e7c004800109de008a004c90f0c720bb499d40018b7200249fc82a100020f940348015005a0e0c1188107008e00dc01c803b07862a6c6158c13045a06f201dce3708ce388a01cc56d074a04147d58e29029600e201bcb59078638cc714856d01650006001800907ca16e4000823500d24fe48ec8231020e018c03c80370542000c00485b9000208d4083823107ca4764034806300f200dc00a802d16b20f0c01d8997133615b474c403b800600242dc8001046a041c11883e523b201a40318079006e00540168b5907864fe401d856d0ad24d8c04c4079823e19c4339872b09fe069c0f28a2280d347648fa4063805a08c4083831d005a018c1d2803b800600242dc8001046a00dc9fc899500761b32031c003001216e4000823527f22654479803b89e237f4102403980f226144bf897b130e14f42b484d90b5e12042d184611ee10056016839f0b72000411a800907ca0e0c0018231020e1894291836d006e011c44a839506ca018c01c803b02d2005403e807900d245e203ec3a5136a269405e83dd00d3119c8274015802a2d6201dd1930c76050200ac06902d2265c4cd899d103645e485b8ee7209e0e8c2d781b5007603bc081874d02ba039c108801480730db41f28ff71fca193c69482eb02d200e2031d359000500e609f8996805b000c9ac8009005a000c2dc8001046a08c41b6803705ee011c44a91470c4a193c1738d28806f189448786d30c72127c06c82e91a5100b60018009005a243c31c82ed01b100b61318003000226542dc80090462041c17b8047112a00e48ec93f9006e14d421192f50ca2108433e84f11ade1834479802d17d205fc129870311d21792016d2f70d9a14f40164037800218942dc800304620bdc34f8047112a3724031864f006d018e8c98002808f002408381331aa100e611880030b720bdc34f8001112a3f746e486250c7600de173861a8003000c304865305de0002016c8f30d9a4bdc33a85950b82018a000c02d0012000c8ef86250c1e185c3048d2900ae47642a08c7f0a7e125c2ab85430c8608c408385b90a4600e401b8001008e01f471b8e2308ce02cc2b680b0816731ac1ee8c5681630a84714407d8b72152c1e18753046608b41508fbc808f148c7188fb51f163f0c0a58233016201e201bc5230b72041c11880030a8614fc0048557092e18242a091df18fe189430786171a5200dc02b802d00724764321854b008e01f40598e73028a392a059c151027901f6291854b0b72041c11880030c86150c29f80090aae477c24b854118fe4764312860f0c2e1824694803700ae00b401c804700fa05440a383c317d6402c119875280fb00b4291854b0b72041c11880030c86150c29f80090aae477c24b854118fe4764312860f0c2e1824694803700ae00e4023807d0ada15a404c8145054239aa04cce55055e390203ec0030c1200248ef86250c1e185c69491d90a7e16e43668bdf135231c2023c99700f2011c03e83a5136a0f744d2407d9c3639cc7258e87031a06cc181825b04c20a9c754404780fa011c1e1809901663d240c68705045a0a8486040b3846602c6258818317d206fc0bd40999e36407c0c6823318ee4b2482586f7159901e64bf83dd130d011e03e8047016201e48058099202102c684490b1013308cc705407988ce421411980790d5248b413e40479e86011c79e407d965a03bc0748f43008f119c788403982d2265c03e813f007203bc0748f44807300e485d8f7f20a643d40c681b31c020a8488c4039837600e423381031eee42cc877818d03ae1bdc367804680733c7480a9023031a3804150902a805b000c30486530012477c312860f0c2e34a402b80370a8231fc29f84970aae150c1f286430462041c2dc854b0a463504177802d1fee45e485b91691ef205a482781bb013100b66a080b1016600e40c1802d078642b47f5818d1ee902ce11682330542430a01cc0b3078600e4359859e816742b438290468163350473a8ee51c663b6470e8e4d036a051404cc4671361018e4e389d108862722016c13111e600043a98e32801316e431280030ac63f9c2ad86090ca6108c328860f0e3200242f285330842477c2a182f7046200b412d820d05020a84098870317b20bbc1318544805b16e431280030ac63f9c2ad86090ca6108c328860f0e3200242f284210a86081400c8bd90e05002613c83612475000e083802d04c6000c3fc8080800700249f285b9274a00240018b9f132602c2001c2310b72))))) (q (q (q (ReplayFast.packedGroup 6 0x35c1318807015e05a2083c4490722464c31d85b9114a1d6c5358a510c462654083866305ce0bfa083c86d159e036c1d2869f0c3504162dc8a511fce14fc0c8838307222b4c0638b03157d040e2dc86230d0213ec0828fe71b7e18e429f805d258e2944224875b02050416238810513061302082c4fb0d024d842dc8a6b114a1d6c082855b158e34cc0e882630faa03dc48941058b721d6c452863b09f61a04238862308922b1c4dc8d330d820a74a1a8ae7156e23bc29485bf0f2a444c6208ab882072b1c69986c10c3646e417080db237e032421241019a6e16f492393ed0ac103ee2c685e28173136405c40f18a8e2fda077c62d037103b60df821a81d3197c1fb40e78c82165a063c627026d02f61968716817316bc62440ab80ea4b5203cc2710486179201bc037172a011c03c833d015501e6023807d17320cf40b08b9a809314f46ba403780fa2e6403a80470092228419e8b9b25aa1f443b580371fce36fc1c1921904020db40808078806f01f40238037172502ce99180fa816311441c9407da6c2011a03ccb6d13062dec23e935a808f00845ae80b1173201d42d7804701da2db2023c0210b5e02c45cc865d008e2e54450807917261ac4040807d173501e60588b9900ea00840238b95007a01e2058c047172a1b4c2388b5d004219742d780b126f202cc5b6944b280902ce5a580b10042011c5ca80490b7622845018b9b0c462dec52a8633016613ac2e593a901e2328c25f85bf062e1792059cb7b170e32ec28b842d1ada4682058c0490b76011c5ca88a11406008419690cf170e02c45b686fd16f632ec28b8c9f030102c60108b8714ce16bc0238b950da611c45ae865d070e1f7a023c04714e616545ae40ab93862e6a023c0ab008e2e645cd82c7004102ae31d8047169619442388b5d009216ec5cd863100421704651925914aa1fcc19690cf0ed609ec5cd85cb16f632ec3fb407ba3420082023c02100f601242dd8b4b14e6011c3c5801516ba1d6c03b8ee71cf629541ee80a1170d011e010853d00f618dc5c9804713062db4055838d0f4e1dc43288b7b08e24d6a023c07b0aca2d2c0248a2114aa2d7405884eb16f60e9402340b180422e1c9f183dd216d01ee5cc861d0c5a01ec4c186490fa20084052c65d013716bc38440998b5e41aa03dc0491442279c5cc861d14e62f9c3e88cfd00410126010807b172a026459c8a7315c209040248b990c72194c2d883071696026c5c98dbf03f209a204dcae114e601245cc86390ca60c1c5a582bb146e166c5ae409980f62e5404c8b931fce0e0c0248b990b7214fc11a88a11b7e199c36984710c722b8401085b10cba188c6b88d59243a1b1c17f8427130637bc5b6409983562b844f380a30a9629cc09d820716ba0e242cd8f4f256a43aa03dc56500422b845398b5d0b2a01ec2dc809b1672090404c8a5107662dec1d2912d03ee095a04cc0210a7a2b842d8898316da188404c88c91509026e2dc809b14e501ee5398b5d0b2a00845c98b0d00f646440528b38813329cc2dc8099013706ac5ae859516ba2b844f380a30aca2dec45283a517ae3dda04cc049173222843d685bf14e6008429e8ae10b622ce412085a50f6e1e8c5bd8b5d0c6a1654848407b95c209042a58a73161a163c2c58bed1696170419e8b9a80932b8401085b10cba01d4024809b172a18b4222404995c216dc04d8b9500f6012426980990cc6026c5ca862d15c201d432487db0e8a26ac5a593eb14e5012604d8b950c5a0124010409981322b8432185b701362e54040807b80f62e4a04dc07501362e4c5708a73161a02c419e8b4b068e0aec59c8567004102c604d8a7315c22e4c11f8b9a81372284358809a814b06ac9bc409b8c86020404ccae1004216c45cd865b00fb4de448b4037867a008429d85b3173200dc5cd407b961a485a03cd379086a0182039c2ef02d101a619482d311d9019658d8a2880c70c24182403ba16642ac1de8e7a805b14ec4a34015807200ec4b1802312d20054016403b8076018c40780390d6225944b4862d0002258426f8afb0041018e01d8969101e00e435887588077203c01c86b112ca256401d8595126900ee01c8001007616e440787ad0b7e008435889650a7a25844ae85df12be1e2c57384f512b20e9497a847109be1d42023c8d314aa42ca01cc04712c200044b18023007225a2023c96b09be4f5c260895c8077011c01d896a808f18dc956403b9306256c4b0895d0daa10a401d8963071a502421f403b92ba16e48ed876b26b60e0c96d8965004217044774039807225944b1801512d625743198959182a16343cf875f264a008201cc95d12c6256401c8cd912b500e61c4801512d6196c2d9842908ea138c6f74015867a0052011c6430046008429d85ad067a25ac01bc44f0759005600a896519b2174405c401592b2198c60a878f0fae00e43118015128a083401b8020807328644b44015982a1e7c3be801512be008431b880f252225541a4834b03c5005600a8038806f16b401b880f0b76280c4ac8965071230543d38767007231244af4039806e35fc4ae80a512b500561a7863f002a0774010895f12c6008c0a4876912b500de49085fb09b635fc4af402d8042258431f86630c3e19742d68347005a16fc19e809b12ae01941cd8921006e1e644a24037a34624d2016c96112aa) (ReplayFast.packedGroup 6 0x5e41684183897a009a0bcc5b9001601d431292ed012a023c2618f7882ab1f443c086250b724bb42698091012a227c44d413b801616e409d817902aa010a0bcc00b00ea0254049912e8277180c385412190fe1f44398809101260c4a062c00b015301d4008c0c30c99002e0ca8883001621bc42e80c50122023c04982bb01520044135866b03261bbc3a183588153031445981cf00fa02a40fd8001114502a615d80c5011e024c133813b0023085c3a083588017002c41980a9002206540488095011e226c4418037112e073c216855e8153004400580a91136136c41940a9916600440488095015213bc24f853509ea04843c484b91135048600581950122023c3788883106604ec0c940a98122025405486e923da05e4008889a815302a40058091011e20cc0c981210396205a0bcc855097610b446e413b83960052008c011116e22cc0058195001220cc441807d1b12073c3779200825f002401b40ed8c3e2e32008c021002203b40488093062621fa076c7330e6a1e4c3778dd700160654441819b1146000401b40c5801620ca008c0a9064a22cc00581a5002221342738d3109d213ac48688e31b121bac478847323b5004619280111166002c0d28d3109d201f2008c00b09be0c9432d88b3034a025404985af0022210427d8d311daa060c453847323b61dac81487c907063f9c4234011812a024c6c486ed0de21e4c00840a9832a220a005c8b3032a06c400581ab1106002c048809310fe0c4c398873d06aa0d5c05482bb10ee074c40540a990c647f440240118b5217a4336400b812a023c049800b02f202a400880ed1ebe0b440628a57025e26a2062c0c5001603b4168808f012a024c7af80a925fa24b2062c1790152002c07682d1012a023c0498f5f01c60384062412f805e0962076c12f00162904047809319c605e431180ed0c761e6a097c011015205e48af90171b6a02a40bc91548023071c0bc80a900164d1c8da8623012a023c67982d1241a482c262802f0c361464047809501263d7c071841f0836240c00888a6815302a40bc83e88153002c047809501263d7c18f82d0802335141108f5680170044364800b09da37f2005c00b00221b240488095012602a409786fd04ee4f8c838412f9306224444d8091012a197c42a861f0f0e4cd2054c8a30152002c00886a30122025404993e3184641c2054c00b0c6e029c046813b069623ea005c0110d920cb42dd8799219e067c0d980a9001616bc2d98910801706e400540a98d921e642dd80a901220254049812f20e209d443441b99306024404a808f037223e45b68855071a37aa0dcc61f012a023c0dc88df071a0fec3b28d108373024404a808f1a9a1e143b2879307f6375c1c688e28017024448588fd11c213e400541b399f6260c0488095120e2394310885523da1f842d7891a833f22dc19685bb219e33ec00886c90f32260c0d9819f0f2a06e446f86210fc216bc48041b99106024404a8d4d0f121cdc27c8093062622ec24588108367024404a809311f22ce45b6916f0625067e04880930e5e067c18988bc833f1cbc8f68091012a024c6a684bb062a231a008c19f002106c627881b1002337f436492ef00224ca20d8c095011e024c0d886c924424c9a0d8c1950362220c444886f011e000445186d3114e14e42c682f510b906c6238849f03620c9c448889710fe10a43308001147a228a0d8c7bb2495069670686c882431394048808f024106569b088b2830713b4275883a8207040c00a4121824206520bcc4ed0cca37f2037c62f00de11dc6dc406d82f206940c189f102f201b40d281b1036606e426f81bb0fa230043028bc68377208c63741b9807a01b20d9c1b100da05e40d2803d191506c60bc81a504b606c450c87d1180206ac5a041b182f20694361406d834a06c46258037170a2ddc41187d10ed601b20d8c9830b6a190c065924e834b01d401b81a50362387c00a41b1867a16620d2d3cb0b6a2a620c1c1a503f2060c03041a580ea16d415684e1006d067619c8bb483373624419418d9ad60a3a0c2d3410411060601580970a920a3430d417f90b200520bec037002a29540e689dc82e32e7c7d84157940a24ba0a6cbb7029a055a0b5c075174e2d941df823a82cf14e42c7854e82bb048c44787c303f6040a0abce5302ae40520a8c01b003e0f9c59e4121824200520a7c7a52389051e30f8a74828316cc2fc40c3a796050401085ad0cba235406180750fd2053c317862d03f2059c5bf40c391aa04fc0a08471028e393c1c1813f001205440ae8ae5018505766408b5882a31214011414789b22de424280148283000449d413f89be00da09ec169002904ee2dd82cd0bb2179209bc47b0e7504be3338dfd004e13b439641278c020cba085c4e30e11041e4388650820b16c40e2410394da04844df40b7816e0052057c00114e9000e9b0800316e6260c534801503a6008432e85af0fd5000e2dc8103020a22943ad8a6b26c2000c2b1855b0c2a183c2a1803b0f321ec41ed403b922600d63ea803a8007040c53e8103020a16e40838543054211443078c7d0aae115422483910706464c31d88a50eb629ac528936108e2188c1a6878b068e07d405787ad006a0bbc001880d12862b9c581893c80070d3c30786fb101a34e45738799033a2adc2e3852d0baa000a057c0c901a6)) (q (ReplayFast.packedGroup 6 0x185c3818f610b7a179416a8342834b28442f240038002000c01b4199a6f216bc9e7418d974e2ebc318803713de2d4c0f88b62810b02140bf40ad92560ccc00e80ad031901a619886a3184601a20c3c295033501a600085bd00d105ee03a80ba829328840254127a5c236ea07bc65f1a11033e9638080815720ac07285d72445023e0258001258e023a001c00314dd023e0a4834f019e18fc415834d01ca03f42dc833d009602ac90e8505068e0cf405585b903d618fc00086e3118a012c06589830cc618942ab892503862d64317808e815716e41a6816b0002033c1a3804b0196260c2b1899500860e0c9898bc9277e02ac6218def01ed033e067801901924a348d8812682d72c9c2f240cf8b7233e406782a08293000402584a4824f0cf40a440f7a09a1c243e880a916e9033e41a86b08157012c00084a1019602ac03a944e815700042dc804b1b921ac407b80cf164e179440693b3015503de91d942a811f3b4c4f9408d871e06da025c04b067a16e40008a5125260234275842f0b96133c254842f09d6393c235845b024e0664096408d839a16e4000942b01fa17942e885bf009618fc3318625011e26540218615174e023401f81af174e00fc0d286351565023e2dc81cd000250ac07c80cd0c7e0cf433186251ab2023c1c88557145e06cc3d9844d038a3d02047c5b9039a17942e885d924d635646b8804b0c7e0004435942b01fa03e406680c90b7e20ac52891c50c4a156c30a854301ee2ec40dd9341271e05ec33e81b92726061c0b5808f03a22e6451484f71469023e000938f0cee030c04741cd8c7e000407fc82b0bc203fc34781c705461bfc947851883732d646c58879008a02345d3404b8c7e16e432881b90096158c22a8b2b0b8e18fc32881b9000216e4025856308aa2cac4ca854314a21e2c1c884f30aea0e0c0068857255e50ac07c80fd1a5e2b2417682c3002a175452c8a5d14b62c0c531404b89e63d0431f862500960e449da81b2809713cc2dc80010ab6150c07b804b0192347ca1541b98c7e19442dc8191067a000433181cd18fa1144229855b0ac6150c15081d5255e0bbc9918aef037205f401a41d5a51a171a0e6c33d038b0d1c19741c1819250aa046cb59186214f40464127859e049a0dec5b9036106ee02c81b2837329ac40980148367198c9d741a5957a2b44559816514362b12063c1b3066e14fc0d280430c8201d400085b91fce011c9e58a51046a0364063804f27aa145c1b6917b22a60ba417f41b3834a14fc32080010b723f9c37186a314a208d406c928700d225bc36c41b1a64648642b041a5866e00044c180a90fa618740d285ab1d3e1a6a0d2c0a90002260c3e8876b034a008403a8aac834b2e146498b7726b60e0c96d419f81521f4403a861d0e120ec432f8b908017002c932419b801649ca0cac00b2461064e20f868d1125060e0aa854b022e060c5b3862b01d6018401e813a830701d40c1854b022e01d417e87cf231e1f443da8b6700422d842d6868519a213d41eb8ae716b213f45ad41838b4e2d5a0aac1f902aa06063e880a882e310dc0d54149a616306a09dc3890dcd014e0298149101204ea0a4c90f05da052209dc13b0566014c5ad8b8b15be16342da91a70f521c44538823700ee005209dc17100a62d6c2a5813b0b1a2d2456f8207101229c415d90da82772e2c31b8651069e04ea0b8c307255d052631b92eb0ba230a2029c54b16b6014c957834f02e1014e0298149158d014e9578b5b0a960c1c2dd819105ee288411790f3202e052421280f90bc24b8412d82ef05da06042fa800719ca014c418803a830317849708a8d11b61af401d417185ce0bb41a686370cc6188c0b88c090ba2160a0b8c39325c218dc31182f702e205e41a080e52506343c0c04179884a50b487941718846055e251882c8277361c97541218d4616e41ce8333059a1792085c10b113a2e2433b86b100022e2c533862d00ea3432085cb3700ea19842d9854b051219243f487d1282627643d08a21007a0a92080c25f04ca432a074cf5b0d22098486940c58b6603a2055c309012b04c40ab81708127196c137409193de028c574408fa7fa4f3a046cc171862177c610401182024872005c021011a002c03a80111bad02360058121011e024404980c5123602ac3e887310626230416e87810dd624443128075011a025402185b9000224346a68d89120221340b986011baa41e41788972811f002c03a808f00231edc3e98010811f002c062813b114e190432e861d01220254049808f122a02ac2d787d10b521cc43c085370bee0c4c8ca88bf11fa0b743dc810b11c1023e005864100ea025404780930c4a14fc6df821f0306199c16e81790f3644bc4ea8f788307002c03a8095012637849d3912e82f319942dc853f046a3f9c6df86250016190403a808d012a024c16e83770aee1c2c0f4912e827702540498178818b025404980c50fa21ed409d88a7004205e629e85af0b5104ee04686b111450486090800b015622dc19e88828243220c3e88121027605e403588a30e3e023c049886f0b6a330c1364179914622443b08095011e16cc6e8413b8fa21e043da813b0122024c47e8911232a17dc04c413b801604ec0fc81558f420cea09dc16d00150486090813b02aa002c02180010b7205e413a806882f318942dc92ed0306) (q (ReplayFast.packedGroup 6 0xc5c440d380ee29c205dc1fb1a0502ae97080d701a618943138393014602ec05540d78c46189c25340d38c46189c06984a71991034e3118627132502ee1e583c71bd102ae6f283c91bfd024e0fd80928147028c5ab80ab002a362c5ac842908f2000c51e8b5e814702ec5b080ab19b2036c0698b4316b200540e9848d01ae02ac05d8b61014606445b340dd885e370a06dc07d0155035e06b87010155035e5b080bb81ae18c405d80ab00062d7c1d580db004216b45fa40db9386035a06cc3290caa188c38c40bb8176036443280db09a6028c055866518fa0cb441f40db8156000c08b40d981762d9c0478116817702ec26980a301562b6406c91f10cca219206cca6b01562d0c0018b5f1386163c31880cf8cd6496424893550fea088c3d185728177134c05180ab00062d7c29c8a6b0b1e02ec333926118fa2d0c19384af05ea063c4ef40bb8156000c5af8a6b196a1e7c3be80ab00062d7c5998a950041028e055800312da00840518b610b8214f40698b430b762b645af8d8b14d620740b380cf16420fcc17a40a381561b4c311800316be16ec06c847102e202ec0698d8b16862b644ef80ed01461c8c95b8a6a81b319ec055866f0cf234c40698b4315b2008453580d916be07ec0828b3281b319e433d80ab0cde4eda067c67b0cf219bc055858f019d035e055800312d9034e9b080aa819f4edc5af40bb8156282424f8a0e81572d9405580bb16bd02f60618024815700044428b650c3a362c05480ab0fa102ee0c18014810b436c4408e8c802f008400b808501521f444c18ab0810b010c04280a580f2023a042c0a90fa2010c00b89830c3a02940218017017600dc244808481770cf403a801716da2d1406180ba814b02945214085867a01d401b806d93d202ec5a640498c3a2a22021c0bd00da010c100832d01521f443da8075067a18fc1a68347010a0cdc0508c231a3a1a3c061834f0b7e033c95282b30ffe01245a740cf904e02da024c0210092042a060c2df0e1102f61a7806d065a2aec1a6863f018202f406888fa818301b41968abb068e16ec1a6863f0cc6378405b80c1000e17d45898197087208244a8852a816f16ec19690e511f501b630e8017130602a43e881ab011e30b402ac59100da0b7a00bc0b701521f44067834d069e18fc1a0800109e2198c19680bd041a2aec06080e500aa029c00b40cf819e01d40008009018627e4a09861d0e1207fc1c68c7a819f01d400080090c3a1e8458894130e12197c2f98c3f05922d6a063c61d0cee1c2205bc0a90fa2002430e8247108a0d1c46180ab8c961c2204ecf5b01d2336c7b240418cbe47e201dc32b035a0492001d36100061b8c00185b90076023c151923b286e05aa01dc0030dc6000c04785b90bca104c00080c680070004001809d0c124ab2001c09d0c1e4b8435185bd0a7e0a8403480011a6e000c01d82d502fa36ea01dc0ab0082027430b86250c12183c042879b1a6e00042de942b084a05e413c803b26ed02ae001809d0c1e34dc020806300022b1c91480690c12194497081210d4616f429f82a10ac62a9c22a828505aa17840bc81d9126e0bcc4bc822513f5000e04e860900061942020c5bd0142010404e8063024237342f08609059a18540348085016e1a3c8d44041813a183c30486170c2a189433e804111ee132204ec5bd0aba027413c93970ce602ac11a80010c4a18ec963861b14a2070406d40c79372176a055c0010c16041a04ec001258e02ac2de855d272e000452893b52432031c3038c7d0ca2194c309809d1c1a115416282ef0239031e9cb845126b102ae2de90cf046a4e5c3518001243234940558a5102922c5c69b84f30266145c36083f517e21f042e181450b9102ae00092c680f3018c000861d01521f443e98079015627d4769869a815719845494079800201d433480c300f1013e0278001010a01a42de92eb0c7e031c1a780ab01fa033a027c0690002013c0c640cf861222b2063c001012b032406b8424809f021403186a300d216f4184853f046a190410f80c725d636fc7f380010c4a0364040804f012a454c1e782f906a2034c2bb40958582039c04a40b7977245642684085838e02140008d32810b01047a0893f0b7a018c090804105160b54000942c8083018c00085bd0cfa0cb409080850d6a158c30a860900822a9c14282d50bc202dc06981a4816f20ac3e580aa80831044a1a8040810b00042de82790326179203cc1990041018e0318001068e22e2031c063272e033c03c864101b101e603193970b7a0d1c33380010c4a0b7403c8a5106ea0ddc98782fb05e212840d880b680f30b7446585bd046a4e5c2ae83250cce18941628079064205bc08d8113021a2f4404282d5154e0a2a03cc5bd00f21572067c6a301ba16f411a93970d46232c1fe4063868e00040318605019d018e013834700d206bc0d9800101a218949d480e30a7e182430b8615064a199c35185bd053a00ec1848063289a44ec00d91cb236201e4113891321462424852403b8a7e182400085bd0ca24b1c22891dd040601e406891b10c121944312853f0c2a038c14e800100d2150496383b308a206dc01d8035082622ac58e8b09160a08b41e1910e836f29aca14801511ae424a0d9c3250c2e14fc30486150d4601a400085bd0b96134469f92c700c506be29f8347064a) (ReplayFast.packedGroup 6 0x4e72060c007116902f60038b82815f001c5a940a9800e2cfa053c00716e902960038ad48137001c58a4079800e31ca03ac007191d01be0038c5280db001c5d74063800e2ba2030c00714c9012e00389ee8093001c53d4045800e2aa2021c007143d00e62c680a2802f001c074400b885e008a003c64b0c86005c00580070072010c05487d10c3a3a7c38440438362260a01cc00b26f202a402487d080170004003c063002e001c0058ba2800f008401c804b0086005c0058bc500c2011400385f500de4a4c2178628808b01d496a87d1001601b44e6864b008901be03a92d50fa2002c40a864b018d00e602585bb00ea4b543e98325031600e2036c00b144e187467e404b8b5e010c03a800b270a0ec2021c0430c96008c05487d30095010e021866502de018e05487db0e8a018c2f5800b1542002c5a6404b8c3a3242021c017009601bc05487cf231e01b4021802309da05cc6e2887c80db002c03680a90fa22f1430e809b192901be00b804b028201d40058c8925aa1f445e2861d0e1201b64c180dd2721012e01b8017009616ec0368023065a060a036c0a90fa21354005861d0182030c6c0856e809702a43e88037002e002c5e2861d13f2432200bc04b006e01b400b806f144202a43e9861d0012008c4fc8c9080df01b431f834d00de0d3c1a0806125063142037c0370097012c036c01702920292025c0170096030c19e807500162884036404b811e012c29181ab01521f44005861d13f2137c060404b81521f4c31f80170c3a01bc01180f7009627e2037c01711620182031c0a7015e023c53e80a700de018c03c40af80f2018c053406f80f201bc29181ab015e01bc2918ccb01d626f2057c07525aa1f44037865b0c3a236452740798c8602bc05381b1137e01bc27080a7017a29f403c8a4f01d705dc01040bd814e02bc03c804a815f005c53e806f0a4606246db87d30fda260c30e864b0d35029e0058a7480df00dc00580ae80cf350c011401380261e6202ac3d50029002e0aa800b01521f4c30e8d790045010e27c87ee8017002c030832d036d002e2f6800a80831324011403d9032008a005c043001602a43e981810a9618744fc803d0cc2121c648812f004500f605487d30302152c4fc861d007a3244087403d8082152c02a84871671002e005803d00ce2bac5d4810b2745019e31580a3071203aa005c5b300ce18ac0058b45071a03aa005c00b0e7e1f4c054406796ee01bc5c2400b80ea07cc03a80a907621f443e784e30f42463c446920506aa05845df840b057e0adc0da800b01461c8460a8c9b0b99010e05487d10f4201d403081f90595010605e834700ce01042a580428083008c05380a90fa218744e985b30081029e03385b50a96010c4ec819e80cf029c2da807500c207e405487d1053e187403340a780ea01840fc829f01521f442a58b0f0b260f4458893ce80cf2504384403b870e028a009c0130cde0cac169828f041e004c337832b05a60a1c4b7825b06a61a0c2e785ff00ce0a5496b81e10a3a4b0495d81950d32084a009c0130ce21994333820f0075004e16086710cca199c12d835300760d7c17682ef0a3a029c13a86830572253495d92c100261b041f4819b08061a82079c06909e20cac55283af0266029c94f825b06a60b4c93382ef033a0ffc0c785c906de1a0c2ff82b901e6061a099c4f106c60b0413f8132837311d405141b78b76060a0d9c34f0c6e4bd429890170bc2000c9758aff250603520d8c1490101043e0048022815702ac087403f815600fa007c0ab001d04460558110835f02ac60441978156065a0d6c0ab0839066605588f6832702ac3de4115815604520c8c0ab0539063e05581c880bf02ac02f418d815607d20c5c0ab0855060e0558b1282f702ac25b417981562a020b8c0ab086d05be055820c82db02ac2be4109815604220b5c0ab24d9059e0558c5e828b02ac68b41338156471a092c0ab25d904860558376823b02ac8dc411b815619fa08bc0ab0c35044e84490550966421a06bc2e910a5034e3ee814308661172029c40f029d011e16b8d0a808710bc27580611942118a01cc0230c3a192c648402380722d249b08022807300e406b8022807302ac011805301a629c402180390146166c03b804715be0cb410680b306d9011e05d870f27d5010e01b802300a62e4432d84870fe61a245bc402381a62e3c0118b91008605240898b888047044c0108b8f01521f3c8c7807500462e245a48001177e481402385270b5e1492089c021171e02a43e887a11936028a011c113004614e45c78075067a2e44315816d0b661aea011cb8f022601d40698b8b007a2dac2d3802282272e245c7833d172201d496a87d100d2196c30e800102262c7c63a8af6822701a45c7833d00022e4456f8a6702ed042e1c480a281a7005406980a2820f02ac9d440d381a62e3c24c8107171201d403089d903f20a7c3ce41078002041a06dc38b07263fa2069c10701b627945a481cb16f24d6424f8b6b252a1dcc36f80d316d607942478158820f041c0018b8900a600e4051810714e227940858037039e000c5c4859b00ee4b8473d410b81b62d22083c0db169200dc4f28b8f16b6124c0bd40e9809e012a06dc0db26c22e3c054833d1722196c3e9896713ca062c56f40db80d22e249b08b8f067a27642d9819e81af)))) (q (q (ReplayFast.packedGroup 6 0x4d8406b8175129213fc0b981170a6e06040838112830314dc4818113050a0acc0c081151382244c4e589c7091a27420c0ca271472291411589fe8227136432f89f90632044c4a389ae82eb006c638860501d505ce9b5812703b50106056804082c7001c29d85ad235e251c187818082bf015409c40bf817e039e0038115009102fe00b804f154e16e490c9435017e039a0abc04b0122073c66e411d81ee23ba00bc017018705dc08e8048802f030c00b803914ed030e08e811500062e7203cc4111a6901d6061807509ee01e20aac0010216001a09ac001000e0184048810f0056192c08592c4821f196c32f810f00d903b6030813500c600ac0258009000201b4003865b01da1c8c0a8c15f009104d609a865b02830024036413580c2018c0258037039e192c64e808f8e7a023a051c3bd0145049e1e180a280ef01dc051411d8b2a028a08ac59b014504461dd80a2820b0f240514101891e028a07fc483014503ee1d280a281ef11ec05140f5895a4b0a079c4ad07d503ae256920c8047132c01140e5899a008a06dc4cf004503660ba802281ab0f8c01140c98a12008a062c515004503062898022816f05cc01140b389da008a056c4eb004502ae3328022814318cc297409f81b201a2007c0f9001d025633d8094813b000c0d840958cf203d2040c4e308310186004805580d202bc03685bb010246bc32d864b00c21c2439e8095004602740c5805501d5027604091af00da196c32587090fe600dc34480bc812b192c0368081235e484405e406180c2199426c802280c3096c015816f00c2260a040c00101024134325818881030004034803700da02bc0d8804b039e0202047c3590091020624680bc80fb01a4063407384b6012409c810480c3018c004816f030d013e0048080807f02cc01f8f5d04ba3d9a01fc101115d00ae273804a8053117433c942a8033000c5a64017800629d2004c021068e00a49b0800300320d3404a8009005600fc6f0820724d6005c4d7812714e900fe0158029000629d4970863f0052194c00c8456806b00d4051402b8056002401b4017805218fc00c85bb0006005c331832d14421ae40cb8a908057006401585bb0bca16fc29d85ad0c3e18fc014865108e24d8400b80230cbe002426a87fd150a08e41a7817d0c7e00641a688eb016d00ae2d6802926c2000c00b80230012081c01f807d09aa00aa01fc65f007e135401b403f8c3e00dc00a92d115ad00ae00b80230cbe187c2d687e10efa1c543b3853b003218fc1ee809915fa027c1fc4029802e008c004803709aa00ac1a381490052008471280068057008401480070032005c01180090b7617942df803709aa0f7442f402981820d1c047834f069a16e41ce80190c7e02dc02740198c7e0064001808f10560b540304019869a00a400c8029001200fc4c1809502ee0084003813900564642014c63f05aa20ac014806181820e02014c5c7007e18fc32988eb0f1a00a201fc63f001203fa015c58f009100669b08b26802f006403080170bc200aa00bc003011e028400b402b868e006431f8663012a02b4275842f0eea00ac3cc8b3d02a202ac6fd402b868e18fc00c8933251e00ac06680610b7e10bc0c680950012198c07c80fd01460bdc01f809d1096001408a801507861c940a580da80c30d1c00c842f0c7e4a3c0c6802b09d60d3404a80090cc6069419e867b0b7616e449980ad00e603e407e80a305ee044416180610ca2194c173801503322cf4642803708aa00d404581d3018a212c52940738c7e0064947868f005603341a68162803301cc2dc801901e500ae31f8775070100662dc85bb069a025401580190192082c0609361057a0352039c0730006023c050804e80e718fc07280f315760cb4060878d0ca600a600c8029026a098c039801480c3247c03040e581e6081c07282190f1a306a079c63f0eea0254004838101fa028c17b839302ad039631f8775069a0254004866303220a8430c802b035a0e0417680fd01464fe432984a1124d036e79e81012131031606283c3077a43aa062d0e7079243ba05cc11d0309027652c8a5d14c203ec52f40958ba2025441c89d7013902ce8658f4904be435204ec0b30146243c09c8007040e02549758009285a26e407c8f4721c6166c030815504aa0272059c63d25d617441768c28812b4bac28080950013008405c8009004606cc000800701460e2409c8d4b01661e9a05cc009004606cc01083dd09b2000400380a301720e242378c0e817305dc00080071ac2028a059c767017102b6219819280d716ec35240698b760ca403480f3250e0b4c7bd8dcd0842108c15580ad01c901a600980a300d2001c19480150956032c059806b01ee04c471a807701b60112035c3290b76004c06584ab01661afc08d8015014601a459881411da201dc024401380d6004c198833d004601a4003861f00da012c05480c5017902b619a80ac826f04dc0514187830e46bc01080070b5a062605e806d006e18cc26f931e830f06c4027418399d2008a003c007174106060038a86809f001c0274091800e0242032c00700c90596003816482ef001c5d34139800e04e20b0c0070ead055600389ce8293001c4104141800e2eea099c007179504be0038b2881ef001c5cf40eb800e3062074c007286503760039400818f001c9df40c3800e) (q (ReplayFast.packedGroup 6 0xbc0008115003101a60178b46805700ac4f04065a3260002023c0e101a2038c208804680bb01dc00a4051805e2d5200ec02f016e060c00e809f00b9000e000802f00a200245aa8063006e000c5d18b85002a11fc0e784e10c3e002474f930d00410146000865b00a2018c9bc800300ca29bc5bf8b7d0b1e00b2032c001000600dc07b84fb26f2196c010811d0a5217043cb84871739018e127800080a30004001802f00021b4c238849f002a4de401b817d0c964b84904814700ee32ba015ca6d005e2d1400a81cb000200ac5b68003036625045b48b6f00a2018c33a4051805e2d1400a80ff00ee056436e83d4805700bc5a28b691282073c02880010a460054004800300562ddc5b7848723b50146098865b00a23402031c02f0cb6187c5a285b30fd5018605980be80bf00e44334059822a4ac202ac0010d2e03e41d04051801219d2027c4550093005c09e4047977a0102022c015004b00945ff4043881a03d2012c025020a0444743402fa6c20002011c023280e26ca011c4fd004500ae23f847916d9008e27c899880374d6400040138da60002003c0030003018400980af000e0004004806d004600bc00d80ad00163654015864b017a00dc0ab8136805f006c04e80068047031c003801b013a03b40048007000201d42c4806d0122008c67b92b51fcd008e0048007000201d40bb93b90041001e0738061025e008c26c865f005e001a011c023008a01840388141006e001c085812f0c3e010a022c061025e0024099801b0016008c003804527b60e0c0288023027d011609780090266001c015802f82160142016c5b3005d008e0228009005a01540118062805b02a40308071005604bc003815500c600b40244045802602ba011c0730041004e00483310036011400580ab0026008c034864102f601240008139040e005400d80470097021c90c8066808f01dc0a48e7e808b01a403180130002001c022802b004214ec09c81550122154a022c001003613bc011832b019200541038139154a173c02f80e9009201dc73f40438056196c09b80652589004e00991af00fa0622009c0230036004c371402f8216213a011c0690086006c011802f1ae2016404e812c805f010c00d804f0b7202341d980230012028400081770fe202f407d849500c600ac2db8037012233b48fd806c804700bc9468022805f010c004801b0b72030c025800100920e444ca8543008e0a848d8942b06be089a011c043003600242dc80c30096013c6b88b1903da06f40178043001216e4061804f0002011c011942a805f0c8c092802f0159008e1b6801b0b7229440008045015a002c01181451a7605fa025c01b0b7229440008067008b008407980750b120f748bc404180160102021c01b002604bc0108207027205dc00480ef000e0054021801f03fa020c7468077014a05942e085508087006c00982070272002400a802102ee07f41d990ef02ca058403b85c11d1a43dca1b8088803b037c901401b803600dc004806d1306413432580cb0e7602f200dc021014e0024000815f003a006c05e84290102001a00ec0af003a002402a806300da413432589830cb601ba00ec0a7015e010c826864b008a043c004805500da0004271801d09ea0262022c00900aa018c0878001000e01c4015804b0e0e085c0a84043815e029c004804300f60114099904d0c96015403184e300df468c0244045864e0322021d04d0c9601840218037001201b402580630cb632740e7808e8087010c000838d000d010e030802b209a026c02180d716da0114004806f0002001c826809281af192c004806f0cb61c2439e81cf06b20112016c1fb001200b2049c09b168a024c02140c98cce4ddc038402381b64f7401140bf816e008a016c02101ba00b2050c65f026602b4092402f805e0b8c8eb81e9141a2522028c1392379007602a806309c6192c08787e10e5e0004003813509e20074054802101d2135c9a7831307ae014204cc64b00c61a9c2f88163004101ee32580b309e6413404c800900da134c35385ef00f5026600484f100ea02ca038c061003a06aa012d0831d0a052c80e401d828213c40038061064e00942388071016e02fc00e86190046036c9ee917f034d007605b84f1064e4e4c00e8d85035101c605e802107ba1364003853b0c3e0c9c050921f05b61e143c98099047201c205fc00b007a036c8ce80c92785025e04b8a8e813f09dc34b405d864e472c0e391b280b704344a4405182b6039201dc03b1bdd006e02d801b0b76027a00dc0510036040c000888f022a0574103888f072604ec875405b8002014400d92e10206223c08a836c80a31084211929f0339006e08f84ef21ae00040348007002a006c32c832b00a2069c2388171287226440df80b480a313bc22f85352432140c0a9401ba1ae00048d78134802f02fc00180bf002e18e415a801b00a213cc4878605260a03c406b820903de016ca1c83970636048202dcdfd0d724c1c400403f9096049c01f4057929e254c477894a80a302fc00b8639056a002432893b508a250d402880db0e520102028c0bf002e18e415a8051158e281c4a44051817e005c31c82b50012162490c943509fe4c14487801b072e035c090401b817e005c31c82b50706006c02e805100b6015c56389b90012243c32893051a664ed422894350082) (ReplayFast.packedGroup 5 0x20c096804d08aa339493e821501320384008c6d7008e0094007400d80c6004400680fd08490046017800d85ee00c400680090b1234fc008801d002e42ec011801f029900c617b800d00121624008801d047a005c85d90b70966419a00ec00d001216240028605000e024c03f809d015203ec01c9170802300143028009000e0034008803500fe00e404e400d803a010400680ad188e0074020800501aa1c2a00ec047000a007406c80090a3d0076056800d0016105c06d400d815a002c002800d064e01840d580b7003a06a41a480c50182025a00dc005003601b4302400b8c16020c22380990016023c00492e10062014c003800f801e0042001ca55000500c630580990c0a0012017c0d10111009603c808c800b0024002401f88aa005c0b440118b1200d404980a922e245940518eee801f020404c92e1002e00d404d809c800b00140408099006d001600d803d000a009426a84710a460204970802f0b9200d400882f7081e1b5c02981af04c600c400f837d0cf219f405985810ab6003c4008dbb0b7e01ac53e8c0b007d00be29180a6804b00f400285232432005c05380118a46162473d90bb09f2008c03b8a7c800b00f402180a50a4600f40028d3f002201241ed8ac7016900460948044800b148c563852309e600f4052858909fe00cc196867b002200140d19439006a034c1ed86150ab6081c0178025004643d4745810521d1001629184f3007a006c052858909fe00cc22a844b02561f740d080048067015408d4005803602940088035007a148c2c484ff09e61354238808103520cb400389b902f2027c084802f068a001401285bf00ad004600d80a509e6148c01e858909aa197c23882f7260a1b5c019803108620df44c68045012a13fc2ad86fd0022019410f809f151a29f40a38c0b09f202ba022cac701d500f629188b90082011c01e804512f900f601e8d3f00960124033404580821b1401e8d3f0096002c05680ab0036148c0408455006a001c05c8799005e011204dc1150135022e07d806880cb022c03240b385d2019201fd2090bce0f7a002c03f000902be3f18036811b104c04640a5841e48640448087019a2122049c069014a024c43a400181660002001c00300e902a627b8036802300440c2408b85d205b2017c123005e022a03fc02f00fd029e017817c814b00bc49840a1805e2a5a04fc02f164d027601789ae800337f4000409b805e244a04cc2b50001024e0178970812300bc630408fa76a0002046d0170001020e3288000810318ec000407d8c72000203dc02f168901d601789dc80e700bc5a74071805e29a2037c02f169901b624f80008033))) (q (ReplayFast.packedGroup 4 0x27c2006c003001a008429d801308e20454007801500ee004456d8c6715b900460018015004214ec009847100164b841b68e7b02de072c0158c6713c5003e0018983022a008409d8c0e801b152c005825b057607ec103811500ba0212005c00b000e01ba005c00300e20064005807b0a9602841c682071079002e0048007000601bc0108071022a01ec1c68edb0f4e1dc4028800d002601cc048800a801b000c03d8471103e000403a84e526b601a2000c0ab0001002e001806f00e2045403d838d1db61e7c3af853b0c62022c2b8400589c610a40dc803a8007005c006807d0106001c00880b1000a000c006807d0132002c07e88810051001600680050016003c0b386d6801f003403e80990022020c00480070162001469980270082006c0074011801a01f400180070106002c22e9219140e050c02740038036003403e80830132114c0018011002e016c0048d33188e010200bc00d00fa026456340118036000c070805b008d000e043800d00fa006c041845508a600440a780350036003403e809900050046006807d0106115400b867b25b6006c10a809901a203843f28010802f003403e808308a6002c002801705ca041c0b54017801a01f404184530036005c0a780050cce046c006807d0016041c2ee882f02d5005e00d800d00fa) (q (ReplayFast.packedGroup 2 0x196c5be864b000900060018009001a003c5bb8ba9071a002c00a810100021dbc3c7805e8003000c0048b77103e486c000400b800600240078b77071a002c575805d022a016438680ba801f000c08a800d001e2874001801516e20e34080865b0b660462007c65b022a00b44e186310016045406740018002) (ReplayFast.packedGroup 1 0x30012001c0008a6d14ea29f432d8a6f03721db2000c0030002001c0048b6f1746)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34999 : (runProg 6 (evenMask 217) (s34999,get4 s34999 0) p34999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h76 h80 h84 h90 h91 h95 h100 h102 h104 h107 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34999 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3976 u76 76),(R Z7178 u28 28),(R u1 Z4 1)⟩,⟨Z897,Z4986,Z897,Z897⟩,⟨(R u7 Z1990 7),(R (R Z5672 u100 100) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),(R Z6704 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4260 u26 26) u90 90),(R Z7400 u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨Z1119,(R Z5107 u84 84),Z1119,Z1119⟩,⟨Z2250,(R Z5833 u117 117),Z2250,Z2250⟩,⟨Z3211,Z6795,Z3211,Z3211⟩⟩,⟨⟨Z387,(R Z4635 u117 117),(R Z7589 u28 28),Z387⟩,⟨(R u95 (R u91 Z1385 91) 95),(R (R Z5249 u100 100) u107 107),(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨Z2423,(R Z6111 u80 80),Z2423,Z2423⟩,⟨Z3498,(R Z6891 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z651,(R (R Z4842 u76 76) u100 100),Z651,Z651⟩,⟨(R u65 Z1704 65),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u116 116),(R Z6364 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3735,Z7037,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4026 u76 76),Z7211,(R u65 Z24 65)⟩,⟨(R Z966 u84 84),Z5020,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5691 u100 100),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6729 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4288 u26 26) u90 90),(R (R Z7449 u28 28) u80 80),(R u38 Z263 38)⟩,⟨(R u71 Z1161 71),(R (R Z5148 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5956,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3326,Z6817,Z3326,Z3326⟩⟩,⟨⟨Z453,(R (R (R Z4735 u26 26) u76 76) u90 90),Z7636,Z453⟩,⟨Z1498,Z5290,Z1498,Z1498⟩,⟨(R Z2453 u107 107),Z6192,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3531,Z6919,Z3531,Z3531⟩⟩,⟨⟨Z695,(R (R Z4875 u76 76) u107 107),Z695,Z695⟩,⟨Z1770,(R (R Z5406 u26 26) u90 90),Z1770,Z1770⟩,⟨Z2735,Z6420,Z2735,Z2735⟩,⟨Z3776,Z7062,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4087 u107 107),Z7265,(R u1 Z40 1)⟩,⟨Z1032,Z5041,Z1032,Z1032⟩,⟨Z2159,(R Z5764 u117 117),Z2159,Z2159⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6751,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4407 u117 117),Z7494,(R u7 Z314 7)⟩,⟨Z1199,(R Z5172 u84 84),Z1199,Z1199⟩,⟨Z2326,Z6000,Z2326,Z2326⟩,⟨Z3384,(R Z6841 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4763 u76 76) u84 84),(R (R Z7746 u28 28) u116 116),(R Z519 u27 27)⟩,⟨(R u95 Z1589 95),(R (R Z5339 u26 26) u90 90),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R u121 Z2541 121),Z6252,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3617,(R Z6942 u80 80),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z746 71),(R Z4908 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1827,(R Z5562 u117 117),Z1827,Z1827⟩,⟨Z2836,(R Z6486 u116 116),Z2836,Z2836⟩,⟨Z3825,Z7084,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4154 u84 84) u107 107),(R Z7300 u80 80),Z88⟩,⟨Z1082,(R Z5068 u84 84),Z1082,Z1082⟩,⟨Z2194,(R (R Z5798 u107 107) u117 117),Z2194,Z2194⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6772,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4567,(R Z7525 u28 28),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5201 u26 26) u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u62 Z2364 62),Z6052,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3441,Z6868,Z3441,Z3441⟩⟩,⟨⟨Z615,(R (R (R Z4792 u26 26) u76 76) u90 90),(R Z7813 u116 116),Z615⟩,⟨Z1643,(R (R (R Z5358 u26 26) u90 90) u100 100),Z1643,Z1643⟩,⟨Z2611,(R (R Z6312 u28 28) u80 80),Z2611,Z2611⟩,⟨Z3672,Z6978,Z3672,Z3672⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4942 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R Z5628 u117 117),Z1897,Z1897⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6568 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3873,(R Z7133 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3982 u76 76),(R Z7186 u116 116),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4992 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6713,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z4267 u26 26) u90 90) u100 100),(R Z7408 u80 80),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1125,(R Z5114 u84 84),Z1125,Z1125⟩,⟨Z2254,Z5842,Z2254,Z2254⟩,⟨(R (R Z3234 u31 31) u64 64),Z6802,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4648,(R Z7594 u28 28),(R u1 Z404 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5254 u100 100) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2429,Z6124,Z2429,Z2429⟩,⟨Z3505,Z6897,Z3505,Z3505⟩⟩,⟨⟨Z656,(R (R Z4847 u76 76) u100 100),Z656,Z656⟩,⟨(R u38 Z1724 38),(R (R Z5391 u26 26) u90 90),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2665,Z6376,Z2665,Z2665⟩,⟨Z3741,(R Z7043 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4046 u76 76),Z7220,(R u65 Z28 65)⟩,⟨Z976,(R Z5027 u107 107),Z976,Z976⟩,⟨(R u57 Z2086 57),(R Z5696 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨Z290,(R (R Z4296 u26 26) u90 90),(R Z7465 u80 80),Z290⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5155 u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5962,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3351,Z6822,Z3351,Z3351⟩⟩,⟨⟨Z473,(R Z4743 u76 76),(R (R Z7650 u28 28) u116 116),Z473⟩,⟨(R u126 Z1541 126),Z5301,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6204,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3547,Z6924,Z3547,Z3547⟩⟩,⟨⟨(R Z702 u80 80),(R Z4882 u76 76),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1788,(R (R Z5411 u26 26) u90 90),Z1788,Z1788⟩,⟨Z2744,Z6436,Z2744,Z2744⟩,⟨Z3783,(R Z7068 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,Z7274,(R u1 Z44 1)⟩,⟨Z1046,(R Z5052 u117 117),Z1046,Z1046⟩,⟨Z2164,Z5772,Z2164,Z2164⟩,⟨(R (R Z3093 u28 28) u64 64),Z6756,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4420,(R Z7502 u28 28),(R u71 Z318 71)⟩,⟨(R Z1207 u56 56),(R Z5178 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2342,Z6014,Z2342,Z2342⟩,⟨Z3390,(R (R Z6846 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z550,(R (R Z4772 u76 76) u100 100),(R Z7753 u28 28),Z550⟩,⟨(R u95 Z1594 95),(R (R Z5344 u26 26) u90 90),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R Z2556 u117 117),Z6264,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3642,Z6952,Z3642,Z3642⟩⟩,⟨⟨Z764,(R Z4913 u84 84),Z764,Z764⟩,⟨Z1834,(R Z5582 u117 117),Z1834,Z1834⟩,⟨Z2840,Z6508,Z2840,Z2840⟩,⟨Z3837,(R Z7097 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4182 u84 84),Z7308,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2208,(R Z5806 u107 107),Z2208,Z2208⟩,⟨(R u62 Z3181 62),(R Z6779 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4592 u107 107),Z7543,(R u7 Z335 7)⟩,⟨(R u91 Z1369 91),(R (R Z5206 u26 26) u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 Z2377 126),(R Z6064 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,Z6878,Z3451,Z3451⟩⟩,⟨⟨Z623,(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z7821 u116 116),Z623⟩,⟨(R u1 Z1666 1),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z6328 u80 80),Z2619,Z2619⟩,⟨Z3707,Z6988,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4946 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1921 u102 102) u117 117),Z5636,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u57 Z2935 57),(R Z6622 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3877,Z7148,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3995 u76 76),(R Z7195 u80 80),(R u1 Z16 1)⟩,⟨Z930,(R Z4997 u100 100),Z930,Z930⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5681 u100 100),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2959 121),Z6717,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4275 u26 26) u90 90),(R Z7416 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R (R Z5128 u84 84) u100 100),Z1129,Z1129⟩,⟨Z2258,Z5855,Z2258,Z2258⟩,⟨Z3318,Z6807,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),(R Z4679 u117 117),Z7614,(R u65 Z422 65)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5271,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2437,Z6148,Z2437,Z2437⟩,⟨Z3515,(R Z6902 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R Z675 u30 30),(R Z4863 u76 76),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1758,(R (R Z5396 u26 26) u90 90),Z1758,Z1758⟩,⟨Z2674,(R Z6394 u116 116),Z2674,Z2674⟩,⟨Z3756,Z7050,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4058 u26 26) u90 90),Z7241,(R u65 Z32 65)⟩,⟨Z983,Z5031,Z983,Z983⟩,⟨(R u121 Z2117 121),(R (R Z5703 u100 100) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z6741,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7471 u80 80),(R Z297 u102 102)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5160 u84 84) u107 107),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2304,(R Z5972 u80 80),Z2304,Z2304⟩,⟨Z3357,(R Z6827 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4750 u76 76),(R (R Z7695 u28 28) u116 116),(R (R Z489 u76 76) u90 90)⟩,⟨(R u95 (R u91 Z1580 91) 95),Z5312,(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨(R u104 Z2485 104),Z6220,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3591,(R Z6932 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z707 7),(R Z4887 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1814 u100 100),(R Z5522 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 Z2781 62),Z6446,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3800,(R (R Z7072 u28 28) u80 80),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R Z7288 u116 116),(R u65 Z65 65)⟩,⟨Z1070,(R Z5059 u84 84),Z1070,Z1070⟩,⟨Z2173,(R Z5785 u117 117),Z2173,Z2173⟩,⟨(R (R Z3118 u116 116) u128 128),Z6761,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4484 u100 100),(R Z7510 u116 116),(R u71 Z322 71)⟩,⟨Z1222,(R (R Z5188 u84 84) u117 117),Z1222,Z1222⟩,⟨Z2347,(R Z6024 u116 116),Z2347,Z2347⟩,⟨Z3422,Z6859,Z3422,Z3422⟩⟩,⟨⟨Z557,(R Z4778 u76 76),(R (R Z7764 u28 28) u116 116),Z557⟩,⟨(R u95 Z1603 95),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2582,(R Z6288 u116 116),Z2582,Z2582⟩,⟨Z3649,Z6960,Z3649,Z3649⟩⟩,⟨⟨Z775,(R Z4920 u84 84),Z775,Z775⟩,⟨Z1842,(R Z5593 u100 100),Z1842,Z1842⟩,⟨(R u120 Z2856 120),Z6532,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3859,Z7111,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4192 u26 26) u90 90),Z7337,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R (R (R Z5080 u26 26) u84 84) u90 90),Z1103,Z1103⟩,⟨Z2242,(R (R Z5812 u107 107) u117 117),Z2242,Z2242⟩,⟨(R u126 Z3198 126),(R Z6785 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4607 u107 107) u117 117),Z7561,(R u7 Z340 7)⟩,⟨(R u95 (R u91 Z1374 91) 95),(R Z5235 u100 100),(R u95 (R u91 Z1374 91) 95),(R u95 (R u91 Z1374 91) 95)⟩,⟨(R u126 Z2390 126),Z6076,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,(R Z6883 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z632,(R (R Z4829 u76 76) u107 107),(R Z7830 u116 116),Z632⟩,⟨(R u65 Z1689 65),(R (R Z5377 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R (R Z6344 u80 80) u116 116),Z2634,Z2634⟩,⟨Z3713,Z7009,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4951 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1931 38),(R (R Z5663 u100 100) u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2941 57),(R Z6646 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3881,(R Z7156 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4014 u76 76) u107 107),Z7203,(R u65 Z20 65)⟩,⟨(R Z942 u27 27),Z5014,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u71 Z2019 71),(R Z5686 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z6723,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4280 u26 26) u90 90) u107 107),(R Z7437 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5132 u84 84) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2262,Z5868,Z2262,Z2262⟩,⟨Z3322,Z6812,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z430 65),(R Z4716 u117 117),(R Z7630 u116 116),(R u65 Z430 65)⟩,⟨Z1481,(R Z5277 u107 107),Z1481,Z1481⟩,⟨(R Z2449 u107 107),(R Z6176 u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3522,(R Z6907 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z684,(R (R Z4869 u76 76) u107 107),Z684,Z684⟩,⟨(R Z1762 u100 100),(R (R Z5401 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2681,Z6404,Z2681,Z2681⟩,⟨Z3760,Z7056,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4076 u100 100),(R Z7251 u28 28),(R u1 Z36 1)⟩,⟨Z1023,Z5036,Z1023,Z1023⟩,⟨(R Z2131 u107 107),(R (R Z5757 u107 107) u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3046 121),(R Z6746 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4312 u26 26) u90 90),(R (R Z7484 u80 80) u116 116),(R u7 Z305 7)⟩,⟨Z1187,(R Z5167 u84 84),Z1187,Z1187⟩,⟨Z2319,Z5988,Z2319,Z2319⟩,⟨Z3375,Z6836,Z3375,Z3375⟩⟩,⟨⟨Z493,(R (R (R Z4756 u76 76) u84 84) u100 100),(R Z7732 u116 116),Z493⟩,⟨(R u95 (R u91 Z1584 91) 95),(R (R Z5333 u26 26) u90 90),(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨(R u57 Z2509 57),(R Z6236 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R (R Z6936 u28 28) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4900 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,(R Z5526 u100 100),Z1820,Z1820⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6464,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3806,(R Z7078 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4123 u84 84),(R Z7295 u80 80),(R u65 Z69 65)⟩,⟨(R Z1075 u117 117),(R (R Z5064 u84 84) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2183,(R (R Z5792 u107 107) u117 117),Z2183,Z2183⟩,⟨Z3124,Z6766,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z327 71),(R Z4510 u100 100),Z7518,(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5196 u26 26) u90 90) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6036,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3428,Z6863,Z3428,Z3428⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),Z7799,(R Z572 u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2605,(R Z6304 u80 80),Z2605,Z2605⟩,⟨Z3658,(R Z6969 u116 116),Z3658,Z3658⟩⟩,⟨⟨Z782,Z4929,Z782,Z782⟩,⟨(R u38 Z1873 38),(R Z5613 u117 117),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 Z2860 120),(R Z6556 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3863,Z7125,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z162,Z4232,(R (R Z7360 u28 28) u116 116),Z162⟩,⟨Z1113,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z1113,Z1113⟩,⟨Z2246,Z5822,Z2246,Z2246⟩,⟨(R u126 Z3207 126),(R Z6790 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4623,(R Z7568 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u95 (R u91 Z1378 91) 95),Z5242,(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z2404,Z6092,Z2404,Z2404⟩,⟨Z3472,Z6887,Z3472,Z3472⟩⟩,⟨⟨Z646,(R Z4837 u76 76),(R Z7840 u116 116),Z646⟩,⟨(R u65 Z1698 65),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z6354,Z2657,Z2657⟩,⟨Z3725,(R Z7025 u116 116),Z3725,Z3725⟩⟩,⟨⟨Z864,Z4981,Z864,Z864⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5667 u100 100),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u57 Z2947 57),Z6664,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3885,(R Z7168 u116 116),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3978 u76 76) u84 84),Z7181,(R u1 Z5 1)⟩,⟨Z909,(R Z4987 u117 117),Z909,Z909⟩,⟨(R u7 Z1992 7),(R (R Z5673 u100 100) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z6708,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4263 u26 26) u90 90),(R Z7403 u80 80),(R (R Z189 u76 76) u100 100)⟩,⟨Z1121,(R Z5110 u84 84),Z1121,Z1121⟩,⟨Z2251,(R Z5834 u117 117),Z2251,Z2251⟩,⟨Z3228,(R Z6796 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u1 Z389 1),(R Z4636 u117 117),(R Z7590 u28 28),(R u1 Z389 1)⟩,⟨(R u95 (R u91 Z1386 91) 95),(R Z5250 u100 100),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2425,(R Z6112 u80 80),Z2425,Z2425⟩,⟨Z3500,Z6893,Z3500,Z3500⟩⟩,⟨⟨Z652,(R (R Z4843 u76 76) u100 100),Z652,Z652⟩,⟨Z1712,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1712,Z1712⟩,⟨(R Z2662 u116 116),Z6370,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3737,(R Z7038 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4030 u76 76),(R Z7213 u116 116),(R u65 Z25 65)⟩,⟨Z971,(R Z5021 u107 107),Z971,Z971⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5692 u100 100),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6731,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4291 u26 26) u90 90),(R (R Z7450 u28 28) u80 80),(R u38 Z267 38)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5150 u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5957,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3333,Z6818,Z3333,Z3333⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4739 u76 76) u100 100),Z7639,(R Z461 u26 26)⟩,⟨(R u126 Z1530 126),(R Z5294 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,(R Z6194 u28 28),Z2454,Z2454⟩,⟨Z3534,Z6920,Z3534,Z3534⟩⟩,⟨⟨(R Z699 u80 80),(R Z4876 u76 76),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1771,(R (R Z5407 u26 26) u90 90),Z1771,Z1771⟩,⟨Z2740,Z6422,Z2740,Z2740⟩,⟨Z3778,Z7064,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4088 u107 107),Z7269,(R u1 Z41 1)⟩,⟨Z1038,(R Z5043 u117 117),Z1038,Z1038⟩,⟨Z2161,Z5766,Z2161,Z2161⟩,⟨Z3071,Z6752,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z315 7),(R Z4408 u117 117),Z7495,(R u7 Z315 7)⟩,⟨Z1203,(R Z5173 u84 84),Z1203,Z1203⟩,⟨Z2330,Z6002,Z2330,Z2330⟩,⟨Z3385,(R Z6842 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z7748 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R u95 (R u91 Z1590 91) 95),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨(R u121 Z2542 121),(R Z6254 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,(R Z6943 u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4909 u84 84) u100 100),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1828,Z5565,Z1828,Z1828⟩,⟨Z2837,(R Z6488 u116 116),Z2837,Z2837⟩,⟨Z3830,Z7088,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4163 u84 84),(R Z7301 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1086,(R (R Z5069 u84 84) u117 117),Z1086,Z1086⟩,⟨Z2196,(R Z5800 u107 107),Z2196,Z2196⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6775,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4575 u117 117),(R (R Z7529 u28 28) u116 116),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R (R Z5202 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6056,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3443,Z6870,Z3443,Z3443⟩⟩,⟨⟨Z618,(R (R (R Z4793 u26 26) u76 76) u90 90),Z7814,Z618⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R (R (R Z5359 u26 26) u90 90) u100 100) u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2612 u116 116),(R Z6322 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3674,(R Z6980 u116 116),Z3674,Z3674⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1908,Z5630,Z1908,Z1908⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6602,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z3874,(R Z7134 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3983 u76 76),(R Z7188 u80 80),(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R (R Z4993 u100 100) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1997 7),(R (R Z5678 u100 100) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6714,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z4268 u26 26) u90 90) u100 100),(R (R Z7409 u80 80) u116 116),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1126,(R (R Z5115 u84 84) u100 100),Z1126,Z1126⟩,⟨Z2255,Z5846,Z2255,Z2255⟩,⟨(R (R Z3235 u31 31) u64 64),Z6803,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4651,(R (R Z7595 u28 28) u116 116),(R u65 Z415 65)⟩,⟨Z1447,(R Z5256 u100 100),Z1447,Z1447⟩,⟨Z2430,Z6128,Z2430,Z2430⟩,⟨Z3506,Z6898,Z3506,Z3506⟩⟩,⟨⟨Z657,(R (R Z4848 u76 76) u100 100),Z657,Z657⟩,⟨Z1726,(R (R Z5392 u26 26) u90 90),Z1726,Z1726⟩,⟨Z2668,Z6378,Z2668,Z2668⟩,⟨Z3750,Z7046,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4048 u76 76),(R Z7225 u116 116),(R u65 Z29 65)⟩,⟨Z977,(R Z5028 u107 107),Z977,Z977⟩,⟨(R u57 Z2089 57),(R (R Z5698 u100 100) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),Z6737,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z294,(R (R (R Z4297 u26 26) u90 90) u117 117),(R (R Z7466 u80 80) u116 116),Z294⟩,⟨(R u71 Z1171 71),(R Z5156 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5964,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3352,Z6823,Z3352,Z3352⟩⟩,⟨⟨Z484,(R Z4746 u76 76),(R Z7665 u116 116),Z484⟩,⟨(R u126 Z1542 126),Z5305,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2477 u64 64),Z6206,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3548,Z6925,Z3548,Z3548⟩⟩,⟨⟨Z703,(R Z4883 u76 76),Z703,Z703⟩,⟨Z1790,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1790,Z1790⟩,⟨Z2772,Z6440,Z2772,Z2772⟩,⟨Z3784,(R Z7069 u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4104,Z7275,(R u65 Z62 65)⟩,⟨Z1047,(R Z5053 u117 117),Z1047,Z1047⟩,⟨Z2166,Z5773,Z2166,Z2166⟩,⟨(R (R Z3094 u28 28) u64 64),Z6757,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4436 u107 107),Z7505,(R u71 Z319 71)⟩,⟨Z1210,(R Z5181 u84 84),Z1210,Z1210⟩,⟨Z2344,Z6016,Z2344,Z2344⟩,⟨Z3412,(R Z6847 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z551,(R (R Z4775 u76 76) u107 107),(R Z7755 u28 28),Z551⟩,⟨(R u95 Z1595 95),(R (R Z5345 u26 26) u90 90),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2560,Z6268,Z2560,Z2560⟩,⟨Z3644,Z6953,Z3644,Z3644⟩⟩,⟨⟨Z770,(R Z4914 u84 84),Z770,Z770⟩,⟨Z1838,Z5586,Z1838,Z1838⟩,⟨(R Z2846 u56 56),Z6512,(R Z2846 u56 56),(R Z2846 u56 56)⟩,⟨Z3839,Z7101,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4184 u84 84),Z7309,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2209,(R (R Z5807 u107 107) u117 117),Z2209,Z2209⟩,⟨(R u62 Z3191 62),(R Z6780 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4600 u107 107),(R Z7544 u116 116),(R u7 Z336 7)⟩,⟨(R u91 Z1370 91),(R (R Z5207 u26 26) u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u126 Z2380 126),Z6070,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3452,(R Z6879 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z626,(R (R (R Z4798 u26 26) u76 76) u90 90),Z7827,Z626⟩,⟨(R u1 Z1672 1),(R (R Z5374 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,(R Z6336 u80 80),Z2620,Z2620⟩,⟨Z3708,(R Z6990 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4947 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1922 u102 102) u117 117),Z5637,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2938 57),Z6632,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3878,Z7152,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4002 u76 76) u100 100),(R Z7198 u80 80),(R u1 Z17 1)⟩,⟨(R Z938 u27 27),(R Z5000 u100 100),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5682 u100 100),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2960 121),Z6718,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4276 u26 26) u90 90),(R Z7420 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2259,(R Z5858 u117 117),Z2259,Z2259⟩,⟨Z3319,(R Z6808 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),Z4688,Z7615,(R u65 Z424 65)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5273 u117 117),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2441,Z6160,Z2441,Z2441⟩,⟨Z3517,Z6903,Z3517,Z3517⟩⟩,⟨⟨(R Z676 u30 30),(R Z4866 u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5397 u26 26) u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2675,(R Z6396 u116 116),Z2675,Z2675⟩,⟨Z3757,(R Z7051 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4059 u26 26) u90 90),Z7244,(R u65 Z33 65)⟩,⟨Z986,(R Z5032 u117 117),Z986,Z986⟩,⟨(R u121 Z2119 121),(R (R Z5704 u100 100) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),Z6742,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4307 u26 26) u90 90),(R (R Z7472 u80 80) u116 116),(R Z298 u102 102)⟩,⟨Z1182,(R (R Z5163 u84 84) u107 107),Z1182,Z1182⟩,⟨Z2310,Z5976,Z2310,Z2310⟩,⟨Z3359,(R Z6829 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4751 u76 76) u84 84),Z7714,(R (R Z490 u76 76) u90 90)⟩,⟨(R u95 Z1581 95),(R (R (R Z5328 u26 26) u90 90) u100 100),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u104 Z2491 104),Z6224,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3594,(R Z6933 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z710 7),(R Z4888 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5523 u100 100) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6448,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3801,(R Z7074 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4120,(R Z7290 u116 116),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),(R Z5060 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2175,Z5788,Z2175,Z2175⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6762 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4492 u100 100),(R Z7512 u28 28),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),(R (R Z5189 u84 84) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2348,Z6028,Z2348,Z2348⟩,⟨Z3424,Z6860,Z3424,Z3424⟩⟩,⟨⟨Z559,(R Z4783 u76 76),(R (R Z7766 u28 28) u116 116),Z559⟩,⟨Z1606,(R (R Z5350 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2585,Z6292,Z2585,Z2585⟩,⟨Z3651,(R Z6961 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z777,(R (R Z4921 u26 26) u90 90),Z777,Z777⟩,⟨(R Z1843 u40 40),(R (R Z5594 u100 100) u117 117),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u120 Z2857 120),(R Z6542 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3860,Z7114,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z141,(R Z4218 u107 107),Z7346,Z141⟩,⟨Z1105,(R (R (R Z5081 u26 26) u84 84) u90 90),Z1105,Z1105⟩,⟨Z2243,(R Z5816 u107 107),Z2243,Z2243⟩,⟨(R u126 Z3199 126),(R Z6786 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4608 u107 107) u117 117),(R Z7562 u116 116),(R u7 Z342 7)⟩,⟨(R u91 Z1375 91),(R Z5238 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2393 126),Z6080,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,Z6884,Z3469,Z3469⟩⟩,⟨⟨Z635,(R Z4833 u76 76),Z7831,Z635⟩,⟨(R u65 Z1692 65),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z6348 u80 80),Z2635,Z2635⟩,⟨Z3715,(R Z7014 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z853 65),Z4971,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1933 38),(R Z5664 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u57 Z2942 57),Z6650,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3882,Z7159,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4015 u76 76) u107 107),Z7204,(R u65 Z21 65)⟩,⟨(R Z943 u27 27),Z5015,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2021 71),(R Z5687 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2964 121),Z6724,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4283 u26 26) u90 90),(R (R Z7442 u80 80) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5133 u84 84) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2264,(R Z5871 u117 117),Z2264,Z2264⟩,⟨Z3323,Z6814,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z431 65),(R Z4719 u117 117),Z7631,(R u65 Z431 65)⟩,⟨(R u95 Z1484 95),(R Z5283 u107 107),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R Z2450 u107 107),Z6180,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3524,Z6910,Z3524,Z3524⟩⟩,⟨⟨Z685,(R (R Z4871 u76 76) u107 107),Z685,Z685⟩,⟨(R Z1763 u102 102),(R (R Z5402 u26 26) u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2682,Z6408,Z2682,Z2682⟩,⟨Z3762,(R Z7058 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4083,(R Z7253 u28 28),(R u1 Z37 1)⟩,⟨Z1024,Z5037,Z1024,Z1024⟩,⟨Z2136,(R Z5759 u107 107),Z2136,Z2136⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6748,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4383,(R (R Z7486 u80 80) u116 116),(R u7 Z306 7)⟩,⟨Z1193,(R (R Z5168 u84 84) u117 117),Z1193,Z1193⟩,⟨Z2320,(R Z5990 u28 28),Z2320,Z2320⟩,⟨Z3376,(R Z6837 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z7741 u28 28),(R Z514 u27 27)⟩,⟨(R u95 (R u91 Z1585 91) 95),(R (R Z5334 u26 26) u90 90),(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨(R u57 Z2512 57),Z6240,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R Z6938 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z723 7),(R Z4903 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,(R Z5527 u100 100),Z1821,Z1821⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6468,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3808,(R (R Z7080 u80 80) u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4124 u84 84),(R Z7296 u80 80),(R u65 Z70 65)⟩,⟨Z1076,(R Z5065 u84 84),Z1076,Z1076⟩,⟨Z2185,(R Z5794 u107 107),Z2185,Z2185⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6767,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4554 u107 107),(R Z7520 u116 116),(R u71 Z328 71)⟩,⟨Z1235,(R (R Z5198 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u62 Z2358 62),Z6040,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3430,Z6865,Z3430,Z3430⟩⟩,⟨⟨Z599,(R (R (R Z4789 u26 26) u76 76) u90 90),(R Z7801 u116 116),Z599⟩,⟨(R u95 Z1633 95),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R Z2607 u116 116),(R Z6308 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3661,(R Z6972 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z783,(R (R Z4938 u26 26) u90 90),Z783,Z783⟩,⟨(R u38 Z1876 38),Z5615,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R Z2877 u117 117),(R Z6560 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3864,(R Z7126 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z163,Z4248,Z7384,Z163⟩,⟨Z1114,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1114,Z1114⟩,⟨Z2247,(R Z5824 u117 117),Z2247,Z2247⟩,⟨(R u126 Z3208 126),(R (R Z6791 u80 80) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4624,(R Z7578 u28 28),(R u71 Z366 71)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z5243 u117 117),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2407,Z6100,Z2407,Z2407⟩,⟨Z3473,Z6888,Z3473,Z3473⟩⟩,⟨⟨Z647,(R (R Z4839 u76 76) u100 100),(R Z7849 u116 116),Z647⟩,⟨(R u65 Z1700 65),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6356,Z2658,Z2658⟩,⟨Z3727,Z7026,Z3727,Z3727⟩⟩,⟨⟨Z877,(R Z4982 u107 107),Z877,Z877⟩,⟨(R u38 Z1949 38),(R (R Z5668 u100 100) u117 117),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z2948 57),(R Z6668 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3886,Z7169,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3979 u76 76) u84 84),Z7182,(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4989,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z5674 u100 100) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),(R Z6710 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4264 u26 26) u90 90),(R Z7404 u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨Z1123,(R (R Z5111 u84 84) u117 117),Z1123,Z1123⟩,⟨Z2252,Z5837,Z2252,Z2252⟩,⟨(R Z3232 u64 64),Z6798,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4644,(R Z7591 u28 28),(R u1 Z392 1)⟩,⟨(R u91 Z1391 91),(R Z5251 u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2426,Z6116,Z2426,Z2426⟩,⟨Z3501,Z6894,Z3501,Z3501⟩⟩,⟨⟨Z653,(R (R Z4844 u76 76) u100 100),Z653,Z653⟩,⟨(R u38 Z1713 38),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R Z2663 u116 116),Z6372,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3738,Z7040,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4042 u76 76),Z7216,(R u65 Z26 65)⟩,⟨Z973,(R Z5022 u107 107),Z973,Z973⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5693 u100 100),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6732,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z268,(R (R Z4292 u26 26) u90 90),(R (R (R Z7451 u28 28) u80 80) u116 116),Z268⟩,⟨(R u71 Z1165 71),(R Z5151 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5958,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3337,(R Z6819 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z462,(R Z4741 u76 76),(R Z7641 u116 116),Z462⟩,⟨(R u126 Z1535 126),Z5297,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2458,(R Z6196 u28 28),Z2458,Z2458⟩,⟨Z3545,Z6921,Z3545,Z3545⟩⟩,⟨⟨(R Z700 u80 80),(R Z4878 u76 76),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1773,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1773,Z1773⟩,⟨Z2741,Z6424,Z2741,Z2741⟩,⟨Z3780,Z7065,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4092,(R Z7270 u116 116),(R u1 Z42 1)⟩,⟨Z1041,Z5046,Z1041,Z1041⟩,⟨Z2162,Z5769,Z2162,Z2162⟩,⟨Z3079,Z6753,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z316 7),Z4416,(R Z7499 u116 116),(R u7 Z316 7)⟩,⟨(R Z1205 u56 56),(R Z5176 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2334,Z6004,Z2334,Z2334⟩,⟨Z3386,(R Z6844 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z547,(R (R (R Z4768 u26 26) u76 76) u90 90),(R Z7750 u28 28),Z547⟩,⟨(R u95 (R u91 Z1591 91) 95),(R (R Z5342 u26 26) u90 90),(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨(R u121 Z2547 121),(R Z6256 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R (R Z6944 u80 80) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z749 71),(R Z4911 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1832,(R Z5573 u117 117),Z1832,Z1832⟩,⟨Z2838,Z6492,Z2838,Z2838⟩,⟨Z3833,Z7091,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4170 u84 84),(R Z7303 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5071 u84 84),Z1088,Z1088⟩,⟨Z2198,(R Z5801 u107 107),Z2198,Z2198⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6776,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4587,(R Z7530 u28 28),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),(R (R Z5203 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2367 62),Z6060,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3445,Z6871,Z3445,Z3445⟩⟩,⟨⟨Z620,(R (R (R Z4794 u26 26) u76 76) u90 90),(R Z7815 u116 116),Z620⟩,⟨Z1659,(R (R (R Z5361 u26 26) u90 90) u100 100),Z1659,Z1659⟩,⟨Z2613,(R Z6324 u80 80),Z2613,Z2613⟩,⟨Z3675,(R Z6982 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4944 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1919 u102 102),Z5633,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6614,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3875,(R (R Z7135 u28 28) u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z7191 u80 80),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4994 u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5679 u100 100) u107 107),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2957 121),Z6715,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z194,(R (R Z4273 u26 26) u90 90),(R Z7412 u80 80),Z194⟩,⟨Z1127,(R Z5120 u84 84),Z1127,Z1127⟩,⟨Z2256,(R Z5849 u117 117),Z2256,Z2256⟩,⟨(R u95 Z3257 95),(R Z6804 u116 116),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4659 u117 117),(R Z7596 u28 28),(R u65 Z418 65)⟩,⟨Z1464,(R Z5257 u100 100),Z1464,Z1464⟩,⟨Z2431,(R Z6130 u28 28),Z2431,Z2431⟩,⟨Z3509,(R Z6899 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z663,(R (R Z4859 u76 76) u107 107),Z663,Z663⟩,⟨(R u38 Z1729 38),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2669,Z6380,Z2669,Z2669⟩,⟨Z3753,Z7047,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4050 u84 84),Z7227,(R u65 Z30 65)⟩,⟨Z980,Z5029,Z980,Z980⟩,⟨(R u57 Z2095 57),(R Z5700 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z6738 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z7468 u80 80),(R Z295 u102 102)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5158 u84 84) u107 107),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2295,Z5968,Z2295,Z2295⟩,⟨Z3353,Z6825,Z3353,Z3353⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4747 u76 76) u117 117),(R Z7671 u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R Z5308 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6208,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3550,Z6926,Z3550,Z3550⟩⟩,⟨⟨(R Z704 u80 80),(R Z4884 u76 76),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1791,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1791,Z1791⟩,⟨(R u62 Z2777 62),(R Z6442 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3787,(R Z7070 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4107 u117 117),(R Z7276 u116 116),(R u65 Z63 65)⟩,⟨Z1049,Z5056,Z1049,Z1049⟩,⟨Z2167,Z5777,Z2167,Z2167⟩,⟨(R (R Z3097 u28 28) u64 64),Z6758,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4476 u100 100),Z7506,(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),(R Z5185 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2345,Z6020,Z2345,Z2345⟩,⟨Z3413,Z6856,Z3413,Z3413⟩⟩,⟨⟨Z553,(R Z4776 u76 76),(R (R Z7757 u28 28) u116 116),Z553⟩,⟨(R u95 (R u91 Z1597 91) 95),(R (R Z5346 u26 26) u90 90),(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨Z2576,Z6272,Z2576,Z2576⟩,⟨Z3645,Z6955,Z3645,Z3645⟩⟩,⟨⟨Z771,(R Z4916 u84 84),Z771,Z771⟩,⟨(R Z1839 u40 40),(R Z5591 u100 100),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2848 u56 56),Z6524,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3854,(R Z7105 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4188 u84 84),(R Z7322 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2210,(R Z5809 u107 107),Z2210,Z2210⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6782 u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4602 u107 107),Z7548,(R u7 Z337 7)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R Z5223 u100 100),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨(R u126 Z2384 126),Z6073,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3455,Z6880,Z3455,Z3455⟩⟩,⟨⟨Z629,(R (R Z4814 u76 76) u100 100),(R Z7828 u116 116),Z629⟩,⟨(R u1 Z1677 1),(R (R Z5375 u26 26) u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2623,(R Z6337 u80 80),Z2623,Z2623⟩,⟨Z3710,(R Z6997 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u117 117),(R Z5648 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2939 57),Z6638,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3879,Z7154,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4010 u76 76),(R (R Z7200 u80 80) u116 116),(R u1 Z18 1)⟩,⟨Z940,(R Z5001 u100 100),Z940,Z940⟩,⟨(R u71 Z2016 71),(R (R Z5683 u100 100) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),Z6719,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4278 u26 26) u90 90) u107 107),(R (R Z7421 u80 80) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5130 u84 84) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2260,(R Z5859 u117 117),Z2260,Z2260⟩,⟨Z3320,Z6810,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z427 65),Z4691,(R Z7616 u116 116),(R u65 Z427 65)⟩,⟨(R Z1472 u30 30),Z5275,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2443,Z6168,Z2443,Z2443⟩,⟨Z3519,Z6905,Z3519,Z3519⟩⟩,⟨⟨(R Z677 u30 30),(R Z4867 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5398 u26 26) u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2676,Z6398,Z2676,Z2676⟩,⟨Z3758,Z7054,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4060 u26 26) u90 90),(R Z7246 u116 116),(R u65 Z34 65)⟩,⟨Z989,Z5034,Z989,Z989⟩,⟨(R u121 Z2126 121),(R Z5707 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),Z6744,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4308 u26 26) u90 90),(R Z7476 u80 80),(R u7 Z303 7)⟩,⟨Z1183,(R (R Z5164 u84 84) u107 107),Z1183,Z1183⟩,⟨Z2316,Z5980,Z2316,Z2316⟩,⟨Z3372,Z6832,Z3372,Z3372⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R Z7716 u116 116),(R Z491 u90 90)⟩,⟨(R u95 Z1582 95),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6228 u116 116),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3595,(R Z6934 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4894 u76 76) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5524 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u62 Z2790 62),Z6452,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3803,(R Z7075 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4121 u84 84),(R Z7293 u80 80),(R u65 Z67 65)⟩,⟨(R Z1073 u117 117),(R (R Z5061 u84 84) u100 100),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2177,(R Z5790 u107 107),Z2177,Z2177⟩,⟨(R Z3120 u128 128),Z6763,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4506 u100 100),Z7515,(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R Z5192 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2351 62),Z6030,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,(R Z6861 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z561,(R (R (R Z4785 u26 26) u76 76) u90 90),(R (R Z7768 u28 28) u116 116),Z561⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5351 u26 26) u90 90),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2586,(R Z6296 u80 80),Z2586,Z2586⟩,⟨Z3652,Z6964,Z3652,Z3652⟩⟩,⟨⟨Z779,Z4927,Z779,Z779⟩,⟨(R Z1844 u40 40),(R Z5596 u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u120 Z2858 120),(R Z6544 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3861,Z7121,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z152,Z4224,(R Z7355 u28 28),Z152⟩,⟨Z1108,(R (R (R Z5082 u26 26) u84 84) u90 90),Z1108,Z1108⟩,⟨Z2244,(R Z5819 u117 117),Z2244,Z2244⟩,⟨(R u126 Z3204 126),(R Z6787 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4614 u107 107),(R Z7564 u116 116),(R u71 Z361 71)⟩,⟨(R u91 Z1376 91),Z5239,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2401,Z6087,Z2401,Z2401⟩,⟨Z3470,Z6885,Z3470,Z3470⟩⟩,⟨⟨Z641,(R (R Z4834 u76 76) u117 117),(R Z7832 u116 116),Z641⟩,⟨(R u65 Z1694 65),(R (R Z5380 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z6350,Z2652,Z2652⟩,⟨Z3716,Z7016,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z854 65),Z4972,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1934 38),(R Z5665 u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u57 Z2943 57),Z6652,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3883,Z7160,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4016 u76 76) u107 107),Z7207,(R u65 Z22 65)⟩,⟨(R u91 Z958 91),(R Z5017 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u71 Z2022 71),(R Z5688 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6725,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4284 u26 26) u90 90),(R (R Z7446 u28 28) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2267,Z5886,Z2267,Z2267⟩,⟨Z3324,Z6815,Z3324,Z3324⟩⟩,⟨⟨Z436,(R (R Z4733 u76 76) u84 84),(R Z7632 u116 116),Z436⟩,⟨(R u95 Z1485 95),Z5287,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2451,Z6184,Z2451,Z2451⟩,⟨Z3525,(R Z6915 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z686,(R (R (R Z4872 u76 76) u107 107) u117 117),Z686,Z686⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5403 u26 26) u90 90),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2686,(R Z6410 u28 28),Z2686,Z2686⟩,⟨Z3763,Z7060,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R Z7254 u28 28),(R u1 Z38 1)⟩,⟨Z1025,(R Z5038 u117 117),Z1025,Z1025⟩,⟨Z2151,Z5761,Z2151,Z2151⟩,⟨(R u121 Z3055 121),(R Z6749 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4391,Z7490,(R u7 Z308 7)⟩,⟨Z1194,(R Z5170 u84 84),Z1194,Z1194⟩,⟨Z2323,(R Z5992 u28 28),Z2323,Z2323⟩,⟨Z3378,Z6838,Z3378,Z3378⟩⟩,⟨⟨Z515,(R (R Z4760 u76 76) u84 84),(R Z7742 u28 28),Z515⟩,⟨(R u95 (R u91 Z1586 91) 95),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨(R u57 Z2518 57),Z6244,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,(R Z6939 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z742 71),(R Z4904 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R Z5530 u100 100),Z1822,Z1822⟩,⟨(R u126 Z2816 126),Z6472,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3823,Z7082,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R Z7297 u28 28) u80 80),(R u65 Z71 65)⟩,⟨Z1077,(R Z5066 u84 84),Z1077,Z1077⟩,⟨Z2187,(R Z5795 u107 107),Z2187,Z2187⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6768,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4555 u107 107),Z7521,(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u62 Z2360 62),(R Z6041 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3434,Z6866,Z3434,Z3434⟩⟩,⟨⟨Z605,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R Z7806 u116 116),Z605⟩,⟨(R u95 Z1634 95),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R Z2608 u116 116),(R (R Z6310 u28 28) u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3663,Z6975,Z3663,Z3663⟩⟩,⟨⟨Z784,(R (R Z4939 u26 26) u90 90),Z784,Z784⟩,⟨(R u38 Z1879 38),(R Z5624 u107 107),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u120 (R u104 Z2907 104) 120),(R (R Z6562 u28 28) u116 116),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨Z3866,(R Z7130 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z164,Z4252,(R Z7393 u116 116),Z164⟩,⟨Z1116,(R (R (R Z5087 u26 26) u84 84) u90 90),Z1116,Z1116⟩,⟨Z2248,(R Z5828 u117 117),Z2248,Z2248⟩,⟨(R u126 Z3209 126),Z6793,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4627,Z7581,(R u104 (R u71 Z367 71) 104)⟩,⟨(R u91 Z1381 91),Z5246,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2413,Z6104,Z2413,Z2413⟩,⟨Z3489,Z6889,Z3489,Z3489⟩⟩,⟨⟨Z649,(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z7851 u116 116),Z649⟩,⟨(R u65 Z1701 65),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,Z6360,Z2659,Z2659⟩,⟨Z3729,Z7031,Z3729,Z3729⟩⟩,⟨⟨(R Z885 u26 26),Z4983,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5670 u100 100),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u121 Z2949 121),Z6672,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z3895 u76 76),(R Z7170 u116 116),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3980 u76 76) u84 84),Z7184,(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4990,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R (R Z5675 u100 100) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R Z6712 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z4266 u26 26) u90 90) u100 100),(R Z7405 u80 80),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1124,(R Z5113 u84 84),Z1124,Z1124⟩,⟨Z2253,(R Z5839 u117 117),Z2253,Z2253⟩,⟨(R (R Z3233 u31 31) u64 64),Z6799,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4647,(R Z7593 u28 28),(R u1 Z398 1)⟩,⟨(R u91 Z1427 91),(R Z5253 u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2427,Z6120,Z2427,Z2427⟩,⟨Z3503,Z6895,Z3503,Z3503⟩⟩,⟨⟨Z654,(R (R (R Z4845 u76 76) u100 100) u117 117),Z654,Z654⟩,⟨(R u38 Z1723 38),(R (R Z5390 u26 26) u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2664 u116 116),Z6374,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3739,Z7042,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4044 u76 76),(R Z7217 u28 28),(R u65 Z27 65)⟩,⟨Z974,(R Z5023 u107 107),Z974,Z974⟩,⟨Z2083,(R (R Z5694 u100 100) u117 117),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6733 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z287,(R (R Z4295 u26 26) u90 90),(R Z7461 u80 80),Z287⟩,⟨(R u71 Z1167 71),(R Z5152 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5960,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3341,Z6821,Z3341,Z3341⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4742 u76 76) u107 107),(R Z7646 u28 28),(R Z466 u26 26)⟩,⟨(R u126 Z1536 126),(R Z5299 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2461,Z6202,Z2461,Z2461⟩,⟨Z3546,(R Z6922 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z701 u80 80),(R Z4881 u76 76),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1787,(R (R Z5410 u26 26) u90 90),Z1787,Z1787⟩,⟨Z2743,Z6428,Z2743,Z2743⟩,⟨Z3782,(R Z7066 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4099,Z7272,(R u1 Z43 1)⟩,⟨Z1044,Z5050,Z1044,Z1044⟩,⟨Z2163,(R Z5770 u117 117),Z2163,Z2163⟩,⟨(R Z3092 u64 64),(R Z6754 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4419,Z7500,(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),(R Z5177 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2336,Z6008,Z2336,Z2336⟩,⟨Z3388,(R Z6845 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z548,(R Z4770 u76 76),(R (R Z7752 u28 28) u116 116),Z548⟩,⟨(R u95 (R u91 Z1592 91) 95),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨(R u121 Z2548 121),Z6262,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z6949 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4912 u84 84) u107 107),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1833,Z5580,Z1833,Z1833⟩,⟨Z2839,(R Z6496 u28 28),Z2839,Z2839⟩,⟨Z3835,Z7096,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4171 u84 84),(R (R Z7305 u80 80) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5072 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2207,(R (R Z5803 u107 107) u117 117),Z2207,Z2207⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6777 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z334,(R Z4590 u107 107),Z7539,Z334⟩,⟨(R u95 (R u91 Z1368 91) 95),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6062 u28 28),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3447,(R Z6872 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z621,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R Z7817 u116 116),Z621⟩,⟨(R u1 Z1663 1),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2618,(R Z6325 u80 80),Z2618,Z2618⟩,⟨Z3677,Z6985,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4945 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5634 u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2933 57),Z6620,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3876,Z7145,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R Z7192 u28 28) u80 80),(R u1 Z15 1)⟩,⟨Z917,(R Z4995 u100 100),Z917,Z917⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5680 u100 100),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2958 121),(R Z6716 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4274 u26 26) u90 90),(R (R Z7413 u28 28) u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,(R Z5121 u84 84),Z1128,Z1128⟩,⟨Z2257,Z5852,Z2257,Z2257⟩,⟨(R Z3258 u128 128),Z6805,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4672,Z7605,(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5268 u107 107),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2435,(R Z6132 u28 28),Z2435,Z2435⟩,⟨Z3510,Z6900,Z3510,Z3510⟩⟩,⟨⟨Z667,(R Z4861 u76 76),Z667,Z667⟩,⟨Z1746,(R (R Z5395 u26 26) u90 90),Z1746,Z1746⟩,⟨Z2670,Z6392,Z2670,Z2670⟩,⟨Z3754,Z7049,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4052 u84 84),Z7234,(R u65 Z31 65)⟩,⟨Z982,Z5030,Z982,Z982⟩,⟨(R u121 Z2115 121),(R Z5701 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),Z6740,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z7470 u80 80),(R Z296 u102 102)⟩,⟨(R u71 Z1174 71),(R (R Z5159 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2297,(R Z5969 u80 80),Z2297,Z2297⟩,⟨Z3355,Z6826,Z3355,Z3355⟩⟩,⟨⟨(R Z488 u76 76),(R Z4749 u76 76),(R Z7676 u116 116),(R Z488 u76 76)⟩,⟨(R Z1547 u90 90),(R Z5309 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u104 Z2482 104),Z6212,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3589,Z6928,Z3589,Z3589⟩⟩,⟨⟨Z705,(R (R Z4885 u76 76) u117 117),Z705,Z705⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5417 u26 26) u90 90),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6444 u116 116),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3789,(R Z7071 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4108 u117 117),(R Z7281 u116 116),(R u65 Z64 65)⟩,⟨Z1054,(R (R (R Z5057 u26 26) u84 84) u90 90),Z1054,Z1054⟩,⟨Z2171,(R Z5784 u117 117),Z2171,Z2171⟩,⟨Z3107,Z6760,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4478 u100 100) u107 107),Z7508,(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),(R Z5186 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2346,(R Z6022 u116 116),Z2346,Z2346⟩,⟨Z3415,Z6857,Z3415,Z3415⟩⟩,⟨⟨Z555,(R Z4777 u76 76),(R Z7763 u28 28),Z555⟩,⟨(R u95 (R u91 Z1598 91) 95),(R (R Z5347 u26 26) u90 90),(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨Z2581,Z6284,Z2581,Z2581⟩,⟨Z3647,(R Z6957 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z774,(R Z4919 u84 84),Z774,Z774⟩,⟨(R Z1840 u40 40),(R Z5592 u100 100),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z2850 u56 56),(R Z6528 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3858,Z7107,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4191 u26 26) u90 90),Z7325,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2212,(R Z5810 u107 107),Z2212,Z2212⟩,⟨(R u126 Z3197 126),(R (R Z6783 u28 28) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4604 u107 107),(R Z7550 u116 116),(R u7 Z339 7)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z5231 u117 117),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨(R u126 Z2386 126),Z6074,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,(R Z6881 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z631,(R Z4820 u76 76),Z7829,Z631⟩,⟨(R u1 Z1678 1),(R (R Z5376 u26 26) u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2632,(R Z6340 u80 80),Z2632,Z2632⟩,⟨Z3712,(R (R Z6999 u28 28) u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4950 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1929 38),(R Z5649 u117 117),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z2940 57),Z6644,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3880,Z7155,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4011 u76 76),Z7202,(R u65 Z19 65)⟩,⟨(R Z941 u27 27),Z5013,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u71 Z2018 71),(R Z5685 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z6720,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4279 u26 26) u90 90) u107 107),(R Z7427 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5131 u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2261,(R Z5865 u117 117),Z2261,Z2261⟩,⟨Z3321,Z6811,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),Z4704,(R Z7628 u116 116),(R u65 Z428 65)⟩,⟨(R u95 Z1476 95),Z5276,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R Z2448 u107 107),Z6172,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3521,Z6906,Z3521,Z3521⟩⟩,⟨⟨Z683,(R (R Z4868 u76 76) u107 107),Z683,Z683⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5399 u26 26) u90 90) u117 117),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2680,Z6400,Z2680,Z2680⟩,⟨Z3759,Z7055,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R Z4074 u100 100),(R Z7250 u28 28),Z35⟩,⟨(R Z996 u28 28),Z5035,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5754 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),Z6745,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4311 u26 26) u90 90),(R (R Z7477 u80 80) u116 116),(R u7 Z304 7)⟩,⟨Z1184,(R Z5165 u84 84),Z1184,Z1184⟩,⟨Z2318,Z5984,Z2318,Z2318⟩,⟨Z3373,Z6835,Z3373,Z3373⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4755 u76 76) u84 84),(R Z7728 u116 116),(R (R Z492 u76 76) u90 90)⟩,⟨(R u95 Z1583 95),(R (R Z5332 u26 26) u90 90),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2507,Z6232,Z2507,Z2507⟩,⟨Z3596,(R Z6935 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4899 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u107 107),(R Z5525 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6456 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3805,(R Z7076 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4122 u84 84),(R Z7294 u80 80),(R u65 Z68 65)⟩,⟨(R Z1074 u117 117),(R Z5063 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2180,(R Z5791 u107 107),Z2180,Z2180⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6764 u80 80),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4508 u100 100),Z7516,(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),(R (R Z5195 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u62 Z2354 62),Z6032,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,Z6862,Z3427,Z3427⟩⟩,⟨⟨Z564,(R (R (R Z4786 u26 26) u76 76) u90 90),Z7797,Z564⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R Z5353 u26 26) u90 90) u100 100),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2596,(R Z6300 u80 80),Z2596,Z2596⟩,⟨Z3656,Z6965,Z3656,Z3656⟩⟩,⟨⟨Z780,(R Z4928 u107 107),Z780,Z780⟩,⟨Z1871,Z5610,Z1871,Z1871⟩,⟨(R u120 Z2859 120),(R Z6548 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3862,Z7124,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z161,Z4227,(R Z7358 u28 28),Z161⟩,⟨Z1112,(R (R (R Z5083 u26 26) u84 84) u90 90),Z1112,Z1112⟩,⟨Z2245,Z5821,Z2245,Z2245⟩,⟨(R u126 Z3206 126),(R Z6789 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4616 u107 107),(R Z7566 u116 116),(R u71 Z363 71)⟩,⟨(R u91 Z1377 91),Z5240,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2402,Z6089,Z2402,Z2402⟩,⟨Z3471,(R Z6886 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z644,(R Z4836 u76 76),Z7837,Z644⟩,⟨(R u65 Z1695 65),(R (R Z5381 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,Z6352,Z2655,Z2655⟩,⟨Z3719,(R Z7020 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z856 65),(R Z4979 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5666 u100 100),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u57 Z2945 57),Z6661,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3884,(R Z7161 u116 116),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4022 u76 76),Z7208,(R u65 Z23 65)⟩,⟨(R u91 Z961 91),Z5019,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u71 Z2023 71),(R (R Z5689 u100 100) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6727,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z247,(R (R Z4287 u26 26) u90 90),(R (R Z7447 u28 28) u80 80),Z247⟩,⟨(R u71 Z1158 71),(R (R Z5136 u84 84) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2280,Z5942,Z2280,Z2280⟩,⟨Z3325,(R Z6816 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z440,(R Z4734 u76 76),(R Z7633 u28 28),Z440⟩,⟨(R u95 Z1487 95),(R Z5288 u117 117),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2452 u107 107),Z6188,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3528,Z6918,Z3528,Z3528⟩⟩,⟨⟨Z687,(R (R Z4874 u76 76) u107 107),Z687,Z687⟩,⟨Z1765,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1765,Z1765⟩,⟨(R Z2692 u56 56),(R Z6412 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3775,Z7061,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4086 u107 107),(R (R Z7255 u28 28) u116 116),(R u1 Z39 1)⟩,⟨Z1027,Z5040,Z1027,Z1027⟩,⟨Z2157,Z5762,Z2157,Z2157⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6750,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4399,(R Z7491 u28 28),(R u7 Z311 7)⟩,⟨Z1196,(R Z5171 u84 84),Z1196,Z1196⟩,⟨Z2325,Z5998,Z2325,Z2325⟩,⟨Z3382,(R Z6840 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4761 u76 76) u84 84),(R Z7744 u28 28),(R Z518 u27 27)⟩,⟨(R u95 Z1588 95),(R (R Z5338 u26 26) u90 90),(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u121 Z2535 121),Z6248,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R Z6940 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1826,Z5561,Z1826,Z1826⟩,⟨Z2825,Z6484,Z2825,Z2825⟩,⟨Z3824,Z7083,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7299 u80 80),Z87⟩,⟨Z1079,(R Z5067 u84 84),Z1079,Z1079⟩,⟨Z2188,(R Z5796 u107 107),Z2188,Z2188⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6769 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4559,(R Z7524 u28 28),(R u71 Z330 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5200 u26 26) u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6044 u80 80),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3439,(R Z6867 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z609,(R (R (R Z4791 u26 26) u76 76) u90 90),Z7812,Z609⟩,⟨(R u95 Z1637 95),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R Z2610 u116 116),(R (R Z6311 u28 28) u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3668,Z6976,Z3668,Z3668⟩⟩,⟨⟨Z811,(R (R (R Z4940 u26 26) u90 90) u100 100),Z811,Z811⟩,⟨Z1885,Z5625,Z1885,Z1885⟩,⟨(R u120 Z2908 120),(R (R Z6564 u28 28) u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3868,(R Z7131 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4259 u26 26) u90 90),(R Z7398 u80 80),Z166⟩,⟨Z1118,(R (R Z5103 u84 84) u100 100),Z1118,Z1118⟩,⟨Z2249,Z5831,Z2249,Z2249⟩,⟨(R (R u126 Z3210 126) u128 128),Z6794,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4632,(R Z7586 u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5248 u100 100),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2417,Z6108,Z2417,Z2417⟩,⟨Z3491,Z6890,Z3491,Z3491⟩⟩,⟨⟨Z650,(R (R Z4841 u76 76) u100 100),(R Z7852 u116 116),Z650⟩,⟨(R u65 Z1703 65),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u116 116),(R Z6362 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3733,(R Z7034 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R Z889 u26 26),Z4985,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1977,(R Z5671 u100 100),Z1977,Z1977⟩,⟨(R u121 Z2950 121),(R Z6694 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z3974 u76 76),Z7177,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34999 ok34999)
