import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s17187 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8855419045659984740416) (lf 1138821) (lf 1138821)) (lf 105565935550622) (lf 2007253) (lf 981879282806980652)) (node (node (lf 151736094523413) (lf 123159664640086) (lf 151736094523413) (lf 151736094523413)) (lf 130856783569098) (lf 3391835) (lf 116553870164020)) (node (node (lf 12013838499) (lf 137999044313114) (lf 12013838499) (lf 12013838499)) (lf 1558297154224275530) (lf 85770363011100) (lf 119855223881780)) (node (node (lf 62126769446953) (lf 8781623033578455236620) (lf 62126769446953) (lf 62126769446953)) (lf 16711999717) (lf 8486403079600620503068) (lf 981896874993221690))) (node (node (node (lf 11074117765) (lf 9150539933640156676168) (lf 11074117765) (lf 11074117765)) (lf 1017928978064244931) (lf 16577650871) (lf 1026915279751823404)) (node (node (lf 12416376981) (lf 126458870612070) (lf 12416376981) (lf 12416376981)) (lf 46734814781461) (lf 3285391) (lf 1026926274868150324)) (node (node (lf 125355869642914) (lf 1130500274902138922) (lf 125355869642914) (lf 125355869642914)) (lf 14832803997) (lf 900805692213329948) (lf 136347495776308)) (node (node (lf 12282388627) (lf 15973138542) (lf 12282388627) (lf 12282388627)) (lf 1630363545428901930) (lf 1035913684658733084) (lf 1117010363385823290))) (node (node (node (lf 95118293082253) (lf 1008922878454431820) (lf 95118293082253) (lf 95118293082253)) (lf 125907840311429) (lf 1720444884563509310) (lf 7527172396562072010796)) (node (node (lf 87421711769747) (lf 138001461084222) (lf 87421711769747) (lf 87421711769747)) (lf 1108007568621101266) (lf 3416479) (lf 954875276826345524)) (node (node (lf 96218878664867) (lf 1130511271360757822) (lf 96218878664867) (lf 96218878664867)) (lf 15101313244) (lf 8043600157037493141532) (lf 1008916279908171830)) (node (node (lf 9076653868811560468630) (lf 14899675230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 131957436235950) (lf 116553870114856) (lf 125352782102586))) (node (node (node (lf 1433739) (lf 123159530258516) (lf 1433739) (lf 1433739)) (lf 927853687049044106) (lf 3473717) (lf 1116987273641803820)) (node (node (lf 86321998758028) (lf 1130514566540247052) (lf 86321998758028) (lf 86321998758028)) (lf 15101272279) (lf 9329000506) (lf 1080980466318344244)) (node (node (lf 1062946280693907620) (lf 1507464) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1603336999258325028) (lf 85770363158556) (lf 1026926274868150330)) (node (lf 532533) (lf 2023669) (lf 954868679756480552) (lf 1008918479602548800)))) (node (node (node (node (lf 1204363) (lf 123158188081216) (lf 1204363) (lf 1204363)) (lf 35738356162593) (lf 8121147479) (lf 94565113954348)) (node (node (lf 10537312389) (lf 123159932911706) (lf 10537312389) (lf 10537312389)) (lf 6107603027) (lf 3375461) (lf 125351036928052)) (node (node (lf 15235080355) (lf 138001058578458) (lf 15235080355) (lf 15235080355)) (lf 122610245066907) (lf 7084324429206577840156) (lf 131956428636212)) (node (node (lf 132504104607919) (lf 12349243412) (lf 132504104607919) (lf 132504104607919)) (lf 16711999689) (lf 8043699236229295472668) (lf 112158642372666))) (node (node (node (lf 7231862348606289805445) (lf 1035951073020133448) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55531042054213) (lf 206716307161176) (lf 1116987273641410604)) (node (node (lf 12416360585) (lf 131956428750960) (lf 12416360585) (lf 12416360585)) (lf 1531270608053633044) (lf 3359091) (lf 1116998268757737524)) (node (node (lf 127005875298467) (lf 1130525563669954602) (lf 127005875298467) (lf 127005875298467)) (lf 123710025195735) (lf 981870486713958428) (lf 864791188308705334)) (node (node (lf 1387137825643986964) (lf 1071975465952673824) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16175177933) (lf 94561490010152) (lf 119853881704506))) (node (node (node (lf 112711552835717) (lf 981896876067078220) (lf 112711552835717) (lf 112711552835717)) (lf 8412634141899923931268) (lf 3195149) (lf 1008918478260371500)) (node (node (lf 981871590655615114) (lf 138002266390602) (lf 981871590655615114) (lf 981871590655615114)) (lf 1108007568621101206) (lf 3441023) (lf 1026932871938015284)) (node (node (lf 1417261) (lf 1130534361105285182) (lf 1417261) (lf 1417261)) (lf 6913040483) (lf 864776894657544220) (lf 123157516992566)) (node (lf 16711688377) (lf 7584210993) (lf 7113965608) (lf 136347495776314))) (node (node (node (lf 1695919) (lf 9150611997831264501844) (lf 1695919) (lf 1695919)) (lf 5167996997) (lf 3522871) (lf 864791188308672564)) (node (node (lf 120956816359564) (lf 137999045279770) (lf 120956816359564) (lf 120956816359564)) (lf 136904298930389) (lf 109960491941960) (lf 123159664312372)) (node (node (lf 11879702699) (lf 13154451524) (lf 11879702699) (lf 11879702699)) (lf 15369789605) (lf 8043645193033766928412) (lf 1116998268757737530)) (node (lf 434205) (lf 2056439) (lf 123159530078248) (lf 918839885556187200)))) (node (node (node (node (lf 1597587) (lf 1026926276613275712) (lf 1597587) (lf 1597587)) (lf 12953567416) (lf 8523800631) (lf 819749694074175532)) (node (node (lf 954848892909928580) (lf 1035947768177016922) (lf 954848892909928580) (lf 954848892909928580)) (lf 14295916739) (lf 3506533) (lf 136347495383092)) (node (node (lf 1351717) (lf 138000118136864) (lf 1351717) (lf 1351717)) (lf 15101305051) (lf 8043555121041219354652) (lf 1080989262411497524)) (node (node (lf 132504104607889) (lf 1228832) (lf 132504104607889) (lf 132504104607889)) (lf 16712081609) (lf 8486457122796149047324) (lf 116555346772026))) (node (node (node (lf 1155211) (lf 123158725115976) (lf 1155211) (lf 1155211)) (lf 125907840311491) (lf 2056411) (lf 7896071249239915102252)) (node (node (lf 101165137297544) (lf 16845553800) (lf 101165137297544) (lf 101165137297544)) (lf 9003002018649834406036) (lf 3375481) (lf 963880277192015924)) (node (node (lf 126456052375714) (lf 1130525564072607792) (lf 126456052375714) (lf 126456052375714)) (lf 123710025162911) (lf 85769020932124) (lf 1026920777309962294)) (node (node (lf 170432221601842) (lf 999900283352629284) (lf 170432221601842) (lf 170432221601842)) (lf 15906480301) (lf 981879282806915112) (lf 125359358771258))) (node (node (node (lf 7527046280383705464964) (lf 123158993387596) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 180325813133380) (lf 3277089) (lf 1008926174841880620)) (node (node (lf 18143888236565) (lf 138004682309742) (lf 18143888236565) (lf 18143888236565)) (lf 66526426882133) (lf 136348770959400) (lf 1117004865827602484)) (node (node (lf 3020201997) (lf 1130534361910591562) (lf 3020201997) (lf 3020201997)) (lf 15369789635) (lf 963856087936090140) (lf 100064014712886)) (node (lf 4228341787) (lf 16175177905) (lf 105557411708968) (lf 7822320312737077985344))) (node (node (node (lf 11879456905) (lf 1080980466318524500) (lf 11879456905) (lf 11879456905)) (lf 112713566560397) (lf 3457353) (lf 123157516566580)) (node (node (lf 12819095703) (lf 138000521674800) (lf 12819095703) (lf 12819095703)) (lf 136904298930377) (lf 136348770959466) (lf 1080981565829988404)) (node (node (lf 11745452199) (lf 7231790286609372577804) (lf 11745452199) (lf 11745452199)) (lf 1612353545167495266) (lf 864776897476165660) (lf 963880277192015930)) (node (lf 69823350956091) (lf 2056403) (lf 136354475212840) (lf 8486457142587358347328)))) (node (node (node (node (lf 10000343173) (lf 9150503904843137646664) (lf 10000343173) (lf 10000343173)) (lf 14161584323) (lf 16712130775) (lf 918828887084318764)) (node (node (lf 14429905047) (lf 1080983765792981082) (lf 14429905047) (lf 14429905047)) (lf 14430134419) (lf 3457383) (lf 954868679756480564)) (node (node (lf 55528894341157) (lf 138003608223776) (lf 55528894341157) (lf 55528894341157)) (lf 15101305045) (lf 774704906270769180) (lf 1080990361923141684)) (node (node (lf 3691421747) (lf 1507478) (lf 3691421747) (lf 3691421747)) (lf 136355549839560) (lf 1035951070067343388) (lf 981902372551442490))) (node (node (node (lf 1155085) (lf 1035937873914544200) (lf 1155085) (lf 1155085)) (lf 117111478853765) (lf 137455329968348) (lf 864785693569187884)) (node (node (lf 118759605043336) (lf 16845684872) (lf 118759605043336) (lf 118759605043336)) (lf 12618104422856315822162) (lf 3473785) (lf 109958276907060)) (node (node (lf 19864559652) (lf 2056376) (lf 19864559652) (lf 19864559652)) (lf 1008928926440472734) (lf 819740897981153308) (lf 8486367065097252634678)) (node (node (lf 105015642742935) (lf 999917875672891480) (lf 105015642742935) (lf 105015642742935)) (lf 69826572574823) (lf 3892740136) (lf 136354475212858))) (node (node (node (lf 1302673) (lf 1117004865827848268) (lf 1302673) (lf 1302673)) (lf 14564270217) (lf 3522857) (lf 1117015864433901612)) (node (node (lf 18143888187405) (lf 137999850504204) (lf 18143888187405) (lf 18143888187405)) (lf 119311441764553) (lf 9329000500) (lf 123159530078260)) (node (node (lf 130304007577765) (lf 855774098281185316) (lf 130304007577765) (lf 130304007577765)) (lf 1876069) (lf 1035913683047759900) (lf 954868679756480570)) (node (lf 532539) (lf 811091) (lf 7114014760) (lf 8855337980866691924032))) (node (node (node (lf 14161240211) (lf 8855419057754612645974) (lf 14161240211) (lf 14161240211)) (lf 1062970472097415308) (lf 3473749) (lf 100064014286900)) (node (node (lf 19327623196) (lf 2056342) (lf 19327623196) (lf 19327623196)) (lf 9150593986187843240136) (lf 864776894657396764) (lf 1035947767908483124)) (node (node (lf 16040452263) (lf 8781343810401557757964) (lf 16040452263) (lf 16040452263)) (lf 15504007335) (lf 7527172387765978988572) (lf 109958276907066)) (node (lf 1432213955031851062) (lf 1728691) (lf 900814488306352172) (lf 8412679173491640680512))))) (node (node (node (node (node (lf 1204357) (lf 981890280339488832) (lf 1204357) (lf 1204357)) (lf 105565935485086) (lf 2023543) (lf 123156845461548)) (node (node (lf 10537312403) (lf 1035945569153761366) (lf 10537312403) (lf 10537312403)) (lf 7583932489) (lf 3473755) (lf 117653516009524)) (node (node (lf 15235063971) (lf 1130493676758532122) (lf 15235063971) (lf 15235063971)) (lf 1558297154224275482) (lf 774704901304713244) (lf 125359358771252)) (node (node (lf 1369129474381414440) (lf 828747003763834900) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 15504023753) (lf 900805694495195164) (lf 123158993141818))) (node (node (node (lf 13221601413) (lf 1008923977697640520) (lf 13221601413) (lf 13221601413)) (lf 1613893) (lf 2039929) (lf 1035922479140782124)) (node (node (lf 12416376969) (lf 131956428636266) (lf 12416376969) (lf 12416376969)) (lf 1531272257522516036) (lf 3441009) (lf 1035933474257109044)) (node (node (lf 125355399856260) (lf 1130507971483648042) (lf 125355399856260) (lf 125355399856260)) (lf 14832738461) (lf 918820090991247388) (lf 8456585268)) (node (node (lf 100067571941522) (lf 101165404782618) (lf 100067571941522) (lf 100067571941522)) (lf 1630361895557480490) (lf 1080949679992946716) (lf 123159932780602))) (node (node (node (lf 112710479126669) (lf 8855392030659290234956) (lf 112710479126669) (lf 112710479126669)) (lf 125908377182341) (lf 3482023) (lf 7822320301741961707564)) (node (node (lf 120407060603027) (lf 138001863737412) (lf 120407060603027) (lf 120407060603027)) (lf 999917878962176150) (lf 3359103) (lf 963882476215304244)) (node (node (lf 95669055742090) (lf 16845881406) (lf 95669055742090) (lf 95669055742090)) (lf 15101313240) (lf 1008906382558543900) (lf 900819988146356278)) (node (node (lf 12953526455) (lf 1071975470918910040) (lf 12953526455) (lf 12953526455)) (lf 131957436039342) (lf 119852807651368) (lf 1117019159478976570))) (node (node (node (lf 1695883) (lf 1080987070099226708) (lf 1695883) (lf 1695883)) (lf 981897982156300426) (lf 3506485) (lf 94566456573996)) (node (node (lf 120956816408724) (lf 1130525561656688652) (lf 120956816408724) (lf 120956816408724)) (lf 14564384969) (lf 981890281211904064) (lf 1117009263874179124)) (node (node (lf 1062946280693907596) (lf 118759604944984) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1603336999258325028) (lf 7379562406379015110684) (lf 1035933474257109050)) (node (lf 532525) (lf 2056437) (lf 963875879145439272) (lf 8412634137495366893632)))) (node (node (node (node (lf 1335435) (lf 1080987068757049408) (lf 1335435) (lf 1335435)) (lf 106115691389105) (lf 8121147447) (lf 1080958476085526572)) (node (node (lf 14295474325) (lf 1080987070501879898) (lf 14295474325) (lf 14295474325)) (lf 6107619411) (lf 3391845) (lf 126450682773556)) (node (node (lf 12013887651) (lf 1130507970409906202) (lf 12013887651) (lf 12013887651)) (lf 9224371956933029675210) (lf 7379472334386467536924) (lf 136354475212852)) (node (node (lf 106114751766673) (lf 7453367392674450538516) (lf 106114751766673) (lf 106114751766673)) (lf 16712081637) (lf 1008918477186629660) (lf 981901273039798330))) (node (node (node (lf 13490004101) (lf 123158724952136) (lf 13490004101) (lf 13490004101)) (lf 55531042086981) (lf 25233924184) (lf 94566456180780)) (node (node (lf 14563844233) (lf 136354475262072) (lf 14563844233) (lf 14563844233)) (lf 1531272257522401300) (lf 3391859) (lf 105561572507700)) (node (node (lf 127005875364007) (lf 1130534359763107882) (lf 127005875364007) (lf 127005875364007)) (lf 123710025195727) (lf 123155771719708) (lf 900819985864540214)) (node (node (lf 1499191) (lf 855775199671861284) (lf 1499191) (lf 1499191)) (lf 16175177901) (lf 94561892663336) (lf 1080983764853276730))) (node (node (node (lf 112711552966797) (lf 8855419052257054507084) (lf 112711552966797) (lf 112711552966797)) (lf 8412670172895966150788) (lf 3227925) (lf 918828890439909420)) (node (node (lf 981870491076804746) (lf 134704671031384) (lf 981870491076804746) (lf 981870491076804746)) (lf 1108007568553951382) (lf 3473791) (lf 1035940071326974004)) (node (node (lf 26941055131685) (lf 16845979722) (lf 26941055131685) (lf 26941055131685)) (lf 7181475939) (lf 900805692213379100) (lf 1117015865104990262)) (node (lf 136352328261814) (lf 202317723713584) (lf 131948911951912) (lf 8456585274))) (node (node (node (lf 927837191354318986) (lf 1035944469642133588) (lf 927837191354318986) (lf 927837191354318986)) (lf 5167996941) (lf 3277119) (lf 900819985864507444)) (node (node (lf 10671579287) (lf 137999716368420) (lf 10671579287) (lf 10671579287)) (lf 15101272277) (lf 1117004867103031372) (lf 1026938369496236084)) (node (node (lf 11879702695) (lf 14496628824) (lf 11879702695) (lf 11879702695)) (lf 15369543845) (lf 1008911880116764700) (lf 105561572507706)) (node (lf 368669) (lf 2023651) (lf 1117009263874179112) (lf 7896161332227578953792)))) (node (node (node (node (lf 1597603) (lf 8855473088855513284672) (lf 1597603) (lf 1597603)) (lf 12953567408) (lf 7986798679) (lf 819749698637578284)) (node (node (lf 12282159251) (lf 8855473103149164445786) (lf 12282159251) (lf 12282159251)) (lf 14295916691) (lf 3359079) (lf 8456192052)) (node (node (lf 29140078370853) (lf 138000520839200) (lf 29140078370853) (lf 29140078370853)) (lf 14832853205) (lf 1008900885000323100) (lf 1117018059967332404)) (node (node (lf 864788446912544912) (lf 765702106673135652) (lf 864788446912544912) (lf 864788446912544912)) (lf 136355549855972) (lf 954848890023739420) (lf 1080980466318344250))) (node (node (node (lf 1269899) (lf 9150611991234194735176) (lf 1269899) (lf 1269899)) (lf 125908377182403) (lf 2056429) (lf 1008911881190506540)) (node (node (lf 118757323341960) (lf 137999045165082) (lf 118757323341960) (lf 118757323341960)) (lf 9002984002601856041108) (lf 3408249) (lf 981894675969933364)) (node (node (lf 126456052433063) (lf 138001461477438) (lf 126456052433063) (lf 126456052433063)) (lf 1008928926708973774) (lf 1080949679992504348) (lf 1035927976698921014)) (node (node (lf 105015777091751) (lf 8781623046772594769956) (lf 105015777091751) (lf 105015777091751)) (lf 1957999) (lf 123156845396008) (lf 126458870415418))) (node (node (node (lf 7527046286980976582794) (lf 1117015866581385292) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 14564270277) (lf 3293473) (lf 981879283881033772)) (node (node (lf 18143888236557) (lf 1130484879725854732) (lf 18143888236557) (lf 18143888236557)) (lf 66526426882121) (lf 105564659515436) (lf 112158642372660)) (node (node (lf 97318390292621) (lf 1130534363252768862) (lf 97318390292621) (lf 97318390292621)) (lf 15369789603) (lf 981870486714007580) (lf 1116992771602710582)) (node (lf 3959775259) (lf 132507124990128) (lf 109955995090984) (lf 7896107289032050409536))) (node (node (node (lf 10403094675) (lf 116556689129556) (lf 10403094675) (lf 10403094675)) (lf 1062970472097464516) (lf 3391821) (lf 1035927976698888244)) (node (node (lf 14966841503) (lf 16845832342) (lf 14966841503) (lf 14966841503)) (lf 15101272265) (lf 774704900767809564) (lf 117656200593460)) (node (node (lf 12819226795) (lf 7453151215494289850380) (lf 12819226795) (lf 12819226795)) (lf 1612353545167495266) (lf 8855301932278463594524) (lf 981894675969933370)) (node (lf 69823350956087) (lf 2056371) (lf 819749693805723692) (lf 8855392024062220468288)))) (node (node (node (node (lf 11074084997) (lf 918844283602698312) (lf 11074084997) (lf 11074084997)) (lf 15235326147) (lf 16712130743) (lf 954857684640153644)) (node (node (lf 118209782145171) (lf 1117012562812010586) (lf 118209782145171) (lf 118209782145171)) (lf 14698569923) (lf 3391851) (lf 963875879145439284)) (node (node (lf 125905692565667) (lf 138001058660388) (lf 125905692565667) (lf 125905692565667)) (lf 15101305037) (lf 819740897712701468) (lf 1117019159478976564)) (node (node (lf 3959857203) (lf 12751913022) (lf 3959857203) (lf 3959857203)) (lf 61030076604459) (lf 123155772162076) (lf 123159664312378))) (node (node (node (lf 42334217805837) (lf 1080973869248757832) (lf 42334217805837) (lf 42334217805837)) (lf 125907571875973) (lf 69826438225983) (lf 8855301941074556616748)) (node (node (lf 1269787) (lf 138000118906922) (lf 1269787) (lf 1269787)) (lf 135804653084887) (lf 3506553) (lf 1080973869248479284)) (node (node (lf 1400875) (lf 138003206307928) (lf 1400875) (lf 1400875)) (lf 1004422578034032798) (lf 7379517370382741323804) (lf 864791191127326774)) (node (node (lf 135801968320663) (lf 972878686393663536) (lf 135801968320663) (lf 135801968320663)) (lf 69826438324327) (lf 105557411659816) (lf 15033417786))) (node (node (node (lf 1433745) (lf 1117004866230616140) (lf 1433745) (lf 1433745)) (lf 118760746287240) (lf 3260715) (lf 123156846067756)) (node (node (lf 86322065875085) (lf 1130496974353940492) (lf 86322065875085) (lf 86322065875085)) (lf 14564384981) (lf 136348770959412) (lf 1026937269984591924)) (node (node (lf 130304007577741) (lf 1360008) (lf 130304007577741) (lf 130304007577741)) (lf 55531981545509) (lf 85769020981276) (lf 963875879145439290)) (node (lf 483381) (lf 811059) (lf 131948912001064) (lf 900825487046672448))) (node (node (node (lf 7748434236364146507923) (lf 981902374967394390) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 14966972619) (lf 3490133) (lf 105557411708980)) (node (node (lf 19327877153) (lf 138002266505290) (lf 19327877153) (lf 19327877153)) (lf 1794139) (lf 1026906483658653724) (lf 119853881704500)) (node (node (lf 16040583343) (lf 101164465258508) (lf 16040583343) (lf 16040583343)) (lf 16040911015) (lf 7822320292945868685340) (lf 1080973869248479290)) (node (lf 106115691372719) (lf 9224480056518695862450) (lf 918828887084269612) (lf 8855401031261475225664))))) (node (node (node (node (node (lf 1335429) (lf 1026943873228505152) (lf 1335429) (lf 1335429)) (lf 105015575691422) (lf 8523817079) (lf 1026915279751774252)) (node (node (lf 14295408787) (lf 1035945570495938646) (lf 14295408787) (lf 14295408787)) (lf 1728595) (lf 3318163) (lf 119852807700532)) (node (node (lf 11476983971) (lf 137999850618906) (lf 11476983971) (lf 11476983971)) (lf 1558297154224209946) (lf 6715389547731715719196) (lf 126458870415412)) (node (node (lf 106114751783085) (lf 101165002129428) (lf 106114751783085) (lf 106114751783085)) (lf 16712081639) (lf 900805695837372444) (lf 112157300195386))) (node (node (node (lf 11074183301) (lf 1008926176720928840) (lf 11074183301) (lf 11074183301)) (lf 46734412161093) (lf 206716307161176) (lf 94565114003500)) (node (node (lf 14563860617) (lf 136354475212906) (lf 14563860617) (lf 14563860617)) (lf 1531272257522515988) (lf 3457393) (lf 105560230330420)) (node (node (lf 125355869642884) (lf 16845717546) (lf 125355869642884) (lf 125355869642884)) (lf 1826911) (lf 954848888547082268) (lf 1117024657037197364)) (node (node (lf 3557187621) (lf 118759604551712) (lf 3557187621) (lf 3557187621)) (lf 13355938164155175485482) (lf 1116978477548781596) (lf 1026940568519524410))) (node (node (node (lf 95118293049477) (lf 9150539935839179931724) (lf 95118293049477) (lf 95118293049477)) (lf 8412670172896167502018) (lf 3514795) (lf 1008916279237083180)) (node (node (lf 711654513434574986) (lf 2007176) (lf 711654513434574986) (lf 711654513434574986)) (lf 9076798002144061571222) (lf 3383707) (lf 981896874993221684)) (node (node (lf 94569476931722) (lf 1130514569895690302) (lf 94569476931722) (lf 94569476931722)) (lf 15101296856) (lf 8486322014807327686684) (lf 1008922876978036790)) (node (node (lf 136902151184567) (lf 7969903274725300846660) (lf 136902151184567) (lf 136902151184567)) (lf 131407076245678) (lf 15032811560) (lf 126452293746746))) (node (node (node (lf 1433759) (lf 1117015867118256212) (lf 1433759) (lf 1433759)) (lf 981896882577490058) (lf 3359031) (lf 1116987274044571692)) (node (node (lf 120956816408716) (lf 1130488178797658132) (lf 120956816408716) (lf 120956816408716)) (lf 16711885015) (lf 112163608428616) (lf 116556688949300)) (node (node (lf 1062944631225090188) (lf 122058139828318) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 195719848296484) (lf 7527136358968959959068) (lf 105560230330426)) (node (lf 532509) (lf 2007267) (lf 105560230330408) (lf 918839884214009920)))) (node (node (node (node (lf 1597579) (lf 1117015865776078912) (lf 1597579) (lf 1597579)) (lf 106115624272048) (lf 8523800679) (lf 1116987273641361452)) (node (node (lf 14295408773) (lf 1117015867520909402) (lf 14295408773) (lf 14295408773)) (lf 14430150867) (lf 3424613) (lf 7114014772)) (node (node (lf 15235113123) (lf 16845586458) (lf 15235113123) (lf 15235113123)) (lf 9224371956933029675162) (lf 7527046286976412385308) (lf 15033417780)) (node (node (lf 132504104607917) (lf 118757188632596) (lf 132504104607917) (lf 132504104607917)) (lf 16175112393) (lf 8486421093999130017820) (lf 123159530078266))) (node (node (node (lf 13490069641) (lf 1080987069293920328) (lf 13490069641) (lf 13490069641)) (lf 125907571876035) (lf 16712130777) (lf 7527136367765052981292)) (node (node (lf 14564139157) (lf 1117019159881777254) (lf 14564139157) (lf 14564139157)) (lf 121510330785989) (lf 3424627) (lf 918844280247222324)) (node (node (lf 100067236438178) (lf 1130507971886301232) (lf 100067236438178) (lf 100067236438178)) (lf 123710025195679) (lf 1026906483658752028) (lf 954863182198292534)) (node (node (lf 1396180759832092722) (lf 972868789983707172) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 15906676941) (lf 918828887084204072) (lf 1117012562409111610))) (node (node (node (lf 6346382602072256233604) (lf 981896877409255500) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 8412670172896167501956) (lf 3244315) (lf 1008922876306948140)) (node (node (lf 981871590588432522) (lf 138003205914712) (lf 981871590588432522) (lf 981871590588432522)) (lf 1777753) (lf 3539327) (lf 112157300195380)) (node (node (lf 26941055131661) (lf 16846274670) (lf 26941055131661) (lf 26941055131661)) (lf 7181492323) (lf 918820090991296540) (lf 123157517156406)) (node (lf 4228341811) (lf 132507192107185) (lf 136347495333928) (lf 136347898544186))) (node (node (node (lf 9731940489) (lf 8855473099850629562452) (lf 9731940489) (lf 9731940489)) (lf 5167947789) (lf 3309887) (lf 918834384642424884)) (node (node (lf 12819095707) (lf 16845684886) (lf 12819095707) (lf 12819095707)) (lf 14564368585) (lf 1117009265149542484) (lf 1035945568885194804)) (node (node (lf 12819243183) (lf 1071975467697684568) (lf 12819243183) (lf 12819243183)) (lf 9003074083391570215076) (lf 8412580074508629049372) (lf 918844280247222330)) (node (lf 1564735) (lf 2023635) (lf 123159664312360) (lf 1008922877649125440)))) (node (node (node (node (lf 873787397950750852) (lf 105561572851776) (lf 873787397950750852) (lf 873787397950750852)) (lf 12953518256) (lf 7986798647) (lf 864785690750566444)) (node (node (lf 12282224791) (lf 1080983764853407834) (lf 12282224791) (lf 12282224791)) (lf 14698602707) (lf 3408231) (lf 900825483422728244)) (node (node (lf 55528357437477) (lf 138001460477984) (lf 55528357437477) (lf 55528357437477)) (lf 14832853197) (lf 8412490002516081475612) (lf 125352782102580)) (node (node (lf 1080961229026328720) (lf 909820593284137002) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 131956832239816) (lf 954848891365916700) (lf 1117009263874179130))) (node (node (node (lf 1400971) (lf 1035937872572366920) (lf 1400971) (lf 1400971)) (lf 125907840344261) (lf 2056413) (lf 8412580083304722071596)) (node (node (lf 118759605059732) (lf 16845439008) (lf 118759605059732) (lf 118759605059732)) (lf 9003002017000365523092) (lf 3424633) (lf 123158724673588)) (node (node (lf 162730942472228) (lf 138001864130628) (lf 162730942472228) (lf 162730942472228)) (lf 1008928926708973726) (lf 1116978477548339228) (lf 100062672142390)) (node (node (lf 101717107859607) (lf 1507494) (lf 101717107859607) (lf 101717107859607)) (lf 62129856929895) (lf 1026915279751708712) (lf 15033253946))) (node (node (node (lf 7527046286980775231620) (lf 9150611993433217990732) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 119310502109321) (lf 3375401) (lf 981879285223211052)) (node (node (lf 15944730714125) (lf 1130488178260787212) (lf 15944730714125) (lf 15944730714125)) (lf 66526426865737) (lf 1116987274916986924) (lf 963886874261880884)) (node (node (lf 95119232770189) (lf 1228936) (lf 95119232770189) (lf 95119232770189)) (lf 15504007363) (lf 123155771768860) (lf 900825483422728250)) (node (lf 34638576115755) (lf 974947) (lf 119852807700520) (lf 1008916280579260480))) (node (node (node (lf 12013707411) (lf 1080980467258097748) (lf 12013707411) (lf 12013707411)) (lf 1062970472097464460) (lf 3375445) (lf 100062672109620)) (node (node (lf 999903581552459926) (lf 138001461198910) (lf 999903581552459926) (lf 999903581552459926)) (lf 16711950553) (lf 85765396955164) (lf 123159932780596)) (node (node (lf 16040452267) (lf 10067476492) (lf 16040452267) (lf 16040452267)) (lf 196820501061730) (lf 9150449837458353291292) (lf 123158724673594)) (node (lf 69823216705591) (lf 1859795) (lf 94561892728876) (lf 954868682575216704)))) (node (node (node (node (lf 13221568645) (lf 1008922878185996360) (lf 13221568645) (lf 13221568645)) (lf 14161633475) (lf 16577781975) (lf 981879282807029804)) (node (node (lf 963870386419851410) (lf 1080990369439416422) (lf 963870386419851410) (lf 963870386419851410)) (lf 14698569875) (lf 3441003) (lf 981890277923356724)) (node (node (lf 125905692565637) (lf 2056358) (lf 125905692565637) (lf 125905692565637)) (lf 15101304989) (lf 85765799706652) (lf 126452293746740)) (node (node (lf 3959873587) (lf 13154566212) (lf 3959873587) (lf 3959873587)) (lf 1630363545429098570) (lf 1080987066341130268) (lf 1035945568885194810))) (node (node (node (lf 147337511141389) (lf 109959619362888) (lf 147337511141389) (lf 147337511141389)) (lf 125908377247941) (lf 1720444884563640414) (lf 9150449846254446313516)) (node (node (lf 50031738724379) (lf 138000521560112) (lf 50031738724379) (lf 50031738724379)) (lf 122609976631447) (lf 3539321) (lf 1117002666804314164)) (node (node (lf 58827831877675) (lf 138003608961118) (lf 58827831877675) (lf 58827831877675)) (lf 123710025212121) (lf 7527091322972686172188) (lf 7527172402059630149686)) (node (node (lf 9076653869361651925142) (lf 107763951239216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 132507192058063) (lf 109955995041832) (lf 125351439925306))) (node (node (node (lf 1695889) (lf 1008923978502946900) (lf 1695889) (lf 1695889)) (lf 1663051) (lf 3260721) (lf 1026915281496997932)) (node (node (lf 121506572230797) (lf 1130500272888872972) (lf 121506572230797) (lf 121506572230797)) (lf 123709622509769) (lf 1835066) (lf 1035944469373550644)) (node (node (lf 130303739076749) (lf 972870987127914538) (lf 130303739076749) (lf 130303739076749)) (lf 195719848542276) (lf 1080949679992553500) (lf 981890277923356730)) (node (lf 483373) (lf 679987) (lf 900825483422728232) (lf 7822338327135587500096))) (node (node (node (lf 1220629) (lf 1080987070233444438) (lf 1220629) (lf 1220629)) (lf 16040714443) (lf 3359063) (lf 109955995090996)) (node (node (lf 11208532131) (lf 138003608682590) (lf 11208532131) (lf 11208532131)) (lf 52232909905995) (lf 85769020833820) (lf 1080983764853276724)) (node (node (lf 1450033) (lf 7453223273088327909388) (lf 1450033) (lf 1450033)) (lf 1108016365720846502) (lf 8043681221830785957916) (lf 1117002666804314170)) (node (lf 106115691372703) (lf 2040053) (lf 954857684640104492) (lf 1008926176184057920))))) (node (node (node (node (node (lf 1597573) (lf 1035951072483262528) (lf 1597573) (lf 1597573)) (lf 1581121) (lf 8121147495) (lf 1035922479140732972)) (node (node (lf 117108525670547) (lf 1035951074228093018) (lf 117108525670547) (lf 117108525670547)) (lf 5839167571) (lf 3514795) (lf 15032860724)) (node (node (lf 12013854883) (lf 1130500273828397082) (lf 12013854883) (lf 12013854883)) (lf 1558295504352788506) (lf 774704901707366428) (lf 15033253940)) (node (node (lf 132503030849709) (lf 96766955749396) (lf 132503030849709) (lf 132503030849709)) (lf 16175128777) (lf 7822338307344378200092) (lf 1117004865827602490))) (node (node (node (lf 13221666949) (lf 981894677043822664) (lf 13221666949) (lf 13221666949)) (lf 55530505183301) (lf 25233924214) (lf 1080958476085575724)) (node (node (lf 14564139159) (lf 1117024664016584816) (lf 14564139159) (lf 14564139159)) (lf 12544182333624451366932) (lf 3482023) (lf 1080969471201902644)) (node (node (lf 100617059360931) (lf 1130514568553513002) (lf 100617059360931) (lf 100617059360931)) (lf 69825364451415) (lf 963856087936040988) (lf 131949851967540)) (node (node (lf 3557072917) (lf 14496235552) (lf 3557072917) (lf 3557072917)) (lf 16175177957) (lf 1116978477951549468) (lf 1035947767908483130))) (node (node (node (lf 112710479093893) (lf 1008926176989364300) (lf 112710479093893) (lf 112710479093893)) (lf 7822338331541218279556) (lf 3383707) (lf 7822338316140471222316)) (node (node (lf 8043492070650799079562) (lf 2056328) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1108004270019068054) (lf 3408255) (lf 123158993141812)) (node (node (lf 95668988559498) (lf 1130525565012131902) (lf 95668988559498) (lf 95668988559498)) (lf 1859683) (lf 819740901202378780) (lf 963870384271835190)) (node (lf 16711622839) (lf 1974385) (lf 125351036878888) (lf 131948912394298))) (node (node (node (lf 1695903) (lf 123159530422356) (lf 1695903) (lf 1695903)) (lf 981897982089117834) (lf 3408183) (lf 100059450884148)) (node (node (lf 990878240020267148) (lf 137998641659924) (lf 990878240020267148) (lf 990878240020267148)) (lf 123709622493385) (lf 131954818023496) (lf 981902372551442484)) (node (node (lf 1062946280693858444) (lf 972881982244192318) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15369789637) (lf 7822284264148849655836) (lf 1080969471201902650)) (node (lf 434221) (lf 2007251) (lf 1117004865827602472) (lf 8855355995265201438784)))) (node (node (node (node (lf 1335443) (lf 123158188245056) (lf 1335443) (lf 1335443)) (lf 106115624272048) (lf 8523800663) (lf 94566456131628)) (node (node (lf 117108525670533) (lf 123159933075546) (lf 117108525670533) (lf 117108525670533)) (lf 14698586323) (lf 3457381) (lf 131948912001076)) (node (node (lf 8338730055520019054755) (lf 16845684768) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9224362949183415074970) (lf 7822194192156302082076) (lf 125351439925300)) (node (node (lf 132503030833297) (lf 8781623037976501747732) (lf 132503030833297) (lf 132503030833297)) (lf 16711983305) (lf 918820093004709916) (lf 1035944469373550650))) (node (node (node (lf 109960827576452) (lf 1117015866312949832) (lf 109960827576452) (lf 109960827576452)) (lf 117111747289283) (lf 1121531563521802424) (lf 7822284272944942678060)) (node (node (lf 14564139145) (lf 136347898544234) (lf 14564139145) (lf 14564139145)) (lf 9003002018649834406084) (lf 3252619) (lf 954873077803057204)) (node (node (lf 126455515504802) (lf 1130514568956166192) (lf 126455515504802) (lf 126455515504802)) (lf 123710025162959) (lf 1035913683047710748) (lf 123157516599350)) (node (node (lf 1396180759832092722) (lf 12349374500) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 15906676909) (lf 954857684640038952) (lf 119855223881786))) (node (node (node (lf 7526974222789667537028) (lf 1026943874033811532) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 5973286981) (lf 3211553) (lf 954857687458938924)) (node (node (lf 1286173) (lf 138003608567902) (lf 1286173) (lf 1286173)) (lf 48934106603593) (lf 1116978478823964700) (lf 1080976068271767604)) (node (node (lf 3020251173) (lf 1130525565817438282) (lf 3020251173) (lf 3020251173)) (lf 15504023779) (lf 954848888547131420) (lf 1035927978309894198)) (node (lf 4228341803) (lf 16175194289) (lf 8456142888) (lf 7527172407557188288576))) (node (node (node (lf 11879456909) (lf 1035944470984310868) (lf 11879456909) (lf 11879456909)) (lf 1495237412451287052) (lf 3547567) (lf 981884780365135924)) (node (node (lf 14966579355) (lf 138000119021610) (lf 14966579355) (lf 14966579355)) (lf 16711885013) (lf 1117012563684425818) (lf 117654858416180)) (node (node (lf 16040468655) (lf 828743704692031500) (lf 16040468655) (lf 16040468655)) (lf 1892455) (lf 8486367050803601473564) (lf 954873077803057210)) (node (lf 35738356244535) (lf 2056419) (lf 125359358771240) (lf 8412670166292385923136)))) (node (node (node (node (lf 9463472261) (lf 1008918480139419720) (lf 9463472261) (lf 9463472261)) (lf 13624713411) (lf 16712130791) (lf 900814488306401324)) (node (node (lf 14429708439) (lf 1117012562409242714) (lf 14429708439) (lf 14429708439)) (lf 14430134467) (lf 3424615) (lf 918839882200645684)) (node (node (lf 55528894308389) (lf 138002265882656) (lf 55528894308389) (lf 55528894308389)) (lf 14832853149) (lf 9150359765465805717532) (lf 126450951569460)) (node (node (lf 1080969475564880016) (lf 11812388912) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 136355549855944) (lf 1026943870812586012) (lf 116556688949306))) (node (node (node (lf 1663115) (lf 8855473093253559795784) (lf 1663115) (lf 1663115)) (lf 125908377215173) (lf 1941725) (lf 8486367059599694495788)) (node (node (lf 118759605059720) (lf 137999716253732) (lf 118759605059720) (lf 118759605059720)) (lf 9003002018649834291348) (lf 3449251) (lf 1026930672914726964)) (node (node (lf 162730942472228) (lf 2007224) (lf 162730942472228) (lf 162730942472228)) (lf 1008928926708908190) (lf 85770363109404) (lf 1008911881861595190)) (node (node (lf 100617327796375) (lf 15973269614) (lf 100617327796375) (lf 100617327796375)) (lf 69826572574827) (lf 94566456066088) (lf 131956428636218))) (node (node (node (lf 1187979) (lf 1026932873683042380) (lf 1187979) (lf 1187979)) (lf 13490495625) (lf 3457321) (lf 1026943871886327852)) (node (node (lf 1946378261) (lf 137998104789004) (lf 1946378261) (lf 1946378261)) (lf 123709622509781) (lf 1835060) (lf 981901273039798324)) (node (node (lf 97318390243469) (lf 765702105733611556) (lf 97318390243469) (lf 97318390243469)) (lf 15504007331) (lf 1026906483658801180) (lf 918839882200645690)) (node (lf 34638576050203) (lf 974931) (lf 15032860712) (lf 8412616123096857378880))) (node (node (node (lf 10403111059) (lf 981902373625217110) (lf 10403111059) (lf 10403111059)) (lf 8707854107422429315212) (lf 3391829) (lf 1080963973643681844)) (node (node (lf 158333969637404) (lf 2007190) (lf 158333969637404) (lf 158333969637404)) (lf 16711885001) (lf 85765799608348) (lf 1026940568519524404)) (node (node (lf 12819226791) (lf 828747003226963980) (lf 12819226791) (lf 12819226791)) (lf 196820501119079) (lf 864776898818342940) (lf 1026930672914726970)) (node (lf 1432179870104240182) (lf 1859763) (lf 864785690750517292) (lf 1008923977160769600)))) (node (node (node (node (lf 10000375941) (lf 954873079279550536) (lf 10000375941) (lf 10000375941)) (lf 15235375299) (lf 16577781943) (lf 123156845510700)) (node (node (lf 10134659209) (lf 1117019166458445926) (lf 10134659209) (lf 10134659209)) (lf 8043744303020015894674) (lf 3457387) (lf 123158187737140)) (node (node (lf 94569074278532) (lf 138004682555502) (lf 94569074278532) (lf 94569074278532)) (lf 14832804045) (lf 864776894657495068) (lf 131948912394292)) (node (node (lf 12282388643) (lf 14496743512) (lf 12282388643) (lf 12282388643)) (lf 1630363545429098538) (lf 1026906485403975708) (lf 117654858416186))) (node (node (node (lf 147339658625037) (lf 1080973870188331080) (lf 147339658625037) (lf 147339658625037)) (lf 117111747289221) (lf 1720444884563640382) (lf 864785694911365164)) (node (node (lf 155035032059931) (lf 16845832328) (lf 155035032059931) (lf 155035032059931)) (lf 135804653068439) (lf 3219847) (lf 109959619084340)) (node (node (lf 163831125213227) (lf 138004682702958) (lf 163831125213227) (lf 163831125213227)) (lf 123709958095064) (lf 7822239228152575868956) (lf 8043681236124437119030)) (node (node (lf 9076626847213796245654) (lf 972881985465417790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 131957436235982) (lf 112155286732840) (lf 1117018059967332410))) (node (node (node (lf 1302667) (lf 981901274113589332) (lf 1302667) (lf 1302667)) (lf 58829979623499) (lf 3391797) (lf 1035922480751755308)) (node (node (lf 121506572181645) (lf 1130507969470382092) (lf 121506572181645) (lf 121506572181645)) (lf 136904298930391) (lf 868410) (lf 116555346772020)) (node (node (lf 792728653582860428) (lf 1071950178930245674) (lf 792728653582860428) (lf 792728653582860428)) (lf 195719848542244) (lf 1116978477548388380) (lf 123158187737146)) (node (lf 483357) (lf 1666396739890462770) (lf 918839882200645672) (lf 7896125303430559924288))) (node (node (node (lf 46732801187861) (lf 1117015867252473942) (lf 46732801187861) (lf 46732801187861)) (lf 16040845519) (lf 3408215) (lf 112155286782004)) (node (node (lf 11476967587) (lf 138004682424430) (lf 11476967587) (lf 11476967587)) (lf 52232909840411) (lf 1116978477548240924) (lf 1117012562409111604)) (node (node (lf 62125695672361) (lf 118756651761676) (lf 62125695672361) (lf 62125695672361)) (lf 16175128805) (lf 1008916278163341340) (lf 109959619084346)) (node (lf 105565935550638) (lf 2007269) (lf 963864884029063212) (lf 8412697187890150195264))))))
set_option maxRecDepth 524288 in
private def p17187 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10c43ae876b086a253c193875b0bb21d7a46bc927125e10cc470456982c201420a6c4350866058c072856903ae236c0a682ff1232243c471414d88621d7430e8209029a235a46dc4311226237449880d305fe154a2b4c4311242236c488892901a6082417f856894a710c445d88bd116a0cd40eb8a5294bf0cdc19d8a5d85c20d1252dc435068210c449089111252082417f87fc91bf251421a843311be09d4072826b01a6163a3a8c39b0ea12966179834494af02a40714a5183ae10d41a082ff14a128ce0b78a3294ab0dec0974a5384121d72528c4310f45098e01b8262831f063c0354a4f8372081216ec2dd068929362188267806e099a525c2090ec9292613f88e782f2239a4a4c8ff129123864708163121f0534524414b8296243a524c20903ae1852255c4c109560f7a523c0ad068911ae250846a8ea31d443b24a4381fe058a519c3cf032d28c61e783c29457076c2a545c9806a172247ec0fd11f9242e35f81db0efd24263d781db0e01241e076890582da080a22bc289054504d625c84a708ae04d2481ca1d00e603a2164c033086a10c4001802500420b2247ac1dd0d1923ce0ed862491cb10cc0b3816502d305a40a3481583b607843b247cb83b220523cfc1db0ab517260828171028d11962538456859303a4065405f859228cc164805f03ea242a164c68d0e6a1f2c208805f0ea2291c0cc81b111e611940e484c50f9212c4164842889c3072410842c9859a10d41644445888a11ea234c16b1455017e02f88f485930d143da405f946211a434681ff0b92138402f879f019a10c43d487cb07e2072416487c88f3f10d41f183f111ca038c2ad807f0f220ac417587b480bf10cc48089090986241c3cf89030226017c482816102ee290a3cfc901145a2412261c20b03fd0b2610084b1098a130c5088325064e1e7c16482e10f6911a62348a3383b619d2518ca3101da2422266c17d04251206260848088d3076c4858a330e42292421886fb082210d4234846f099a110419283270dde1c1c16f833e9493067420881ae9467104421a81db084e12c426284c314220c941a087069217076c39144b5896e12d247ac90b019a23d2479c8f3019a242223bc4c108ed1766170833e8b9317640ed85c88ea3081c3a88a330f95291e3b287518ea207bc0fa88148ea31d440f8873a946707cc39a4a2381da0812066c0eb019924e6019843100e6036c06548b3898a130c5084335866a22ca487c05f12712406039891e80bf05f4474817b086a288c03380ed078a017c07180a902fa23a40bd8a2300ce0f141bd88b891cf0dec1e248d981fa047a02fc05f0a0623560ed850680bf019c02c805f11aa239c46c890101a60dec487490186f6241246cc37b11b1239e02c805f1465235621a84310866234c0268053000e008c133827291a7239c48088d301a22352480c0d901a62392473c8e71202035446b4a3983be18aa512c1c9038e07fa511c2050386080a47dc62503b61822476c1db0c1d23a647488ed014622e2476c8e911d912fe0338204889312fc22448f187be28e424448ef876e1682475c435002e006407340cd80660332474c8ff11d623c451d81770366081409680fd01e2017c09288e911dd23ae0bb88eb01fa23ec478c8f101e223ca478c177144923ae0bb88f102ee23ac07888fb11e523f60bb88fb836604b2475c1770062290c47f88fb11d603c447748fb82ee23c61018a23040923ae2198177148605844748205036606e447948e9801e247c009843100ce03cc078826711e223ac47488fb11fa052c1cd82ff0ca5291602c8a24948704140a34a41836607fa51fc383024528f60e18214947710cc0b18167006a05cc07f8146819300cc0644a3183fe08140b68214923f03b450e48ff927e23fc48f8a310366081251cc4c5095123fe07888fe824b00d40924a37898e126e260849a819b10c4066412582e6050a090c121000a049251ac033019b01dc0664a33803e0132518c177123d28be02c805b040928b60bb8a2b81fa04b2252c4cb0796110e22184a494530c941a04a27805e02bc02c805b00e2289610a8202944706cc10a4a21880a283c21f4a1f80e2065250ec431143700cc06649cd880a2732100c405084d07fe100806503fd111e26184470962109a50cc17b078a019c1014107820e04241fd49ef864627ba25dc47b0852111622284ba942f2814507ca0f0985285604c81be9427010c13c4a11880a110222fc4c108bd283e22384b10851283620982b89417106c1fe81c5085d282631081db0c09281e20284288207040c00a4a0588221102501c4c508c9280604580e293ff0a2c18149fd88020a3416d832101160ac24fdc1e10c0927e614482a493ef14540f48604895b12b41ef49f5863a03924f9c2b908ea11f6262847c93e306440c4806a93df010c07249ed87de0f944eb49eb859e27a614382a293cf000c008824693cb018c00a41038202040c1fd49e384fe01aa4f0c31b04e9277e18d827893bb0e641ca8417085d276e038802e93b3095c01742c987d20b143cf42c385920fb4161433591920bfc4674333866a019c19943e787e20f9c4ebc323087127560ba81428743097c1d049d3884e0d7c4e8c4b30917130424549cf84be0c1a4e6c427087e12c44e5c4c5098521f643182d110f927262b981df0ecd271e14882930029) (q (ReplayFast.packedGroup 6 0x285e0b88105025d278e0b589d8821b008c028410b821604341fd49d981fa04ba459c8b3096127561a589d292e30d944a9c9d1084d09ae135826912e12146428839e92a30f2c22184b8929f05b40c9494382ee04b2497c36b024501561b683ad075e015204ec06900ba04bc002802e80ef03ac03b809c898f07d450b44a58646012c07444418836110425281d903be076c0ee8943098e253c295892f0c05131e0ed81df03b2106c20c841708060fb4351869b0a3e19a434f831d03ea067417a833f05620c9434c8a05050e1a94263834d0955250e355860f125e14da252c943083611042528687129f072417a80b504220854078894782da08124a1c4a50882106c0f48943125e251a4a1c1e703d2252c4a08506894b12940f08687094a07840f289410a3912963af894f0cf511064a184a5088207843af8943094a11040f0894f83d225042a4444192a2250c252894f088201f420d841908060f841f486830cce1a3c33d81f30772078c0f2843f0bea1474263808b08ee1a04143868705520c7421c83b1075e19fc115868892a3250c25283e107d2254433d81e303ca17d428e83ab08720c743434951928612941f083e903d2079c0f085490c2a0eac21c831d0ebd253e3b581e10d25253634981e70c55252e343894983ce187a252c9490392084420d821502da0814079879d01e201640be81ed0112250c2208403085a02dc01783910f7612943db4949928625240f489478aaa072420d8946929307244a1841b0d0e251e108821502da0814079842d0685251618c83449287250c0e481db03be106c4a2852b05ea084410a816d040a03cc1a149458882250c0e481dd03b6106c2018211042a07b40b6817d040a03cc3ce8603031a1c3438484a58772129421f494383b6077c0ec851f0d3e250617a893092670d241af492d8692122c1af44418836105c22081db03be0764351852f0392084410a816d040a03cc382879d85ea11d618e833e8883105c34581e903c215643b181c91266105c20c879d0f8a01f4201808b04221e3c0f68287054a11d44e5892d088124ce20b82cd0d161ecc0f4855912630c741a2492f8392084410a816d0316081407680f101c202d4058804505ee00ba496c4190f3a1f1419283270f4e1ecc188834092570c641574929852a0c32493c3b7087d248e1f4843892430a3c1574919839210ba239c35d08e61272126c4310871091612280070499245e0118271042e091a48ac313051e0ac2489c4b3140d244623b848b06ba0f64151490d87fe10e2165c09908420b2a47cc421037923ae11b82b691cf08f41b6417382e6080a46fc4b30851237604782b491b70d4c1a88014831f061c0c748d781160ac2469c18d0425230605680e2916b06341e94851896a1272224c34b074503de0b98a22807b03dc224803c8f8f008c02741f7841207da3a8c31d01d1176600b804e818b03ac03b80c48ad30ec413b44df85e60d0a038c071098b00744ec44c1852a0c44194830a84b3006c12c44b7880210e2257c3210871113e18d827281f303cc257403f81f200fc224c449089d12be0bd89e2895b0ff421c44a9863e10e210dc21b04320fea253c32101c911ae14482250545116e22d846b03ed1286012811e892f016c522448d896e12b2243c4b7092d11ce25b848c88df1304239444b895e112a22cc46f08b111ee243847a893f129c24f4499894e1262238c4a708e1123e253848e87bf13141ef4493898a124a228c4a108a10f7e25483de890b05cc0a3405580620152028c03100a1098601b826084cb00dc1324147806a051a0a1c0350285051601a814485631004158430d88620c32187c431061d0c2e218830a809f00c4027404d80620132029c03100a50db61ff836c856f100415b42b388020aca157c401055d0ad620082b4885f0ff421740c78066031a062c0330189032e01980ca82d300d40b4446d8036276a1cdc3b102c10bfe242846c84b30964017414d829a033447c41d7822e274a0a6c14d1219074e07e817914a905360a68945123a172449184df03a625241cd892d118210d4218843307a60f243e38895017a24cc52b85a283a7172449184350862239c13f8341128e0bfc0e987a2829b137c109891d0b920534464892f122e249c46b820903ae005c036876b0eca17645248951076e0eec3b388db0ec5156e07e812280f7024c03d414d923a137c10988510b92053445a81d70ab615a43a884350862016402e8a5e8ea3172410988b50ad210d421883e907e200bc469834506660b1c05180990ea224fa469c43105e60b8c19948b588660f4c490892b122208241e481d10ecd15a652d8a5103ae24c448c820911b9156e21a84310866006400b88eb003a234c13b85530ab6097c2a6414d923a05e426f821310a2172421a843311ce018c02e827f029a005c1bd802f025e095c07e82730ad121462e488bd14a6292445a44df89be251448e85c91246244c4a4839b118201c448a84350866237c00b802f04b2095c1a28273128209a442844df89be252a492c099058d137e48e8913124a075c26f839b129924962e489249227244c48e816b04fe28c2489c943123a172421a8341124a075c26e490f806a2752471c1750789238600d802e8ea3075c3a848dd88621d743b282ff0736254a45ac8d1117622d41cd81d71495236e1c3802e8bb3) (ReplayFast.packedGroup 6 0x9e22d8c1190b612dbe094837c96db04542e74b4f93a210922f7c1130bdd2d3617682b0843f0e9c131826504fa22d410f4ab1875622d2509c34b03ae17824a9c95314ed26165a786088c7b08a453c8985092114262848ab1169914260f081e90a1114560f48514889b0c8c509444b9692098a05fc1e10c79020605f844d089602025b0cb610d3d2dae1dd840d08792da60f3865096cf08ac4884b65822a274a31ec1e70c792d8e0f1860c96c3078c3014b5f96be07840f3863e96bf183c0f186aa96bb17f40f5852496b7045c2db4b5983d6146a296c1eb0a592d5e24984b096ab0d2420389d296a7066420a83de96a30784296463583ce18d25a7c1e30d492d065a086aa8a13079c2844b4d8a06078c28f4b4b880e109a545c3b307a5087610e8a8a843f004c003821e969301a402e8b4895630794558450f83ce143a317c1e70c5d14560f385148c73079c31c4b4983262c02558c1eb0bed087e10f821715612d1e1b6838d048d2d16010804e968705f40b04b4187761a8a59fc1e10a552cf60f4869e922724444894b3b8a46079434b44f9822e13e259cc22b13d12a861448aa0966f05ec1e94b13883a0df254cca9903d228aa567c1df0a4115d62ba8b128eab1d5456748dd863e08fc46e475583c2076c3aa4b3583b61de23b3c1db0ecd2cce0ec868696630764345479583b61e52597c1db0ebd1da60ed87688ed7076c3b54b2d83c21d760ed875c96571a140ec869c9653076c3d44b27833206a2592c235149d2c8e0f087ee958702645614b21864612b221fc41103e610fa58fc18f07a52c760ef8528858310741604aa1869a101c55043a5869a10341d24b1b88f6124258cc483060d12d625a84c8962f0b54415482d85aa20b258ac22306d915d60f481e10ae92c4e29a81e50d512c4613e83c2961f12cc2154af7961e2bda2d0c1e90b4121c620683b9087921ae1a58ac4805300ac014457190d621c2298c5710a6121ae1dc886a961f07a40f08576906f0edc1dd8836961b0edc1dd889c90db0edc1dd886c8e330edc1dd871896170a641fd4b09922212ca583c1e90ad92c160e580b09607001c0914b0184fa0f4a25dc4bb05552bfe0ed87c895fb062c0b34af395e6076c0f0875895e71a040ec86989167076434943a595e60e92437c3b510dd10a64598428874b0d341dd83a495a70edc45d483b845227aa3cfc79f15a50c26184883a95f70edc5104af98a6607943534af78a6e0794355424184822bd608e836c896b12d41004af3891a1272578c24104f12bbe20289d295af2b6c56b4255816a09540584aed8d420794296456795da07a40f0856695db14940f286988a6314c40f286a495d71a3c0ef853295d31ecc1dd87ba95cf2b8c572c1e903b61552571c68703be14aa570cadf0a9f076c0f4854e95bf14940ef868095bb1c641dd87268f3f07a43cf4adb83c207a40ed85488ae307840f485708cf31014205867895b31a240ef852c95af2b4456ac1e503b21472569c68d03be14c2568c51f03be19ea567c69503b219f254cc52103be19f2541c31d1505131e20884c6949f0c8c54c40f181e2293a502c1f31409125e0378496819710c406580110192019c13380ed029901e6077807895730de455c4a89802e2a22518c1c914612b361318261051e085c15a4acb81160ad2564c49d158f12d42134ac5822e0d7a16cc2d9055d2b0e17182c2958305ac0994abf801e000c0914abd81fa04c255dc3f9037d236600d88d8915b09fc19bc0f3066d20e60128090881f104c204840f115920d61848839076a20f2184c3b9076e20d203cc0790611176603685d8941f143428a822b0a1d1efe1ab80148e271c4c0ed87be9177101450744fb89f622ec28181170a2922ee08981150a5913ee27984fb023213d21e0c31d11750efe1df806907812ae61f583e507de0fd40838ab782d604ba55ac023009929fe203834914fe109a550caa1084d2ace19180e8941f283c21e4ab1823e0db2557c0d900792ab61f683f903812aae21081c0807f036401f4aa987ea0ad2553c4b908551116222842a954b10242144aa39166080245dc3ab0871052e0a588ba95430f7c258446588c2119409c4a9f87ea0fac1634a9d87320e5c1a7836c9537101421e4a998762012c13c4a97862610e254ac18d042923c60cc8349126610544784a93862e10e2254c3a909512a4618b80e8951f001c0068013138e0aca527c177149d2a3602e805b07890c261848a1a9517087c1fd4a8980da00ba543c1e10d1d2a1618d8340950703943a880731435120e24f84829503070c1084a7f8966122c1ae4a7d8522092253dc3db035129e61148a7786960d7253ac31d068129ce113835c946f0e7451b843c94e323fc0bd83c094df08a4488401f81ca038c00f805088e70edc1a58473073929b61da834d073929ae1d8804b02c529a6116823b00292456175891494cf04541b2498588f60a8a4c1c3a7087125be1918274858b0b8c16240d3930a260c069896e94cb00c400080350016048c0b244a7806200cc2534a638816109a530c41d058d25f601d825f12f9297e0fa89cc94b700dc018827494af045452ac34b06bd294e12f839c94a300dc019831314a1265609e825f13292946147830e949700040058122949300dc0198295061d27d6018803313e92916018803301c128c620c82e5085d))) (q (q (ReplayFast.packedGroup 6 0x4041b683ef177504064dc822106fe2a241d383ff0042047c0078101063a2eec45f88cd1432072a5e1c431177523e604c89bf11f22d8e0bb812e9683036c05c4995932a288405f4b2f82f60f12585c3ff04c1187e4e681f103c6187a060c0c101c52c060288a9380de19524dcc2210c6526560ec81e30595088604a837f074e0ffc0258221132a0c745dd83ef08620db4132815713710c3e0a3830d82ea0f4a061c317018509862188a9281870a74061826116c60c3a130c31717860c3413080c313c9088604a837f15120e9c1ff835106da08844ca8bbb117e0c7400881cb068a28661f488c1014e247c50e81c100ca27624dcc24d07a5265610c890783c22cca457ca8b139908861d38351012a0db40ab804b07fe0fcc1108439062e2c04131422187f2088244dc9cd03c22f2a04ac37f0129216e3e688af10b6265444d488f883e09f41fd4759949a2eea39dc6e508ae1c0239ac69903b61d62331c6d903b61e3232fc05b00b2080a32aca8d07a50aee348813d0e41025604a8023057601bc028819302d6247419189828c57108458546238c561994331864f0caa197c309819d15410aee04a83a707fe0aec48b821704e2043402e8a4d095d09f60cf827c85770e9c15d83d28597188c1dd8624857f076c30f42bb812a0e9c1ff82ba849b093421c42bb80462a340288323057601a4033820305010aee0118a8d00a20c8c1e2817b0503053421c409586d6025213ec1a1002905e60bc812e849b28640a6409580960e9c1ff8095122e085c190824d04c9086e0ec8ae884332cbc34f40f5830e04bc48e8438812b0e9c1ff873b02c20254190808b0872053448380e2812b0e9c39d8161030e008c025827d07fe091c009812f123a2eec21c80dd01be0c5c21a80230096091c009812f04320104544803104360c94140806b01ea025210dc21b05f20b3c19989b88437088c44782bf0432004c4f382cb05762d0410d42bf857e26ec39a880c857f0afc45d488f934a223a5a0c1a3013202cc166888f16822f2440483bb100d2d064478765117707643dc476591762a8c0f88ae88e77054c011804b04fa1ce61d383d28e6b22ec551873903ea1cd239cc73b07761ce239ac76507761d8a399cb410d490afe1008aa3096207c40f989cb0e6a2dac39942bb85760afc0594ae995d21ed2471c7c907761f0a3bec7bb03b61c3213ec3a704fa0f3c0b0427d874e0ffc0ba88e3028e019c13e801302e6053425782468ba30c844e38015010e0ac22ddc5bb03b207842dc45bb8ba216ea35ec77d03b61af25e7c3250969269645589a510cd025604a80b8979b26ec0f0885c812b072c04a80b28f2b1e543714a15815603824dfc421142903d617c809701ea26fc0ff488f911e10ac455488f896611dc447845710cd2f2e0f88686937f0b2c17c49bb901a1fb416a87d4934b0b544184769937e26ec10489a48d531aa40f081d90d211aa63b486a892df012c4b7476b863a038a355c76b0d552f2625a880c978f0c742564bc5864203a22b4c3230ad12f0e18b830a9783066c0cc872e977f076c3dc4a9b880e221243fc427040221fa2e8c1db0ba11c9635a86c705061c222e6c6a90e4a06042e644b5896a2a6a5dec1f314412eee18e84388fd71f4416987ea97731a545dbc34b14e50e8e09d825d07452ed61a5839c90f30a241438878899b07b42664b8d8816254a31dcb8d0c7525461db8951140d2066115881897670c941a14bb183ce1b4a5c9c05d06752da617a8918903308a440c47bf844e299a241c9f104290c161ce848306090d5620e83fb06aa1efa440c2d111012d961a58b64885310142144aa7954e0d7a2e7c223158d16de2e781e70b6d2d860f386e4891b0664208848c96b70ea413c4aa7891e2a9a4e8c42513a22952586cb690de9011e0238ab28c6718cc5b048a9961a2e4c454411982322d6a2d8c1170b61197632e81e70e292db65ad81e716d92d6e5ad860e96f70c8c5bd46398c7218225c6c1e1171918ee31d86a6975f078438a4bad86960e7a31dc1e70c752eae1a6841517530ed41b94ba78142038a10ec27d043a099a4fdc483073906be50181ae8c6b27ec31a86a0974b08a435649858c722612317c62f0d3127ee0f189fa974718b40f3869697432c6c1b2433980ba0ce2536c25d14d92b262038ac914d92e7e13d8262973b0a5c1fd4b9b876e2e0a5ccc25d044609ca5cbc3b7087d2e56141882a97270ed4450443d876e104421e4447880a111c5c34b6384f60982578c22513d52aae04c8aaa939f0a244e74851800a004c123444590a2109a05fc0bf16c50eb619183ad008e2bc20bfc17f17050a9e22282a69723066420581ac90ff101c38e4865911a0a24432485d8e161ad416a86d88e8b1d1416a8740905f2a2405842cf90ba20bc167485d90ba2194169881c905f0b4416a8822859f20bc167887e8e9f101420584070e9d2e3e2ff81e30d352e3630581e30d4d2e2e0378194971303a403680b293070ffc4c14b87876e2a6a563c32101160bb415b44a3958e128a5c2c32715352e0e4a882008c67079c0f08632860f02ec1834b81875a275a5bfc21704c9194e0f386528c73078431c4b7d81160ada5bdc3a909592de608c81170b652d8e5b186a896ef107c1ab83fa96eb0c9c43f4b7383d614da5b8c32115952dbe1fa83ed16dd08fe18f8047047e) (ReplayFast.packedGroup 6 0x19641af414f876e053c109817d17051d16245847706ca069c1544131820e04c239dc32111ad1bd6190808b1699128e25183ca8cbf122c24d89330cb32eb4088813b02c119461d78aa906d915a6025856884830ec4120464d83c22b52189c313124118be20d81c70c5d040e00d81028c93062c0c2806a8c8b122c1b2462f85ea10ba315c2eb067d0c3e58b88608527059c0b28185028d09de0208afc8437019403383c2830f00c401b8276823b09f431540f5812606fa036c06d00a1025e0798202807b0dfc01e4095851e0a4c50d403d812e025407a8187023600f4253811d0642286207fc265029903d604b803d012a0c841d383ff06d6059421c8a17123900f61bf8095007a0c8c1d38279012e0254317803d874e025404b803d02ce058c07f830e817f2dd4446403d812e025405f803d030e03d404b403d84360c7401e88bb1019086e04a83a704360c8c13c8097012a086c317c36b06460e9c1ff81870c470be421c461f80ce098c0a6421b812e025410d861f02360e9c18780f582360e9c1ff80f48c3f061c1d38165006a0ffc1b380cf11ca10e221dc353019d0f3e0388962843700f418b831d079e086418e821a861f0c3c0b14187874e05940b3836d030e0d4c0a3440f88422e7203dc08300f50f3e4d2873b161d02fe04b8095074e0f3c009836b017d0f3e04b8095074e091c002811d017d0e962078a9a83371b6422b86f4817f05940b38187028d025e01e80bf079e025c166819b012a0e9c1ff83a517760be41f8892a874b025c01e83a50875112e0ec85f488771d5416a862e849b1fac16882d50fa508c601780b2812f0dfc1ff83a7087600f404a809713be27841188b490eb1025e1ff83a708762f0c1d3803d0896066c01e83a707fe093404b83d289430ca419f428183b61e2204bc097050110ee21d803d017d033e1d380ce887700f41bf8b5f04321d944ca843b0c3d125e0ed875a879f00f4319419380ae01840c943a583c207640f185f4839b10e448180e483370c8418e819b007a2f320cdc31d007a0c8c190831716be066c05f414f83da273204bc65f129d00f604a83a707fe00f418e8bbb01ca03a404b890111a500f604a83a707fe00f41908439039a0e9c190809787fe10e41f782f9029e0db201ec095074e0ffc01e80970872053c0e6c18d1476084a0a7c0e501d22b2c2504097807a025404b83a7031a058c08d81cc812f053c04b42bf81da286a04bc323062e0dfc15f821103da025a15fc323062e070c15f862311550afe1918317057d00f604a83a707fe00f421c83ef06da0be607280e900662b2c0398901004e053410b8014857f2e4c0cdc19b129506be3ba82d50f19066e50384b308ee077432686490c8a11ac328418984ca0d4410b836c807b0c8c18b83a7012a04341bf803d042207b404b814f82a2217204bc14f031222943dc8659012e1c2a0c4c74b144100f604a803d10ba0e9c0868150812f2194429889f111a04f40cd809682a3079c15f403d812a00f41d3810d062e0c8c0a7c8ab085612cc23b87af02870774476403d83860dfc01e83cf04262cbc0bd84be819f00140098b46807b0e9c04a810d06fe081c06781430e9626cc4d4898102a200f20a1c3a7012a04341bf80af17261d3c3a581ed035e084c0c4814312bd052e37f81db0f5904360c6816681bf05ec102409784be0e9204ac09507fe0e9c04b8321087210c41f780df11ce087c04a83ff074e0c8421c814d07de0db401188e7021a2a5424b8050821b02541ff83a7064210e4544814d116e0dfc10588bd0296058450b88b881bf0ffc1d38097064210e450083f10642036c1b582b4812f02541d3889b06fe22d418b831d0646037c04b8023048e004c16583a71526043204bc3a706fe2a241b683f706a20d4c165814f042208540c48ab901720be44df80b1012e0812165c18d02c207362428212829f09945448145029e082c1e98b2f02f6019c0d2c1c30409053e1a38213079e2ae40e1814f01660b341658745034a07343a7c9cd0e972ba40ed81dd0c051d16311885b0cc9188e3a78425096611dc3d781dd0c4506960d281cd8cb217c4089870a834b1d3c10084b30cc62c3414484ab034a073434342cb932626ac0d7c1cf1295053e0e180a7123e053c4d2885d059606bc0f38658835f26943a782010e8a12c40cc81ae8597245c3a581f50f71053e4ae8967029e073c3dd414f8596053c0e785f48597053c0d381cf0596263a48fc9ad134a21744ac8957122e1964452813d0f71245e3a281f5129122d61d38a8907fe10e41f788bf116e0db448b814d041622f445a80e3014222c20a5c125029522d648b814d123e2b2c4f3804b028a052a44dc09515120e9c1ff889b063a2eec45f8a471601226e54483a707fe226c06f80db087222fc1f483f1015a2e9c46682c7059d226e1bf809515122c04191889b031a084c5be83a7152a070c1028067078a22d239dc4770f5e076c39d86e50d7e089436947af8f2e1ebc3bf846b0f112e4e5df870a96fb05ec558489b874e226a580c021074e0ffc21c8431117e2c0408f804b043e053447e88b89603038c565c013001e10c450d891f00ce22ce526814c9137008458046ab8d560784459421b8436226a50cc9c7159526e61908a0084430c845be409593720c7404a82cd0689040602c8b92812b26e404a83a707fe)) (q (ReplayFast.packedGroup 6 0x264405a81c3023e05244cb82091336060c07d813908a6116417f84bd03ee07e40ed82010b990826104899a8dbf027c0548998853b006c36f429b88620fec14e829b00291b7e07e8a3e8d9b052446c44718036048a128c47104a1111620384448d7300840914565967607842b246a583be076c29a439d90fa229a0c1c20903050d861a4811706c109a6134839c8ccb2484017460f83d2079c46a45a7822a045c30744518cca07ac2d3441d81de09ec50e8011149909ce13a8ab504e50a661a48a72819303bc064407585c6026405a8451001e0a6403a841d11f11a3608889488b2b072c05a4203840605b459b45858b2a0b542c24451813202d43a780190121060e0c1845101f50a36146892a82bf065c0af410787ee041a33ac89f114a2dac455456583d215922d1c1e90b451926575855d83b607a42ae45518aa21a0c0ef85268aa307a40ed85508c5f102c202874689531004254408d8506211a042c085011a0052314c40d0c51107620e895c8187003c061423985da08e2069c14901a5113e1d4844e8c5706343ac460985b62182265c1c309950e9621183a4821b0eac08640eb81d628d2165c3ab0595030e00180c289b3022c5e243a5880a0e92264c31b14b1124e0cf8b7687db0fb455d448792d6093c4b4447f84ae293a23ec17702650dde17688ea865b2c24215432b875612ba0e8c1d10e0d03561d5818d01aa043216cc32105b10bc61d4885a8473023411c82b2851704a408741d185160cac0e8872116d214c2145c1d10e420bc4192828b0e3e100c20b87230e2e21c41dc84c9090e0dda195c1d112821c820f8c2eb0e75074639182f1064a13641008aa3096607b4240868d03e21a9410981dd03a21824195864906620cb423e432b85e20c94197832b08fb1bbc4ff86fa88d70b542354419882e2462178c28b0e3e0d0426f831b0d720a0c36642dd85c20b0a145c79f051629d215cc22b16722c6c1ae42af863218aa145c2f10e4222b426c847f07a60a2c15786b905721b7c16886ef065e0cc416e849285730a2c1668944855f0a2c16682f10e420b4c16a86ef055e1b7a145c2f10e4223d4258847d064a0ae420c832d06620a2a15cc2f10e4223d4258847d064a0cbc195828b8dde1bec204828b05711066456847f07a613644f8841888ff0ecc23f449393e214c223fc72305e22f3c39042af915a0c6420082f10e420cbc1468723055e080439083250962272c50881ed0f5e10e220cc18f13090bc619282f108321c8c1c2871707161c3c23f83b306620cbc45684d916d21a940f18b1f0c1111fe1a4862f16d219d4352889b08b62812178c3850dde124c17486df050e0bc435c82cd064a1c5c506847f08ee0e2c41d870e89270e4435c849307161c3a249c6ef09261b344bbc31b0689124e1c287170692104c539848909260dd218ac2d5062922b61d588ac91eb281c39148ad91ea1822314c34d07760dca241c38d00790c7e18f82ae837f0b5c0dec3290685041e0de81bf02ee041a0d2c1db0c51035609081230756290a019c27f02f622b407980e512ee035401981a50905176e0ed85da92f71dec0ed86ba92ef05ec04b497384fe2cba456c317063a22b21e6c3cd0871085e13d821692df1ab44b3c22b0d5d258e1db8bac92bf0eac42d495d85c60b1a05fc0bf11550d7e245845f14f60d7a09ac427030204d24acc22b06b9255e1d88166842f085c133494f87da0fe40de494b831a083a11ec28d047925261d7836c8493092401180e892870b4459c493392a6248e1118a4e87c30f84491492f83ba1a1a492c3b112dd09c61388b7e81c303b4070492180b604b2234c10508d20592083c107025d247e0cf8b6f16ed245e07e892e9227010407440d3849607740f1867a81a3034406947378e6e07d43af48d783b6186230ac28b11ad092e0f081e703b61852084c26d04d225ca067c0130212033c125455b87fe156a0f9c1f103e61cba00ec01d005d0b7618e82dc921b0c7452c490387562992480c1ed172123b60308057006200d40cb816291cf0a1c16882a491cb0c6417388ea91af097c4fd8300917b0ec44eb446588ca06a20bfc3b702fd12b61d584ac91772d3c53b447384f209d4111825d08e522de04584a48f5310c43d448b5875e2432459c3af04862bd2027c16500de013a371c22b14ed167e371822b0da114062cf81170a01195e2e28703022a180a2f7cb1307250e865bc85ef0cad06c650181b0860b0c1412f83a107b22c62182c25f0609226e20a8372888b0d341da8444911b04ec5a1486582fa127a257c401095d08f618f823d055d047608e8014862b0894489430b862a0c2a430c28d0842249242dc40108622a5a063c311063a031a036c01700d91fae31085f5022e16aa3d7c8b3042e05321e1ca7905aa2d3a1cfc9e9050e27ca06cc3b7073d035613f83c281a3036406a80d088bb0c8415a42d9851a0b6206cc0d901a106e607e81b9128505d60ba814681a325ec068897681ab03544d143c382f60f0a228c45108b91e265158520896f0c6425b476588460e620dac1db0c4d05c60dc81b504190416082817102591d6e55c89e306d91d661d581608e9f026405b474b88620c5c2564659876e254c1348bb4899707f4106445b8932132a1b8c299058d07561db8405069a080425c849906e104fe0ea845b027d127e1a5848f093e) (ReplayFast.packedGroup 6 0x1f40c147338d36079c3184707849e088c53b85e08d43079459f456b967a15aa0cec199033919ee0f381d08c532c9401e45778c5215da31fcadb15a1021e047808711b517860f08aec8bbf1a04204867e8bbb1ad45db86c689f307a427c42d994ee088c1a5840b0bba0b642ef81d70d3d177e2f084090bbd17761a585dd03ae2ee434b45dd8bbe2edc2ee45e3822e069c2f088e70bc515a6399889a8a671ef42048784888b1c1c21f872687471c5c351419d833a19ea1bacb070d4103f620580fc85f31d9c0f083a30d5d06ee4e8834b117604ee088822306d103f61a683748187111409d81ba800b03f4002405b8662016a008c011018505a621a82f8819f059c0b48164802f10d400b801901d1001600280ce8413104c10443a3869629dc52a8bb70786088c08883690d81039e21180e686d30da41d185688a3f147c299873b0a6d18f64ea81d087af1b3c34b866d0e761b4a0f1c3c307ae18f2024c1e30aee07ac31f40278092009c13c477b84020c7c25c47738dc2076c3c9476983ba079c34742e785ce24c23b3cb230db51d8e3b187670d4d1d8e0ec8a868eb30784381454b8a961d840ed86a08e8f1fe447387ee8e770edc5de472b83a21a8c5cb871c8e47165403b80e28e0f2b740e8451d8e0e147428146ed8dba0b44376472185a2220a28ec1dd0a39143e0f4850e8d9b0b44374450583d21b34282456d90f20a8a1bcc37916a215b238fcb310d451c5e0ed81e10ec51c3e44088668ba70eac2e9862a8d13079c0ee868889e707a40f384f28c0b181427981e709e918160f481eb0b51031649480c50585050e0a1894c8bef17dc0ee81db0be517de30881e70ccd112e2e3824b8d12077430240d38496034c22585f683c707940f185188e0f07ac37dc1df0be91bbe11587e88d9b079c5ac46b98ba6058233ec62f0ceb182c0ee868e8437086c102466588ae1bf2310c7ef05aa1f5a2e3c1db03ce18822dac5b503ce171a056c0ad042117b650b85ec804b008401280e885bb026416e46078c0e077434546578d9e074412f86fc8c5f079c0da45db80b206522e5c5db0b9517b62f6812e8be308dc56345ed82d6058224bc4970d3517a63fb82d10fd9174e5a281628b570b6c11e454b83b207843444051862210e2001c00300a111d6175894488a7114c0ed81e70b55114e2dc81dd0b5111262d885c28673016419c4429902a0742208c1610d72058a1cec1db0f6106860ed87c081eb068407a437983ca07a435042b783fa01aa158c07d08b90a761158952851b280c5c8424f85ae0a32073c0e70f12077c073837883eb0854108894701e629d2073c0e708a6242c3bb87790696101412740e780f21d5407382b112160adc0fa829b053a0b340fc429d8816131c1928a85053a076c20486ac856f0adc0f688d307390ade15b8429064a29d21bdc825064e208a1adc04b06460392073c6bd15320ac407383a106b6076c35f86bb06f60b34045824886f707d4208435b86b6039a124c24900962f121adc0790ee9039e35e80e706f6076c35f86bb0cd607d41ad841195f607421adc2cd03f22172073c3a10eee1dbc3bd872b0cfa1dfc20881e9033208042a584b30962039c3b9835b059a0b440d78771065211d21adc49b081224443b682230ad209743bc83b71769039e240828907be1d141ad822304560d7c073876c863f0edc18f40e780fa039a15bc2cd035e1dfc0fcc1f91545039e19180e6849f093c33e42b18cd6076c395413d827a1122124c32105620adc14882488b9b0afc10943c98792174a2dec16102ca01bc0cb456381da038a03cc32103e2022c175833f00f2038a2adc1e90afd14b629681e903d617e2296c52103ce142a28ac06f00a5139e12f89c489cb125444d44bd88b2158c0f4869488b307840f2852088ab1f3c4a187d288a7076c35a413b827605f4535440f87b22562204cb6711bd0c1e08b88f081cf012c2b480e704ba0c1a1d0c3a107390f260ed85bc874307740ed85f8873b185c0f3867c86f7076c56743798a9607a433e43698762012c0b2431f888621941e542ff83b6074214ec1db0d5d0a6e0ed86b684db208440c883284b308ac3e8424f83ae174a117c22f063d08261a68ba883f30c9423a41f7875e12ba0ddc407076a128a0dcc04b12ad06de28a852d0c09060e19082b682e3126444d405b85c20d0a01fc3a10cad00b64168862803700b400d802f007e016c1bd89d8807f00b40c18171151225d400d802d030605c42368917133a093c1368991134200fc1e484e709ca0ea41e94171859a006c01680fd0cca00bc02d89d9083e0de448b805d00b2015c2ad809f036e024c04c8123053600541c0833b151e05c201fc997137a027c136803f130d060e3668183133e02bc4cc4183805a11b454481b9013e028c0528769131a25fc55789a682e30d0c16740fb88420b1c54f83f107f203ea09cc4090c5d04d61738319056d04764e382b481f7103c08e4085810a0aca016c0fd053a04bc034806500c22d8c55e8ab7005a096412b801b0ab6044436f8123071e0da41c680fb014606ec0db81710126026414d8015151e0cec26f81390ed20e7409a81378bd217b416885f0826b060409b8455139604d405f8674826b0e9409a41399016201c406880903aa203a07dc29d157a006c07e86df02460e341c781ab16c62adc01682590222)))) (q (q (q (ReplayFast.packedGroup 6 0xd2c4a9813b14a9030e20584270962078c061880683cb034c0c18423090618fa0c1c0fd0102060c07e80810ad6102c0c1842709662014245892314ed060e1708976810303f40c1808103ca0b842058b5f0c760d5421341e5810214240c1808101fa0b84205831d067e0c940f284270962272c5028b5e83cb108c486803d13fa102c5d182590c6906761a683bb113503160f08af9172e2bda040c2190102102c21384b113961aac5cb8762810306741d7840b0432109c259848108ee03f40c182e108461b0c062829d0ace07940f081d90aca14a4040838d05aa116214ec29d049d0b0616a89f8833b03f40c182190816109c25982d9058206740f0840b084e12c44e582d30da62e5c36742d38816109c25889cb0966122c37182d3172e1c4216cc48b13fa1c1a160c219030603f416082d90ace159420584270966122c37185e085b3102c21384b1139612cc24d848b05c20c74486833f064a281417c82d310ae29e440d42d38816109c259848b0dc62eba160c3ab0432060c07e89fd049e0b4c14ecb7f05b103161888329018905c65a5834d077605c425c421985820b6c07e818305c2102c2b38565053a0dd410c84bd05aa089421284b308ee115c189828313910c4e20584250972126421181cb12760dfc4c18377062207a434e421987060e3420584270972126410c429d8ace102c14e42c183060b6c07e840b08460c4c486803d084e0b84259847709360b041e183550fd21fd4401846b0fb50f0e3f987d90fce11ac40043558962272c5d9843c83c7078c3f942c186520a54160835483c71a9c40081e310250d56260876314da0e8a189c18305b6102c18987e30fba0f0c48687ce8627060c18e82db01fa0b84205890d048a09643f786210fae089419f8329173e139c3ff425992a6089c12c42db830603f4127822313fa2e341ba83af046606fc13282d9896e07fe0ff814c830718cc0c186a10ad6060e4838182833b07640f086808307060c07e89fd084626ec20582d9084e068c1c189fd084626ec25882db0d3e067440342db897212644fe877e85b3102c4028427069612cc24582d912b21f8216cca130d310b4e16d840b0626088c0f0895315d902064fc8081139d078e1a6828916a5060e48380d3030615aa0cec34d16a60a243fe41838816109425984770962060c07e81e3033a068c126828908ae0f7c1a683a307061d5411282a78d2e076c3ab424d8eba1a720d1c3af1615046e25c8499096611dc22f83ff00fa020c04482ab054a27e4111828507b2093421883171492236c4a481110236068c1aa8b270ad21a8a126c69d09c62c9c46d868c83c727f439a418381fa102c0c181e306ea159c204856483c7152c20584250966122c16c418381fa27f431f40fd849a03f40c181e3054e165416981e50ace0b4429342d3854e12ec16882d5121a1ac2153c497054e1ad42f886a0854f0b4c37440fd83c619342bb818303c6108c36180fd0c761cec5af40fd83c6060c2ee857701fa093421186c307ae129403e851f050e248c153451f8de21cec37944458816109c25889cb088a030c39543d78dc21cec37240fd8bba060c0f183d7049a147c1c685250816109c25984770c620dfc07e463183ca149c57885208a4b079429243d783c6060c2ee8577049a1b2c20584270962272c259847708460f5c36686310e761bcc35f8af10dc918c637886310dc11b3617981cb070611141df872b076a270a365c4230d87243401e43cf879e1a6e1b58a4e879f06e41e78a4e8c632bc435d40fd8816109c25c849901fa1b2a2f1c4230905177e544807102cd147e0f2851e8bbb078c0c185770b2b08c43264577849a2ccc0f144558be200f20c1c1e3030611540f085770dd60b4436d45778816109c259849b09160d2c4a989d3044604442bb82d112b21b0c56a8369171d15de56a84bb8daa0b4c357890d092f1b3436c445583c611541268ad488ab152c0c1840b03c6109c25981e113a2044445d822309360d2c0ec80d306d2177a126c1e103c506ee56387648307034c0f181bb0c9a0b34205808b00f2060c11189530eb106ee0f181bb00f219320ddc1e30c9a1d6420584270966126c24581bb1176088c0f08ac70bb9086612681e904321a9a1bbc5770add078e0f1863e849b15cc5d5856e84332eac35141f1863a03a402284a503e20bac53e818283c708642058427096611dc0f1823106ee11541268497063a038c211803d0462093406980770816108c1d784a51226165425d87d30ff60a0c3ef44bb88ee0a1c4f484bb162916564708b0489770d1c0ce84aa892f102c21384b308ee01f447384bb0fa61a6c111822503ce1f7c527863088ab0c7421182f30e4601f4473849686ef1cd4118c31d01160bac1bb80e3030601dc1218b890461078e20584270966120424582190f12178c399859503c6129406941e3849a11dc0f184548b2b086418e840b084e12cc24584810f12178c39980e300ee108c17985948e67102c21384b3093611dc245807d0e8e239c1a58a7714aa08ac3ef813b0e65178e10c840b084e12cc24584810f121fbc20584270966122c52a84770bc61a623c4c31d03e2022c1758915050a038c0c180bb044629dc3ff8bb306051dfe1c687f307062eac3f844558fde1fe43eb8af10fc5078e23b848b0efe078c22a477f8fba2edc3e847678446) (ReplayFast.packedGroup 6 0x13f42818bbb0512222419d888685470e0c1ae40d98a06138c04281b5075e0ffc11c8189081610942588a0309fa2eec1bb83af010a020413b84c501b20a8c1c1884105062072151c423072e0efc16c825312d9036611184250966126c23b83af0546115c1ec82ab109221344a8888d01b10aae1118425096611dc22b82ab0846069c189838305062092189c397077e094c18989b28a0702140da83af07fe08e42718189081610942588a0309fa2eec1bb840b084a12cc0cc8503044625241a3834f0956102c21284b90932141414488628a0b226444a819d11250c26184884a8a07102c21284b308ee218c22b888a89fb24040a64375896611dc3d184570f1906be0d7838306e9139e1d7835311b6011414944e389c606d2272c1db03e5138e0d18084897b076c30e41b58472079c11c81b50102076c0a1814f0c4906d61bb81b504710dde2f1808486ab079c47942cb8d96021211cc40b05960214040837706aa074439283830471115633286e086ab0ebc13b81d107fe2eec02883ef03120d544a4814d084e13140f684b11192272c32b825f124e1b4a1bbc2cb06ed11162fd81dd0cfd10f630081dd0d090dde04081d10286053c33a43558dfa053c38042cb810a108c22a808108760b2c1bf81d110fe12e40a1860709320672180c2cd126105c64978602810b0c04042817108762b5c16583ce82e30214180843b15ae0b2c1aa81710a090d560b88301010a10ec56b82cb097905c656b8085060210ec0b882cb0a3905c65728301010a05c456b808506020e342058425096607a42588a0308ee0e9c1ff83551202234a1aac1e70a1610f4112850c82e30dfc16a81e9071a16042c181710b090c06324830106aa0ddc0f4866d03a207a427183ff075e0144337825f088a2b24339444587060a0c33543778a8e146c29e850507fe0ebc028854104be0ddc564854486ef0e0c141853a86ab0d5418081e90ce10d562a1830186ee07a404283010816109c25c84990b26161c1aa8383050615ea180c3770816109c25981e9088a12e424c847707fe0c042c781e7175614342c683af069e0e0c02889490af21624111837a86031e7c1bb840b084e07a425c84991756076c2ac834f07060ddc20581db03ce07a422285071292088c21384b3090211dc1ff83af00a20a0c2be828908ae097c1668bb3060111161bb81e90b160ddc205842703d212e424c859b175616641c182830afd0dde1bb852b03a20ddc19d81df09ce1114363437783a20ddc19d84fd03be139c0f581df08462a741d785f486ef13940e8840b06760ddc27ec5230a5e0a0c1c1852086ef088c0ef837709cf0e0c3454377884e02140f584b308ee0ffc27385fb0d5a0ebc16a805106ed139e21381eb0966077c0e8848108ee0ffc2fa83af00a20a0c3598289139e035c15444e5810a0744360833b0dba0e0c14186ae89c707ac2f9443d879e07a40f38051087913060f481db0a7110f622b851086ef1b0422b86c486a314b416a83ce851b18040f58528810b0a3411b843d075e25241fa835106a6021211cc70906761c12042c23906ee021225fc1e909f912f65ac85f2810b0bb4042428d887a2b5c23a84bd097e063410981ed0982102c213828d096113060f48542897f12f425f847503d2162a25fc4bd08ea156c23a84bd050607a42ce44bd88ea2b8a25dc1db09ed11661e1850c887b116421e86fb0a0511660f3851c888b0a0c35a443d88ea07a4289440f822625f2204c60f0a390f5e2118396879f143c5ae43c383d607a42fd4127942e049c2de42bd8842043c0a08343057a025c0e0431391522222029c053151a0c4a1bdc2d508ad057e01a803100ae01840af4377806a013a1bac7b306761ed21aec78f0f221e4c19d872c860b02f418243558b222eac29f433f8a661e4219dca6316ae2eaa194c34b0cbe1392189c51507a50b4e472839684db0b4c136430988ae210a026ca9300990be61a4837283e71e34168879a83df07bc0f9873684ff09fc19d42db91c61f3216cc2d910da15c20f7c7bb101e07bc3a642d990ea21bc439404f809e0582169c2d310d20894114885485a7089c114884480a310c402840198032276a160c2270452191a135c435086210cc0a687af05810966198832f13e10426084826b131506560b6819483e309640f842c184f2098a10dc17b04350ace1bd883084b320d412c429d876e0ed44424259906e20fa118c3b511dd01a603484be843308a45d0883a83e30c2441e41e5842a08444a3816d0bb5078e5ab84268397122c24d8a7717322ed20dec08b03e1060e4fe8230810302040c1866903b61ca20c1c1e103b2199a08dc2ed046e0db41fa82b281fb122c23b835d018b0f641544081810210a2061c40f0e89020606980810306102c06184270962272c06240818186020407e811b0b56060c0e5890705c206f20e5c40b084e12cc0f084b1139611dc252844500fa0e0c0e586e5172e1b820e5c1cb172e1afc160870083971bf416086ba8307072c28485e30305072e04080c30306108c314864c8307034c08dc0810186193420589330a95030e069863f01fa079406182e10816078c21340c381020c8c0c180c3086222d2061c11b01fa02040f28183084616ac06183831376072c1e7411b881603f404081830432109c166811b094908662d5873483c71d8c1aa86aa8277)) (q (ReplayFast.packedGroup 6 0x1d410084b3091617ec2fe85a9010a24340604075840212cc245860500ea079c0f4807a80eb080425980d7091601d206bc201096611dc24585fb0bfa250c04280110bfd030e00a8a09002a1a22027c453028600542258405009e079c5b281d0809f013c0a88602818308ac01f8364809f013c00a80290b6e02e610084b30c0a16d405b81e70b8216fc1808b66816f122c2d685a90b5e02d611580c2810f0f643a2404f809e02d41758931010e079c5b9408785d624c404340b5809e005432e85a7016e02d45338b6104562ec205bc6130c96193c205822b12e102d624784b90137109c0f38678812f122c0f3809706c9021e51c8518809f00a400a82010966122c02780870d12079c533890d012f025c5d286c0812f1efc4b34087809e282410084b3121a021a049c22b06c9021e2458087010a190416a8a6e810f17f4321811705820d92042c22b062a0d9408b85f8809f013c10084b3091606dc0f3807594ce07ac1e7822b0a45013e10084b308ee122c4fb804f079e0bcc03d81e9078601d44a18311094217fa03dc4fb141e0d9203ac201096612040f483c3051a08ac14480fd01ae0c0c19284de809f08042598351079e29bc296402980f21022011c13302ee083a00ec17b042500560428015005202dc1a78949075e0e0c01188b304660ffc03a8189003a177c0fb814d117e290445c402380520d3c05b8949075e0e0c1bf8015010a214420f80cf004605d402781610082065c519812b06f901d62188a51051e223a014c01d016a02dc0148237094e021a014c01d016e0ebc05a8015010a030401480b7075e030400a8085024e02d40af807b059a01d4049809b047608b413e8a6911b6043c0a080968137108404d8370812721f42f4870f03c202e203dc0c1003a02dc1d780b5002a021406c80299292057c09383ef116a25241a983eb07ee0fd41d7802911b6024c03d81c101ba12140b240d9816e007403a822301b1025e04c82c3012e2aaa06cc1a301b210aa060c38d016901d600e842301d601d404582d280eb007405b8107010a03ac08d801500ea0b341a18325074a109c25889cb0ec60304355407593ea0ebc18e80fb00e9030625a8871170e1c8416c4075824e25241a983eb07ee0ebc01488db0106024c0608074805301140448028824f049c2f6411b802a03ac08382f306860c943b186ab15a610a207dc099084208ec11689f504fa0bcc1d783ff06ce0b1c07d81270579041e1eb80eb8d96007205bc01501a502d600e842309060e5a03ac1c1090a24140b0401d95ae00560078383001e00542f8801c802b021400e800f121a01d405a83af002a07b411c817d0346041c08d822301d60e9421284b3097212c423b8443139602da08dc3af03860db43ad83eb06a603d4149803109cd02de1d280b708ae27a42b6887b124e21da083c1c307fe0b8c2108099030601b401640eb90fa1c3c0f981db017307440ea86ec816f0b641e58772816b0074007890d02e101d61c6800e803b003c1c1800f003a02140e18075075e102203ac2ed046e0ffc08d836d07d601b404f825a80db0fd41f78106805b095c1b6401d847205f4042800f003a0e3400883a50c92128c3cf82d905a20a7200ec409001e0e0c11c818d02fa007420284070b421c7200ec42509721e7c3248443029e0f2c1da823103be1f1200aca81010900460e18074801f00441668085084608e405a803d126200b41d7818b153a00740da8243046602dc01881530ba2003c00a402d80220b3405a8423007a24c40428039084600b4187814f134900e60e1808b09b201b405c4011816a08e40428423007a00e40a383af03162a7400e801101d500562738015033e0e5a05bc0b7072d03ae0e1808b137203ac0584011875e2a74119824307fe10c40088a51051e139c4478396811f0c8404780e88007000c541419b829a082c45f4039884602d401e823902fa0ffc0a383af03162a7400e822310a2086c149803904c2066c3be41af83b61eea0cdca07096611bc23b819b12a206ba10dc3af07fe2eec028816904e203c60a6891d01e222c20a3c423016a00f411c817d0cfa050c4a8810b86aa074200fc31d003d02d611c808504de0d3c204818b12921f1c05a80b7875e05941a78949083e0ffc14985c9123a086c08540b588120ebc137834f129208e40c587c702ca061442881468033026405a82e1003202da137c239084610240c6839682eb107c42885c902ea0df20cfc19f051505160a2890f123d02d617080b4847328f4042421b855a10e20dac2cd059e060e0e1874e816b026405a40d98306076c1ba408581b2021433881db0e5d0216042808107fe0c741658239036a0ebc21c827703120fbc0a689490436131445f84c311d108e606c8085034617da0dac0d90bed06be0e88b9503b61e120cdc02d061209bc451825f111505c60a88170830712cc23b819a81b3102c042823901b2060c2718151075e062421384b1140613f40fb4087864225240438650830702140c180d98472102c04283ff036a0ebc271818901b20a8c21384b1140613f45dd81db035d0a8e1bb84e301b20b340428239033224c401683830556076c15142ab9146222c550889c81b306d41bb823901b225241a782ab03b60d72155c40b084a12cc11c8199036a03644a4834709560d3c1ff83af09c6062404284b11406) (ReplayFast.packedGroup 6 0x12cc2458067011e088c044408f86420ad404a80e280cf004c045808101f6023c1ac8121059a10ac259848b0972240c19080670ac62b340a681250112088c15a8b6f023904961d5832108020ecc1e6849f085104861c3824881f70d64090802901a502261b28a7702220744014804183c2045c2f2401385e202240a288dd07520c841ac8a5b0102004c02084a901f60e1c0a68a27117e06cc48e40fb96e209c426c40138802004c249812901f6099c1de837c81f70534492812501f505161d4832108020d641f883f9047e296c04089c70252051410e837c828b0ea411f832114b6271c1f88401124a051407dc12101f5054617b882e827305cc482816280db0fac036412f8762012c19181cc800b0e9c3ad8005025d00461708931002104ce37f85350c1a1b4434881d105760c12008c475002104ae08b8218822b11242d881150c01049e1748a0a823707f4108411984521b02085c6a50d2207a42af40eb81d618340ee869081d7079c0d240a18e320742022c40109b226e4022815702462b2c26580950925023e022808e8137019403383c4810300cc04040838e2e1c7a020c0eb0ba100fe1918ab301ca020c15f4033812e010401988b7007d01ee08a84528067025c020803f00660f941f788bc8067025c020803f00960c8c072803301da03dc4a38a6a8067025c020803f00960ec404d803308460d6408582cd00f60284106818508d217bc588892481430c8c25283b101420f9c1f082c682170e6423f810b119a232c45e410b84a6293a04dc04b064603940c688d301ee29aa044c3a913d900fe019810b007e12cc100809b0cb500fe1ac848b007e2952023c089008d03be50d8083156501ee2728496806700cc09580408067025c0208977150a0b34192803300f610ac259848b03ce03bc52a88f281df0d6408c87eb098e04ca019c04b11a600cc558407b812e01044bb82cd0cf21094259848b150a0ea44fa832303a207d40e58a7711820ecc11180ef07a6049c22740418052044404b8041059a054403d811b012e274c4fe813882370f5421384b306be1d9c322407b82a201ec0ed878302a200a4088807b03b6046c1ea8427096602d43c6411b95de046a0a8c041059a00a408880970cf2109c259848b06ca088c1108029022219e421384b309160d9402082cd012e24c4363822b0db101060148111008210ac259848b06ca0544111809706b206ea0a8c02902220d6421584b302a22a9c1ea81db0916295419f415380262c0a0a8c029022210ac259848b01f329540e8407b812e0d64020807a803f03bc53a4003803e000c50d404182a206340148213022207b4020877d040212cc258848b140629540e88b910e9101060a8818d012e084c014835912060c7401280d500822ac407c8a7482a30d640908028812f025c56b414783d2140206cc0d9009d025e0a3809701b1051e02780978812080425c809707621e7c18f8649012e05061d880b882570d64095413383b61842095c4c90ec9049e13d89f08237274c205874c821f08a41bd4097812e07a404b80fd0222077c31e840b0ccd025e08780fd0222025a087c51b081603f4088863c820f08ac15440fd80522b5a00cc59703d21c0a008c0110032085207dc357033d03ae148822e81cf06342e940d781ae039206eca8302b62eea06bc0e900e60afa04bc097084e12cc24580c194aa1e7a04bc40b098102160428ad8810f077c27a403983d212ea014c029010e06bc01c402981ba025c00a80c10051025e06e80d7010e00e414081db012e1e5a06ec087007203660f481db0ac1035e0438039002a0682043c039002a021c1ce82010966122c0ed85d710d61ed2060c2e70379021e06080868187076c3c04087810e2b9a05bca550f0902d624580b4810f00e400a8475010a021c0ed81e90a99021e10084b3091607a40ed854f09ee2b141158086810b076c0f48556807300e4386808500720054369871500f21b9404bc22b06020cb2042c039009f14dc0ef8692807300e4014804f016e030c0e880850d8e0804259848b14ee088c24d834b176e025c56386ba810b0804259848b010a1b1a061c0290072013c060c0b7002a01ee211807a816f00a40c683ab042607b4457404f840212cc02781d101821b1c24581d114ee0d2c05b40c1840212e41d580b9831a2a2c24f40858dc61b62027c04f010a074205bc49b0c92025e1db8268810b053c324404f875618ac08685d9009e12dc2e488b8809f063451e8015009e148c0ef867e809f2b7c18a822b01ce29fc1c3867315621a2c1d98a5e807300a402780150e0600e400a842300ea01ee486839880eb063451e404f802a1c0c00a86c90052005401c804f12620bcc38882830d6d013e18e862b11a62a540f680f7118207e201cc01515b100a60a180c3009e01d401481e711ae01ec0f385b30812079c10084b30916076c08b8365044e00e430b407b80f2079c22c84f303ce0804259848b022e0d7c1b281e900fa088c11381350a1500a603a80c300f600a42e282010966122c52b81d0805300a403a407b8052180a01cc2ed007101d602782010966030c00a807503ce02dc0f382010966122c0ed811706ca186c115861880eb0804259848b00f601d404285bf01821702042c201096607742458a670d0208ac222407580f601d410084b301720454486809680f7))) (q (q (ReplayFast.packedGroup 6 0x46640886ef0fe9044e4b7822702310416177801482032ca40e840ff81ce10f2079c6fd03b61eaa076cb2d1655039e0f384bc812b025423840d185ee005200fc31d01ca007c54140cb80961d42064c47b1671016602c842a818f0bd400a40c58d2e076433f40bd83b607843ab40af829205c2052c1fb056d023e18c808f0c120b5c11e824f037e2dfc0ff88b4811f18244fe808e812f257c0c685cc812b290c0b3408f8aea025c1bc407f802a2b5a03bc0c30d8901c60828ac102c101b64ac83d9020d01ae08b822b03521184231848f018901960cc84150361018e45c8061802e017202cc03508ea01642a8805905a22b8202cc3010069015e0e288be80ab06045cd4053863a22d2028c32301c62acc5448b4102a20b9403b404d87c6032c21984351596023c0ab81cd01da10c4164812300c2187a024c1e109f100f6218800701fd00ee14d8776806b135c017c1db09b9008e1a68a52804300bc01183fd004207244ee40238f62008c20d803480471a1c2eb80810f72008c1c287b2806b008448c402f8d0e07843af40238e5e10545e0811716aa1ee40178467004606b2017c1171259008e0f681ef02e207244a5402194621e6c16682f705de1dd4331802300421ecc23c8499005e1ec41c587b704121ed2017c22904a100861668663050e0a9403e802080471a1c3ba86630046175a010c5d7039228c400a80210f360bdc17787750cc61a1c011802f006311f44da402f94621e6c00a82f70eea175c0e482ef0cc61a1c01187b308260b34018832506720e7c4c48225045201fc4b087830f6215541d6802e806300843dd81fb14621e6c00a81c905de198c34383fd006228f44e083270f460984548815b07a22e2a018c55500fe2622010ca310f36005417b87750bae0bbc331868700462a040104023870204ac3d84021839226d4560820c802b07245058419136a2b04011400f80ce2952006c83b16360a62005c14f03a100061ff83a700a20002004caff03a100161dd819d08b610fa000c001000a0084004895b06fe074c21d817880130084000837f074e0f4c0b5800512b5000600082ae800b00141d3837f00122384236865480130e2c0108015000a2a2400083a7068211d41a18a75015602bc00484c50bbe279c02c80c701a213fc29a8517022626ba004c00106820d0c05780a5086a0dfc1d383ff06da0fd41f5806d026226d2002c4df000300845cf800101e60534002833d13050016000837f01360e9c1e9800106fe026c032805500420d1418c8005136d0006000827f00122ac41d3817504fe0f4a004c38b00120dfc07d8055004200041d3848300a6003419280c90266002c1a681db0f421eb430a8786801b000413f837f01350026004800d063a015419284b5009100360108b9f0002040400a838d11c201c44c14009871a0dfc010801500020404470817302c61ce404d827e800300041bf800904b20e9c109897307a5002e42c88970f921694330803b017a25e2004c00100c60cbc19883a7031e00241bf865480130e2c1978331031e1b0c01083a700d60c3435c400180aa00845cf8325074e0ffc01a8001001a00c402b838b071a00bc01e800b02ca01c421c84b7067a091c00484b5090e13a2005c021173e0e2c1c6800b074e064c1bf804d07a5002e01e8057006a039c01880010016047c00784ef09d613c426884db099e103c26a405580aa02540bac17507160e3401e857482d705ac0024055871602540ba83a706fe03ec1ff81771776063402a82da82ef0ecc1c68021173e0e9c0a680f30716080c1bf80fb007a0b6c558805482eb0e340108b9f002a05d4236807082eb0ffc0b1818d07822b5a0b1c021002a0ffc1d38bbb08da0dac4c1833d090e14b204ac3b30e71015622883bb03be1692010c38b0d862a1418d83a707fe00841bf805108720f841f883ef07e6015404a821702c5008618d83a707fe10e402a802082e710c410f807080c70e2c241850880c3015445a404d80c2018c1e2402187520dac1bf8b5b004201320b1c3a904ea2a4c13940f186460ec407840a18cea028439382010962272c34781750dfa12d452f8b85064a19dc38482dd0de102863938201096611dc0b981630dc205d405083830d760b5422a82250d9e00dc324417582e60ffc384876900a20ebc30541738e121c440b986f102c61b841688aa5096611dc0ba883b0d7505d60b986f102c61b841688711154a12cc23b8b3909921b3a0b9c7110e121d8c0198011838600420b1c4750e11057e4a981d0828b101c0f18372824b0c6c18e80fc824308540ca82108123101c048411d892e1c2a078c04b08e501ce1ff8b8080e3053448e88fd117d015621a83af00aa01c41b5815504f101c602a85c907e60fbc1f483f1075e025411a85df117101561f78241086200dc1d7807302ca01541cd827100e203c2039c91d0036231a01bc69b006e0c8c1ff804b075e12941ad8073008e236c311836c806f00dc49240fb81f61f0a062c36308f60312084c31d021a009406a40fb83b61c6a04ac3ff06da10cc1fd4091882a10343a940098002002426784eb09b613b4048807f0211023e012811e800f001c463805d951200bc02e8a2f04d5022659a81d080cf044401440458d62076c3b840138102107c009808101f60d6403380450051019e009808b01f60d6409082cd0856) (ReplayFast.packedGroup 6 0x288c0a68b1100450036066893908620fa41f8800d0162233c0e181c90252037c16280be803b10d421980cf15960392009c435002628f41098a2d117210d4218821301ae05540038a3d042a0094219805d0152038c05d8acb1446017c208801d00b20e0c45488fe8027055c02680e4801b10c45cf819a800f0c744a08079121a007c006804704da001c01481c3147a046c09481590025011e00f890d00f200341228941008e0e6200fc90d063a22d40d1801f1512231a022c11100521c4c2cf81170089011e01381091512230a021c3a9001500ae1d5802a807f121c12d800480630bd44a0807e80570184130402780c20f02010c061117900660308102802701840e6400b80c210e2003c0810a96002c00380330b8d002e005801300660062009c00700660684002800b002604342118027018a0082013c9b9012e0e62010c061000a002c50384b308ee004c019876507560984427866308d6000a009c4230096011c06a83988017041c005800d063a004c03e87510252084c0f68a291545004e083800b040212cc22f800d000e00cc0ed873100ce2c9a006c061063a0ec406588bd00960d6c0138acb0246033a005c00700660682003c06100661d9426b810703a2092c1e081090862001c544804b00060994464825f0d91000e076800b00060724006802b0042004c0028283111500ae005894101110086010807700160224001801303921384028803f03ca036c1ad40218016000c0e4800d89c20e1401840038112002c00980ed002e000c039800d0186002c0098003001a0d64002828303b60322006c0890016004c0768017000601cc1c580050dfa0a0c362400380060dbc044800b002603b400b8005072a2dec00686f70d8a089c14c849108f6008436b89eb0145008600580ed024e00d2006c00b0112004c076801700060dbc1ca8b7b03b61e943c0800d0f160cac073400d801603b40018013000a003451887988007002c001838501fd000e079800b00060e0407f4003820a0184044800b002603b4001802b078e005c0e2811b042a03740988020802f071400a8057002e289c108402b80c2071408d812e8007002c1e380ed038a022408d800300860482001c0ed00160714044811b00560854541806f000500ae009808d0009004e00580891282004c00580d10ff900861ac80210017004c005824c802707640f086848017052c48480a7001600ac079814b014e00cc03a81128017047c005814b014e00cc00884b30916022408080290222295444a88911092004c05a885e820304540a580a700660044259849b0916242420280890276040208fc1150016052c053803300ea1bf208ac14b014e044e08980328017002c08f4113802212cc245811514aa194c07c400b8016052c0538033002212cc245886b165103fe37c81db0f4d029e08280ff0226002c0ed80a68017052c0058908814f052c4848113075e022405380611776053c3d440a7811200dc423814b1212044c44481d50506029c443411f8b86076c2ea411380b203ca082c7a503b61bda078c283000903be114800481931e941c587aa814f0e0c00240a394621b9a044c08903b62c72044c55303d21a12030c8c5126e028c47b40458bd608ac2f3403b814e2552011c37d023d001600280ef018e1d52002c04501de0ff426b81e9000a09842bf400589ae03bc002875503920e0401d83c9020a045c518841707fa0acc199893d1362292c55f8153053e040c4b2400590522a6401180050742018454a875480c3071c0774023800a0dbc1d083bf03e203bc0228023178e0e5401b81328047071c49f400586de00141df81f1004601844684023808a03bc59080ef008a2f1c0448005019212bc40b836f03e2242c4158825069a008c26b8663093a0a2424640c9808a1d2c077408986de00140f8804501de1d0c04480c9178e1d02064ca7100790016077800501920c943ce8740819303bc02283a10e96001439f890b01920eec1b7838b00760d24038840d146e097c48e8b7b0e79001648580c9077603bc1b783a1071600ec022807106520014031818d178e1f52064c0ef06de0e841e4838b00760114038874b0e86209c031832b103e0a2418381d0811325ec48583a1006e03c401d40458eaa0f241d083af007603bc2198437095a0ec409980ef002a0b3416f82e9008a02241a5811310d6076c248876f01921db2089c0ef002a0b3435682b90d5d03be0778113153103be35e812b01020044259848b0d7e20f40778a548227051409586bd01020044259848b011229dc111840509360e8409d86ad022619644bd8b7107e20caa0a2c12b0d7a02241a5840503ae0f22095ca9902560e8401d80370eaa0164099c4dd0263076c392412b807604c435e81d1000225ec1e486bf00aa04ac34a41318076076c3bc800112f61d54095c6bd029e242a077c1170791031616a8662817b02f4062404393de010c077412982ae00a2086cabf005100760b7801c820f00cc04240df917e130c01e4059831a28f402c409b9512043202cc3af031a0f4c1bf809b01be234a015c3b906920512008c0590c12041c04c81c3002210ac1668427080e100c1008423134a22845308ac306e20a5414b894f07da0cdc09489e50056060a083c2010d5501ae115811700d60f6c1ee83631636041a038cabd00e1047e1c980d10729)) (q (ReplayFast.packedGroup 6 0x660098019005a0d840328488805b0c1c08b81990542119200fc02d01e2007a017c47509ae11d4017401b83c2006a012c03f004900460088025804a00d601d8034804b0104012401b83b6006a001c003074500261c580088093000c041404780061c5a022c0030a95010e00180d280831104004403f944a002201dc2f5001100e600188068067000c2b7403180061d5a016c0030fc100ae00185728053000c4094025885e0022011c0030c6d007e001880a803b000c2a4401b80061ca200bc0030ec100561c780088023071c004400d80062b5a003caf3000700240e480090062006c5728003000e00bc00d4003842208540b68003143e2582001c009042a0f4400a842d00220e1400e80170236000c00f802501ea00340118960804b02744b040239512285200fc009042a06442708015014a25840558a44803b002410a84e102da004400a820512c22a2405580e08037002406384d68027002401884d680230344004400f87020022005c3890013006c004800f0036076c008801c8007000c005400d85f6286a001c31700050026007801d000e135a000c391003a000400d4005800a0e1400d4005800a0e140004005870a0072000c18d001e08540008059002600340108245000a00ec01f400580b20eac002809a800300245588387031a08540e1805900020ecc1d5801f0cbe125404882f88027004c007400180021c4a00fc00101f5007600086a880370004075400f8002042a004c00100110016544846d0129000601a80050002036400080070d5500160a18001801e0014000801d00361e7a00ec55d0141006e0a78ad7000b003c000801900360074003890d000a1d8c003842900aa0a0c153401d921a006c00e82010962272c2028019000a008c47d80551736249c14184cd0c59006e00c801b003e008e0bf867a803f006c00780370032007c0a788fa803f18e402a84d28037003c0008037003500760078001003718bc050400f8036003c042401b801e152c0078035000e112a00cc5bb0032135c22985b9000e021a00cc5bb03b6114c01c8011800e1372007c081002212cc245801b001e007c07e400f81020044259848b001e00641908023003a03e41af807d00520574074401d822200942148081002212cc245801d001e2edc53b85cf0009008e01183f1095e003a014c00f01020044259848b003a29541b280f90446089c1af81e1000a01f409a80251011008e040801b005603f4007808b0052003c00d802b01fa008c00884b3091611741118a7700820742015c023002212cc245800f02220d941118b7115ad00a600884b309160d94111800f14aa008c07c835f056214c2011c0110966122c007801b005204441b282230046117407c807d06bd008e00884b30916006c014801f8222030200ec02d00660044259848b003600a40888a55003d004e006832a801f020400d8359002212cc2458477003a008c007802b008601b44a18093034e004c3414043805600b600d80bc8057008c00884b308ee122c015806d0456256404983d5034e057a015c01b0052006c00884b30916003c08880b6804b006c014400f8046007400884b1139612cc24d801b001e0094202802b005a07643f38927039e258a016c1d90fc900ae00884b3045602d40af4025801e1f2c007801b002212cc245835914ee076408c400f85fe0044259848b0036003a011cae100322bcc0038662803b0044259848b0046044452a801d0851008e00e8011096611dc0118005004a000c0878af2804b006400d802b01f9008e00d80fd121a00d200fc2ff0f09007603a80188037006c00f801b0046007404080110966122c012401f803e008e00e8081002212e400c81410f3d006e040801d00360044259848b004600b4435879e805b007400d8081002212cc245801907620d6425f8a550ef6051a012ca550a61008e00e801b01020044259848b0b96045c52a85a2803f0074024801a803b006425280190036020400884b3009601f41af8111003a008200dc081002212e400c83b103a2006c05c808103a200641d880a10ef600440e880190966122c53b822301f2044424d834b06d2013a00dc081002212cc24580f90222126c0e88019069629dc111836915ad006601180d300660044259848b14aa044453b82230036126c014801f015e079c52b8019089d007e0698033002212cc2458a5506b21fac0ef84fb006a006c0698033002212cc2458a55022200a41d48a7704460c8c0c3804314ea113c498844d04f6107405280ad0ed5006e0698033002212c44e584b30936122c0d582070036007c011834b14aa04440148b6d080a0edc2238963124e2ed4192813f04ba0f7c14282fd0616000a011c01b11f5007e00d862703b6028200dc0d30066004425981e7091601ec07c401984ba04f42dc4013806a034c02d8423011e0264170842114ba10dc21a8125063a23b455f8153107202cc00d80190bb204e4556400d800e10cc21884350006004c00681b902c228f4109821500d203dc19b826301c602a419a400d918e004c00e804b08660fbc544802d086a003407180a901a202ac4dc809f00fa001c1f483f1025224ec16387130f2a214c09b806b02390036009801d009606340c283ef08660fc40038939019a003454480d10dea00b400f81c3123609540228934803f2b2c1f783e9025a) (ReplayFast.packedGroup 3 0x400780090091000600981e1005e01140038009000203bc00580028003000402180050042012c25281690dbe230a002c01303d2076c00e40018002004c0ed80308003000407880090026002c023400180120014000800b00510006000800580260044002803503d224c401540058012004c002800d002a009c0f38022802b002400981e90065004600f8009000a00e2006c0110049002600d80090032004c0ed80168013010c006801b06de002400a83af006e00440164025804a00f2016c07100c6014c00f401b83c2004a00cc02f000e004c00c80110035)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17187 : (runProg 6 (evenMask 217) (s17187,get4 s17187 0) p17187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  intro h3 h8 h15 h28 h30 h40 h48 h64 h76 h80 h84 h90 h93 h99 h104 h116 h117 h127 h128
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s17187 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5629,(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1602 u93 93) u127 127),(R u126 (R u121 Z2997 121) 126),(R Z5200 u90 90)⟩,⟨⟨(R (R (R Z461 u2 2) u9 9) u12 12),(R (R Z5801 u48 48) u127 127),(R (R (R Z461 u2 2) u9 9) u12 12),(R (R (R Z461 u2 2) u9 9) u12 12)⟩,(R (R Z2024 u99 99) u104 104),Z3735,(R (R Z5330 u90 90) u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z6236 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2316 u46 46) u61 61),(R (R Z4920 u84 84) u127 127),(R (R Z5396 u90 90) u127 127)⟩,⟨⟨Z1200,Z7033,Z1200,Z1200⟩,(R u116 Z2694 116),Z4997,(R Z5534 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5670,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1706 u99 99),(R u121 Z3060 121),(R Z5229 u93 93)⟩,⟨⟨(R u76 Z575 76),(R (R Z5846 u48 48) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,Z2145,Z3823,(R Z5346 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6452,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u126 Z2393 126),(R Z4940 u90 90),(R (R Z5413 u90 90) u117 117)⟩,⟨⟨(R u121 Z1277 121),(R (R (R Z7277 u11 11) u35 35) u99 99),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2743 u54 54) u61 61),(R Z5050 u127 127),(R Z5557 u93 93)⟩⟩,⟨⟨⟨Z287,(R Z5710 u48 48),Z287,Z287⟩,Z1757,(R (R Z3234 u61 61) u64 64),Z5247⟩,⟨⟨Z626,(R Z5996 u4 4),Z626,Z626⟩,(R Z2236 u99 99),Z3875,(R Z5363 u90 90)⟩,⟨⟨Z1050,Z6572,Z1050,Z1050⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z4958,(R Z5447 u48 48)⟩,⟨⟨Z1393,(R (R (R Z7751 u28 28) u35 35) u99 99),Z1393,Z1393⟩,(R (R Z2873 u117 117) u127 127),(R (R Z5078 u84 84) u90 90),(R (R Z5576 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5770 u48 48) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1920 u117 117),Z3568,(R Z5308 u117 117)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6080,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R u76 Z2275 76),(R (R Z4408 u93 93) u117 117),(R Z5379 u90 90)⟩,⟨⟨(R Z1124 u94 94),(R (R (R (R Z6841 u4 4) u28 28) u35 35) u99 99),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R Z2584 u52 52) u58 58),(R (R Z4978 u93 93) u127 127),(R Z5515 u93 93)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R u121 Z2949 121),(R Z5117 u84 84),(R Z5601 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5634 u48 48) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1614,(R u57 Z3021 57),(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R u76 Z477 76),(R (R Z5819 u48 48) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,(R u57 Z2089 57),Z3775,(R (R Z5334 u90 90) u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z6256 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2334,Z4924,(R (R Z5400 u48 48) u90 90)⟩,⟨⟨Z1217,(R (R (R Z7130 u28 28) u35 35) u99 99),Z1217,Z1217⟩,(R u116 Z2700 116),Z5004,(R (R Z5541 u93 93) u127 127)⟩⟩,⟨⟨⟨Z87,(R Z5688 u48 48),Z87,Z87⟩,Z1726,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5233 u93 93)⟩,⟨⟨(R u76 Z586 76),(R (R Z5851 u48 48) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,(R (R Z2161 u46 46) u58 58),Z3833,(R Z5350 u90 90)⟩,⟨⟨Z958,Z6484,Z958,Z958⟩,Z2428,(R Z4944 u90 90),(R Z5418 u93 93)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z7485 u80 80),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u126 Z2812 126),(R (R Z5057 u84 84) u90 90),(R (R Z5562 u93 93) u117 117)⟩⟩,⟨⟨⟨Z292,(R Z5728 u117 117),Z292,Z292⟩,Z1761,Z3373,(R Z5261 u48 48)⟩,⟨⟨(R Z649 u93 93),(R Z6008 u4 4),(R Z649 u93 93),(R Z649 u93 93)⟩,(R Z2240 u99 99),Z3883,(R Z5367 u90 90)⟩,⟨⟨Z1076,Z6600,Z1076,Z1076⟩,(R u57 Z2509 57),(R Z4966 u93 93),(R (R Z5490 u48 48) u117 117)⟩,⟨(R u76 Z1439 76),(R u40 Z2888 40),(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R Z5582 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5777,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u40 Z1925 40),Z3579,(R Z5314 u90 90)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z6172 u11 11),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,Z2280,(R Z4512 u127 127),(R (R Z5383 u48 48) u90 90)⟩,⟨⟨(R u71 Z1158 71),(R (R (R Z6856 u4 4) u35 35) u99 99),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u116 Z2590 116),Z4983,(R Z5519 u93 93)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R u121 Z2954 121),(R (R Z5150 u48 48) u84 84),(R Z5607 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5642 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1655 u80 80) u94 94) u128 128),(R u57 Z3031 57),(R Z5208 u93 93)⟩,⟨⟨(R Z491 u90 90),(R Z5828 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u121 Z2117 121),Z3782,(R (R Z5338 u90 90) u93 93)⟩,⟨⟨Z864,(R Z6304 u80 80),Z864,Z864⟩,(R u126 Z2377 126),Z4929,(R Z5405 u90 90)⟩,⟨⟨Z1228,(R (R (R (R Z7195 u11 11) u35 35) u80 80) u99 99),Z1228,Z1228⟩,(R u116 Z2709 116),Z5016,(R (R Z5547 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5692 u48 48) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1744,(R u126 (R u121 Z3156 121) 126),Z5238⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5964 u4 4) u11 11),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,Z2185,Z3858,(R Z5354 u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6524,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2434,(R (R Z4948 u90 90) u117 117),(R Z5425 u93 93)⟩,⟨⟨(R (R (R Z1365 u11 11) u19 19) u28 28),(R Z7528 u28 28),(R (R (R Z1365 u11 11) u19 19) u28 28),(R (R (R Z1365 u11 11) u19 19) u28 28)⟩,(R u126 Z2818 126),(R Z5065 u84 84),(R (R Z5566 u48 48) u93 93)⟩⟩,⟨⟨⟨Z296,(R (R Z5734 u48 48) u117 117),Z296,Z296⟩,(R (R (R Z1842 u4 4) u35 35) u52 52),Z3472,(R Z5285 u48 48)⟩,⟨⟨Z653,(R Z6028 u4 4),Z653,Z653⟩,Z2245,(R Z4184 u84 84),(R Z5371 u90 90)⟩,⟨⟨(R u30 Z1093 30),Z6672,(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R u121 Z2541 121),(R Z4970 u93 93),(R (R Z5505 u117 117) u127 127)⟩,⟨(R u30 Z1450 30),(R u116 Z2917 116),(R (R Z5102 u84 84) u93 93),Z5588⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5783 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1957,Z3656,(R (R Z5320 u48 48) u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z6192 u11 11),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2285,(R Z4716 u117 117),(R Z5387 u90 90)⟩,⟨⟨(R u71 Z1167 71),Z6893,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2634 u35 35) u52 52),(R Z4987 u117 117),(R Z5523 u93 93)⟩,⟨Z1557,(R u121 Z2959 121),(R (R Z5176 u48 48) u84 84),Z5612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5661,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z1694 65),(R u121 Z3047 121),(R Z5224 u93 93)⟩,⟨⟨(R u76 Z529 76),(R Z5836 u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,(R u121 Z2125 121),Z3789,(R Z5342 u90 90)⟩,⟨⟨Z882,(R Z6340 u80 80),Z882,Z882⟩,(R u126 Z2386 126),(R Z4936 u127 127),(R Z5409 u90 90)⟩,⟨⟨(R u57 Z1239 57),(R (R (R (R Z7250 u11 11) u28 28) u35 35) u99 99),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u116 (R Z2718 u84 84) 116),(R Z5037 u48 48),(R Z5551 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z5701 u127 127),Z247,Z247⟩,Z1753,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5243 u117 117)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5980 u4 4) u19 19),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,(R Z2210 u35 35),Z3862,(R (R Z5359 u90 90) u117 117)⟩,⟨⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52),(R (R (R Z6544 u28 28) u35 35) u99 99),(R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52),(R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52)⟩,(R Z2452 u127 127),(R Z4952 u93 93),Z5438⟩,⟨⟨Z1384,(R Z7627 u19 19),Z1384,Z1384⟩,Z2830,(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z5570 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5748 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u116 Z1864 116),Z3515,(R Z5296 u48 48)⟩,⟨⟨Z663,(R Z6052 u19 19),Z663,Z663⟩,Z2270,(R (R Z4300 u90 90) u117 117),(R (R Z5375 u48 48) u90 90)⟩,⟨⟨Z1115,(R Z6797 u4 4),Z1115,Z1115⟩,Z2560,(R Z4974 u93 93),(R Z5511 u93 93)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R u57 Z2945 57),(R (R (R Z5111 u84 84) u93 93) u117 117),Z5595⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5793,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1976 u104 104),Z3712,(R (R Z5326 u90 90) u127 127)⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R Z6208 u11 11) u35 35) u99 99),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48)⟩,Z2289,(R Z4908 u84 84),(R Z5392 u90 90)⟩,⟨⟨(R u71 Z1174 71),Z6931,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u116 Z2643 116),Z4991,(R (R Z5528 u93 93) u117 117)⟩,⟨(R (R Z1578 u15 15) u23 23),(R u121 Z2963 121),(R Z5196 u90 90),Z5619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5631 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1603 u93 93) u127 127),Z3018,(R (R Z5201 u48 48) u90 90)⟩,⟨⟨(R u76 Z467 76),(R Z5807 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,(R u40 Z2042 40),Z3738,(R (R Z5331 u90 90) u93 93)⟩,⟨⟨(R u65 Z847 65),Z6240,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2318 u46 46) u61 61),(R Z4921 u90 90),(R (R Z5397 u48 48) u90 90)⟩,⟨⟨(R (R Z1203 u8 8) u23 23),(R Z7058 u28 28),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,(R u116 Z2695 116),(R Z4998 u117 117),(R (R Z5535 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5673 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1712,Z3071,(R Z5230 u93 93)⟩,⟨⟨(R u76 Z580 76),(R (R Z5847 u48 48) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,(R (R Z2157 u46 46) u58 58),Z3828,(R Z5347 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6460,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u126 Z2394 126),(R Z4941 u90 90),(R (R (R Z5414 u90 90) u117 117) u127 127)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R (R Z7297 u28 28) u80 80),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R (R Z2744 u54 54) u61 61),(R Z5051 u117 117),(R (R Z5559 u48 48) u93 93)⟩⟩,⟨⟨⟨Z288,Z5714,Z288,Z288⟩,Z1758,Z3335,Z5248⟩,⟨⟨Z632,(R Z6000 u4 4),Z632,Z632⟩,(R Z2237 u99 99),Z3880,(R Z5364 u90 90)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z6576 u35 35) u99 99),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z4959 u48 48),(R Z5450 u117 117)⟩,⟨⟨(R u76 Z1426 76),(R Z7765 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2875 u117 117) u127 127),(R (R Z5080 u84 84) u90 90),(R Z5579 u93 93)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5771 u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1921 u117 117),Z3569,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z6092,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,(R u76 Z2277 76),Z4440,(R Z5380 u90 90)⟩,⟨⟨(R Z1126 u94 94),(R (R Z6844 u4 4) u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2585 u54 54) u58 58),Z4979,(R Z5516 u93 93)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R u121 Z2950 121),(R Z5118 u84 84),Z5602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5635 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1637,(R u57 Z3022 57),(R Z5205 u90 90)⟩,⟨⟨(R u76 Z479 76),(R Z5820 u48 48),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u57 Z2095 57),Z3776,(R (R Z5335 u90 90) u93 93)⟩,⟨⟨(R u65 Z854 65),Z6260,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2342,Z4925,(R (R Z5401 u48 48) u90 90)⟩,⟨⟨Z1222,Z7146,Z1222,Z1222⟩,(R u116 Z2703 116),(R Z5005 u48 48),(R Z5543 u93 93)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5689 u48 48) u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1729,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u76 Z587 76),(R (R Z5852 u48 48) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,(R (R Z2162 u46 46) u58 58),Z3835,(R (R Z5351 u90 90) u127 127)⟩,⟨⟨Z961,Z6492,Z961,Z961⟩,Z2429,(R (R Z4945 u48 48) u90 90),(R Z5419 u93 93)⟩,⟨⟨Z1341,(R Z7492 u19 19),Z1341,Z1341⟩,(R u126 Z2813 126),(R (R Z5059 u84 84) u93 93),(R Z5563 u93 93)⟩⟩,⟨⟨⟨Z293,Z5729,Z293,Z293⟩,Z1763,Z3415,(R Z5267 u127 127)⟩,⟨⟨(R Z650 u93 93),(R Z6014 u4 4),(R Z650 u93 93),(R Z650 u93 93)⟩,(R Z2241 u99 99),Z3884,(R Z5368 u90 90)⟩,⟨⟨Z1077,(R (R Z6632 u35 35) u99 99),Z1077,Z1077⟩,(R u57 Z2512 57),(R Z4967 u93 93),(R Z5492 u48 48)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5085 u84 84) u90 90),(R (R (R Z5583 u93 93) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5779 u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,(R u40 Z1928 40),Z3610,(R Z5315 u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z6180 u11 11),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u76 Z2281 76),Z4548,(R Z5384 u90 90)⟩,⟨⟨(R u71 Z1161 71),(R (R (R Z6865 u4 4) u35 35) u99 99),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u116 Z2602 116),(R Z4984 u48 48),(R (R Z5520 u93 93) u127 127)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R u121 Z2955 121),(R Z5155 u84 84),Z5608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5644,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R u57 Z3032 57),(R Z5221 u127 127)⟩,⟨⟨(R u76 Z522 76),Z5829,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u121 Z2119 121),Z3784,(R (R (R Z5339 u90 90) u93 93) u127 127)⟩,⟨⟨Z875,(R Z6308 u80 80),Z875,Z875⟩,(R u126 Z2380 126),(R Z4930 u48 48),(R Z5406 u90 90)⟩,⟨⟨(R Z1229 u84 84),(R Z7203 u11 11),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u116 (R Z2714 u84 84) 116),(R Z5017 u117 117),(R Z5548 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5696,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1746,(R u126 Z3197 126),(R Z5240 u48 48)⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5968 u4 4),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,Z2186,Z3859,(R Z5355 u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6536 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R Z2448 u127 127),(R Z4949 u90 90),(R Z5426 u93 93)⟩,⟨⟨Z1372,Z7563,Z1372,Z1372⟩,Z2825,(R (R Z5066 u48 48) u84 84),(R (R Z5567 u48 48) u93 93)⟩⟩,⟨⟨⟨Z297,(R Z5736 u48 48),Z297,Z297⟩,(R u116 Z1858 116),Z3473,(R Z5288 u117 117)⟩,⟨⟨Z654,Z6032,Z654,Z654⟩,Z2250,(R u3 Z4201 3),(R (R Z5372 u90 90) u127 127)⟩,⟨⟨Z1105,Z6708,Z1105,Z1105⟩,(R u121 Z2542 121),(R Z4971 u93 93),(R Z5508 u127 127)⟩,⟨(R u30 Z1455 30),(R (R Z2928 u104 104) u128 128),(R (R Z5103 u84 84) u93 93),Z5589⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z5785 u117 117) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1971 u104 104),Z3672,(R Z5322 u90 90)⟩,⟨⟨(R u71 Z751 71),(R (R Z6196 u11 11) u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u76 Z2286 76),(R Z4904 u84 84),(R (R Z5389 u90 90) u127 127)⟩,⟨⟨(R u71 Z1169 71),Z6895,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2635 u19 19) u52 52),Z4988,(R Z5524 u93 93)⟩,⟨Z1560,(R u121 Z2960 121),(R Z5193 u90 90),Z5614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z5662 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z1695 65),(R u121 Z3048 121),(R Z5225 u93 93)⟩,⟨⟨Z535,(R Z5837 u127 127),Z535,Z535⟩,(R u121 Z2126 121),Z3803,(R Z5343 u90 90)⟩,⟨⟨Z897,(R Z6364 u28 28),Z897,Z897⟩,(R u126 Z2388 126),(R Z4937 u90 90),(R Z5410 u90 90)⟩,⟨⟨(R u57 Z1242 57),(R (R (R Z7258 u11 11) u35 35) u99 99),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2735,(R (R Z5038 u48 48) u117 117),(R (R Z5552 u48 48) u93 93)⟩⟩,⟨⟨⟨Z267,(R Z5702 u117 117),Z267,Z267⟩,Z1754,Z3231,Z5244⟩,⟨⟨Z599,(R Z5984 u4 4),Z599,Z599⟩,Z2221,Z3863,(R Z5360 u90 90)⟩,⟨⟨Z1023,(R Z6556 u28 28),Z1023,Z1023⟩,(R Z2453 u127 127),Z4954,(R Z5439 u117 117)⟩,⟨⟨Z1387,(R Z7693 u28 28),Z1387,Z1387⟩,Z2836,(R (R Z5075 u84 84) u90 90),(R (R (R Z5571 u48 48) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5752 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1866 u99 99) u104 104),Z3522,(R (R Z5297 u48 48) u127 127)⟩,⟨⟨Z683,Z6056,Z683,Z683⟩,(R u76 Z2272 76),(R Z4308 u90 90),(R Z5376 u90 90)⟩,⟨⟨Z1118,(R (R (R (R Z6811 u4 4) u19 19) u35 35) u99 99),Z1118,Z1118⟩,Z2570,(R (R Z4975 u93 93) u117 117),(R Z5512 u93 93)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R u57 Z2946 57),(R (R Z5112 u84 84) u93 93),(R Z5597 u127 127)⟩⟩,⟨⟨⟨Z436,(R Z5795 u127 127),Z436,Z436⟩,(R u71 Z2018 71),Z3713,(R (R Z5327 u90 90) u93 93)⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R Z6212 u11 11),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48)⟩,Z2295,(R Z4915 u84 84),(R (R Z5393 u90 90) u117 117)⟩,⟨⟨(R u71 Z1175 71),(R (R Z6936 u28 28) u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u116 Z2646 116),Z4992,(R Z5529 u93 93)⟩,⟨Z1584,(R u121 Z2964 121),(R Z5197 u90 90),Z5622⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5632 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1605 u93 93) u127 127),(R u57 Z3019 57),(R Z5202 u90 90)⟩,⟨⟨(R u76 Z470 76),(R Z5810 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,Z2083,Z3756,(R (R Z5332 u90 90) u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z6244 u19 19),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2319 u46 46) u61 61),Z4922,(R (R Z5398 u48 48) u90 90)⟩,⟨⟨Z1210,(R (R Z7072 u28 28) u80 80),Z1210,Z1210⟩,(R u116 Z2697 116),(R Z5001 u127 127),(R (R Z5538 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5680 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1723,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u76 Z581 76),(R (R Z5848 u48 48) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,(R (R Z2159 u46 46) u58 58),Z3829,(R (R Z5348 u90 90) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6468 u35 35) u99 99),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2401,(R Z4942 u90 90),(R Z5415 u90 90)⟩,⟨⟨(R u30 Z1293 30),(R (R Z7449 u28 28) u80 80),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R Z2745 u61 61),(R Z5052 u117 117),(R Z5560 u93 93)⟩⟩,⟨⟨⟨Z290,Z5715,Z290,Z290⟩,Z1759,Z3337,(R Z5251 u48 48)⟩,⟨⟨(R Z646 u93 93),(R (R (R Z6002 u4 4) u35 35) u99 99),(R Z646 u93 93),(R Z646 u93 93)⟩,Z2238,Z3881,(R Z5365 u90 90)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z6580,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z4961,(R Z5466 u48 48)⟩,⟨⟨Z1427,Z7804,Z1427,Z1427⟩,(R (R Z2877 u117 117) u127 127),(R (R (R Z5081 u48 48) u84 84) u90 90),(R (R Z5580 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5772 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1922 u117 117),Z3572,(R Z5312 u127 127)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z6108,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,(R u76 Z2278 76),(R u3 Z4469 3),(R (R Z5381 u90 90) u127 127)⟩,⟨⟨(R Z1127 u94 94),(R (R Z6845 u4 4) u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4980,(R (R Z5517 u93 93) u117 117)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R u121 Z2951 121),(R (R Z5123 u84 84) u117 117),(R Z5604 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5636 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1653 u80 80) u94 94),(R u57 Z3029 57),(R Z5206 u90 90)⟩,⟨⟨(R u76 Z481 76),(R Z5821 u48 48),(R u76 Z481 76),(R u76 Z481 76)⟩,(R u121 Z2112 121),Z3778,(R (R (R Z5336 u90 90) u93 93) u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R Z6268 u35 35) u99 99),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2344,Z4926,(R (R (R Z5402 u48 48) u90 90) u127 127)⟩,⟨⟨Z1223,(R (R Z7154 u35 35) u99 99),Z1223,Z1223⟩,(R u116 Z2704 116),Z5007,(R (R Z5544 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5690 u48 48),(R u76 Z185 76),(R u76 Z185 76)⟩,Z1741,(R u116 Z3105 116),Z5236⟩,⟨⟨(R u76 Z588 76),(R Z5868 u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,Z2167,Z3837,(R Z5352 u90 90)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6500,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2431,(R Z4946 u90 90),(R Z5421 u93 93)⟩,⟨⟨(R (R Z1363 u19 19) u28 28),(R Z7497 u19 19),(R (R Z1363 u19 19) u28 28),(R (R Z1363 u19 19) u28 28)⟩,(R u126 Z2815 126),(R Z5062 u84 84),(R Z5564 u93 93)⟩⟩,⟨⟨⟨Z294,(R Z5731 u127 127),Z294,Z294⟩,Z1764,Z3445,(R Z5270 u48 48)⟩,⟨⟨(R Z651 u93 93),(R Z6016 u4 4),(R Z651 u93 93),(R Z651 u93 93)⟩,Z2242,Z3886,(R (R Z5369 u90 90) u117 117)⟩,⟨⟨Z1079,(R (R Z6652 u35 35) u99 99),Z1079,Z1079⟩,(R u57 Z2518 57),(R Z4968 u93 93),(R (R Z5493 u48 48) u127 127)⟩,⟨(R u30 Z1448 30),Z2908,(R (R Z5086 u84 84) u90 90),(R (R Z5586 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5780,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u40 Z1937 40),Z3611,(R Z5316 u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z6184 u11 11) u19 19),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u76 Z2283 76),Z4584,(R Z5385 u90 90)⟩,⟨⟨(R u71 Z1163 71),(R Z6880 u4 4),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2611,Z4985,(R Z5521 u93 93)⟩,⟨Z1553,(R u121 Z2956 121),(R (R Z5158 u48 48) u84 84),(R Z5610 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5649 u117 117) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,(R (R (R Z1658 u80 80) u94 94) u128 128),(R u57 Z3033 57),(R Z5222 u93 93)⟩,⟨⟨(R u76 Z525 76),(R Z5832 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u121 Z2121 121),Z3786,(R Z5340 u90 90)⟩,⟨⟨Z877,(R Z6316 u80 80),Z877,Z877⟩,(R u126 Z2382 126),Z4931,(R (R Z5407 u90 90) u127 127)⟩,⟨⟨(R Z1231 u84 84),(R Z7232 u11 11),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u116 (R Z2715 u84 84) 116),(R Z5020 u127 127),(R Z5549 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5698 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1750,(R u126 Z3198 126),Z5241⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5972 u4 4) u80 80),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,Z2187,Z3860,(R (R Z5356 u48 48) u90 90)⟩,⟨⟨(R (R (R Z992 u19 19) u28 28) u52 52),(R Z6540 u28 28),(R (R (R Z992 u19 19) u28 28) u52 52),(R (R (R Z992 u19 19) u28 28) u52 52)⟩,(R Z2450 u127 127),(R Z4950 u90 90),(R (R Z5427 u93 93) u117 117)⟩,⟨⟨Z1375,(R (R (R (R Z7590 u19 19) u28 28) u35 35) u99 99),Z1375,Z1375⟩,Z2826,(R Z5067 u84 84),(R (R (R Z5568 u48 48) u93 93) u117 117)⟩⟩,⟨⟨⟨Z298,Z5741,Z298,Z298⟩,Z1859,Z3508,(R Z5291 u127 127)⟩,⟨⟨Z657,Z6040,Z657,Z657⟩,Z2256,Z4248,(R Z5373 u90 90)⟩,⟨⟨Z1108,(R (R (R (R Z6757 u4 4) u11 11) u35 35) u99 99),Z1108,Z1108⟩,(R u121 Z2547 121),(R (R Z4972 u48 48) u93 93),(R Z5509 u93 93)⟩,⟨Z1458,(R u57 Z2939 57),(R (R Z5107 u84 84) u93 93),(R Z5591 u48 48)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5787 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1974 u104 104),Z3707,(R (R Z5323 u90 90) u117 117)⟩,⟨⟨(R Z754 u80 80),(R Z6200 u11 11),(R Z754 u80 80),(R Z754 u80 80)⟩,(R u76 Z2287 76),(R (R Z4905 u84 84) u90 90),(R (R Z5390 u48 48) u90 90)⟩,⟨⟨(R u71 Z1171 71),(R (R (R Z6910 u11 11) u35 35) u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2637 u19 19) u35 35) u52 52),Z4989,(R (R Z5525 u48 48) u93 93)⟩,⟨Z1566,(R u121 Z2961 121),(R (R Z5194 u90 90) u93 93),(R Z5616 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5665 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z1703 65),(R u121 Z3058 121),(R Z5227 u93 93)⟩,⟨⟨(R Z545 u67 67),(R Z5844 u48 48),(R Z545 u67 67),(R Z545 u67 67)⟩,(R u121 Z2128 121),Z3805,(R Z5344 u90 90)⟩,⟨⟨Z909,(R (R (R Z6424 u19 19) u35 35) u99 99),Z909,Z909⟩,(R u126 Z2390 126),(R (R Z4938 u90 90) u93 93),(R (R Z5411 u90 90) u127 127)⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z7265 u11 11) u35 35) u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2740 u54 54) u61 61),(R Z5039 u48 48),(R Z5554 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),(R (R Z5704 u117 117) u127 127),(R (R (R Z268 u2 2) u5 5) u8 8),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,Z1755,(R (R Z3232 u61 61) u64 64),Z5245⟩,⟨⟨Z609,(R Z5988 u4 4),Z609,Z609⟩,Z2228,Z3864,(R Z5361 u90 90)⟩,⟨⟨Z1032,(R Z6560 u28 28),Z1032,Z1032⟩,Z2481,Z4955,Z5443⟩,⟨⟨Z1390,(R (R Z7705 u35 35) u99 99),Z1390,Z1390⟩,Z2857,(R (R Z5076 u84 84) u90 90),(R (R Z5573 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5754 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1871,Z3548,(R Z5302 u127 127)⟩,⟨⟨Z687,Z6060,Z687,Z687⟩,Z2273,(R (R (R u3 Z4393 3) u48 48) u93 93),(R Z5377 u90 90)⟩,⟨⟨Z1121,(R Z6825 u4 4),Z1121,Z1121⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4976 u93 93),(R Z5513 u93 93)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R u57 Z2947 57),(R Z5115 u84 84),Z5598⟩⟩,⟨⟨⟨Z440,(R Z5799 u48 48),Z440,Z440⟩,(R u71 Z2019 71),Z3716,(R (R Z5328 u90 90) u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z6224 u11 11),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2306,(R (R Z4917 u84 84) u117 117),(R Z5394 u90 90)⟩,⟨⟨Z1182,Z6953,Z1182,Z1182⟩,(R Z2665 u99 99),Z4994,(R Z5530 u93 93)⟩,⟨Z1585,(R u126 (R u121 Z2992 121) 126),(R Z5198 u90 90),(R Z5625 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5633 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1606,(R u57 Z3020 57),(R Z5203 u90 90)⟩,⟨⟨Z473,(R Z5818 u48 48),Z473,Z473⟩,(R u57 Z2086 57),Z3763,(R (R (R Z5333 u48 48) u90 90) u93 93)⟩,⟨⟨(R u65 Z851 65),Z6252,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2320 u46 46) u61 61),(R Z4923 u93 93),(R (R (R Z5399 u48 48) u90 90) u117 117)⟩,⟨⟨Z1212,(R (R Z7121 u35 35) u99 99),Z1212,Z1212⟩,(R u116 Z2698 116),Z5002,(R Z5540 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5683 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1724,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5232 u93 93)⟩,⟨⟨(R u76 Z582 76),(R Z5850 u48 48),(R u76 Z582 76),(R u76 Z582 76)⟩,(R Z2160 u58 58),Z3830,(R Z5349 u90 90)⟩,⟨⟨Z954,Z6472,Z954,Z954⟩,Z2413,(R Z4943 u90 90),(R (R Z5416 u90 90) u127 127)⟩,⟨⟨(R u30 Z1305 30),(R (R (R Z7470 u35 35) u80 80) u99 99),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u126 Z2809 126),(R Z5056 u127 127),(R Z5561 u93 93)⟩⟩,⟨⟨⟨Z291,(R Z5725 u48 48),Z291,Z291⟩,Z1760,Z3341,Z5258⟩,⟨⟨Z647,(R (R (R Z6004 u4 4) u35 35) u99 99),Z647,Z647⟩,(R Z2239 u99 99),Z3882,(R (R Z5366 u48 48) u90 90)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z6592,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,Z2507,(R Z4962 u117 117),(R Z5480 u127 127)⟩,⟨(R u76 Z1430 76),Z2878,(R (R Z5082 u84 84) u90 90),(R (R Z5581 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5773 u48 48) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1923 u117 117),Z3574,(R (R Z5313 u90 90) u93 93)⟩,⟨⟨(R Z703 u94 94),(R Z6112 u80 80),(R Z703 u94 94),(R Z703 u94 94)⟩,Z2279,(R u3 Z4501 3),(R Z5382 u90 90)⟩,⟨⟨(R Z1128 u94 94),(R Z6852 u4 4),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u116 Z2589 116),Z4981,(R Z5518 u93 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R u121 Z2952 121),(R Z5146 u84 84),Z5605⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5637 u48 48) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1654 u94 94) u128 128),(R u57 Z3030 57),(R (R Z5207 u90 90) u127 127)⟩,⟨⟨Z484,(R (R Z5822 u48 48) u127 127),Z484,Z484⟩,(R u121 Z2115 121),Z3780,(R (R Z5337 u90 90) u93 93)⟩,⟨⟨Z859,(R (R Z6300 u19 19) u80 80),Z859,Z859⟩,Z2346,Z4927,(R (R Z5404 u90 90) u117 117)⟩,⟨⟨Z1224,Z7169,Z1224,Z1224⟩,(R u116 Z2706 116),(R Z5008 u117 117),(R Z5546 u93 93)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5691 u48 48),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1743,(R Z3120 u128 128),Z5237⟩,⟨⟨(R u76 Z592 76),(R (R Z5871 u117 117) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,Z2183,Z3854,(R Z5353 u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6512,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2432,(R Z4947 u90 90),(R (R Z5424 u48 48) u93 93)⟩,⟨⟨(R (R Z1364 u11 11) u28 28),(R (R (R Z7524 u28 28) u35 35) u99 99),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,(R u126 Z2816 126),(R Z5063 u84 84),(R (R Z5565 u93 93) u127 127)⟩⟩,⟨⟨⟨Z295,(R Z5732 u48 48),Z295,Z295⟩,(R u40 Z1829 40),Z3470,(R Z5276 u127 127)⟩,⟨⟨Z652,(R Z6020 u4 4),Z652,Z652⟩,Z2244,Z4116,(R Z5370 u90 90)⟩,⟨⟨(R u30 Z1081 30),Z6664,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R u121 Z2535 121),(R Z4969 u93 93),(R Z5502 u127 127)⟩,⟨(R u30 Z1449 30),(R u116 Z2911 116),(R (R (R Z5087 u84 84) u90 90) u127 127),Z5587⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5782 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1949 u46 46) u54 54),Z3620,(R Z5319 u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z6188 u11 11),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u76 Z2284 76),Z4644,(R (R Z5386 u90 90) u117 117)⟩,⟨⟨(R u71 Z1165 71),(R Z6891 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2613,Z4986,(R Z5522 u93 93)⟩,⟨Z1554,(R u121 Z2958 121),(R (R Z5172 u48 48) u84 84),Z5611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5656 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z1692 65),(R u121 Z3046 121),(R Z5223 u93 93)⟩,⟨⟨(R u76 Z526 76),(R Z5833 u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,(R u121 Z2123 121),Z3787,(R Z5341 u90 90)⟩,⟨⟨Z879,(R Z6328 u80 80),Z879,Z879⟩,(R u126 Z2384 126),Z4935,(R (R Z5408 u90 90) u117 117)⟩,⟨⟨(R Z1233 u84 84),(R (R (R Z7241 u11 11) u35 35) u99 99),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u116 (R Z2717 u84 84) 116),(R Z5036 u48 48),(R (R Z5550 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5699,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1752,(R u126 Z3207 126),Z5242⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5976 u4 4),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,Z2188,Z3861,(R Z5357 u90 90)⟩,⟨⟨(R (R (R Z993 u4 4) u19 19) u52 52),(R (R (R Z6542 u28 28) u35 35) u99 99),(R (R (R Z993 u4 4) u19 19) u52 52),(R (R (R Z993 u4 4) u19 19) u52 52)⟩,(R Z2451 u127 127),(R (R Z4951 u90 90) u127 127),(R Z5436 u48 48)⟩,⟨⟨Z1381,(R (R (R Z7617 u19 19) u35 35) u99 99),Z1381,Z1381⟩,Z2827,(R (R Z5072 u84 84) u127 127),(R (R Z5569 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5742 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u116 Z1860 116),Z3512,(R Z5292 u48 48)⟩,⟨⟨(R u30 Z658 30),(R Z6044 u80 80),(R u30 Z658 30),(R u30 Z658 30)⟩,Z2269,(R (R (R u3 Z4285 3) u48 48) u90 90),(R Z5374 u90 90)⟩,⟨⟨Z1114,(R Z6794 u4 4),Z1114,Z1114⟩,(R u121 Z2548 121),(R Z4973 u93 93),(R Z5510 u93 93)⟩,⟨Z1461,(R u57 Z2940 57),(R (R (R Z5108 u48 48) u84 84) u93 93),Z5592⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5792 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1975,Z3708,(R Z5324 u90 90)⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z6206 u11 11) u35 35) u99 99),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,(R u76 Z2288 76),(R (R Z4907 u84 84) u93 93),(R Z5391 u90 90)⟩,⟨⟨(R u71 Z1172 71),(R Z6922 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2638 u19 19) u35 35) u52 52),(R Z4990 u127 127),(R Z5526 u93 93)⟩,⟨(R (R Z1574 u15 15) u23 23),(R u121 Z2962 121),(R Z5195 u90 90),(R Z5618 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z5668 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z1704 65),(R u121 Z3059 121),(R (R Z5228 u48 48) u93 93)⟩,⟨⟨(R u76 Z574 76),(R Z5845 u48 48),(R u76 Z574 76),(R u76 Z574 76)⟩,Z2131,Z3806,(R (R Z5345 u48 48) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6448 u19 19),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u126 Z2391 126),(R Z4939 u90 90),(R (R Z5412 u90 90) u117 117)⟩,⟨⟨(R u121 Z1276 121),(R (R (R Z7274 u11 11) u35 35) u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2741 u54 54) u61 61),(R Z5046 u127 127),(R (R Z5555 u93 93) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),(R Z5706 u127 127),(R (R (R Z269 u2 2) u5 5) u8 8),(R (R (R Z269 u2 2) u5 5) u8 8)⟩,Z1756,(R (R Z3233 u61 61) u64 64),(R Z5246 u127 127)⟩,⟨⟨(R (R (R Z620 u5 5) u9 9) u15 15),(R (R Z5992 u4 4) u28 28),(R (R (R Z620 u5 5) u9 9) u15 15),(R (R (R Z620 u5 5) u9 9) u15 15)⟩,Z2234,Z3868,(R (R Z5362 u90 90) u127 127)⟩,⟨⟨(R (R (R Z1044 u5 5) u17 17) u23 23),(R Z6568 u28 28),(R (R (R Z1044 u5 5) u17 17) u23 23),(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,(R (R Z2503 u80 80) u128 128),Z4956,Z5446⟩,⟨⟨Z1391,(R Z7737 u28 28),Z1391,Z1391⟩,(R (R Z2872 u117 117) u127 127),(R (R Z5077 u84 84) u90 90),(R Z5575 u93 93)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5764 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1879,Z3564,(R Z5306 u127 127)⟩,⟨⟨Z696,Z6068,Z696,Z696⟩,Z2274,(R (R (R u3 Z4405 3) u93 93) u117 117),(R (R Z5378 u90 90) u117 117)⟩,⟨⟨(R Z1123 u94 94),(R Z6828 u4 4),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4977 u93 93),(R (R Z5514 u48 48) u93 93)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5116 u84 84),Z5599⟩⟩,⟨⟨⟨Z459,(R Z5800 u48 48),Z459,Z459⟩,(R u71 Z2023 71),Z3718,(R (R Z5329 u90 90) u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z6232 u11 11),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2310,(R Z4919 u84 84),(R Z5395 u90 90)⟩,⟨⟨Z1195,(R (R Z7018 u35 35) u99 99),Z1195,Z1195⟩,(R u116 Z2693 116),(R Z4995 u48 48),(R (R Z5531 u93 93) u127 127)⟩,⟨(R (R Z1601 u93 93) u127 127),(R u126 (R u121 Z2996 121) 126),(R Z5199 u90 90),Z5626⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17187 ok17187)
