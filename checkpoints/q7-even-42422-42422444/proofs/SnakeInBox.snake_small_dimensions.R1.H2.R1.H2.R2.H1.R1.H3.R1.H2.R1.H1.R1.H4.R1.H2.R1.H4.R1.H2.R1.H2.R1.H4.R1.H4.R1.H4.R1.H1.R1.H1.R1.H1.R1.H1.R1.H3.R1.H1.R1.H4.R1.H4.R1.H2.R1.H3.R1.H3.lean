import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s34129 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3506547) (lf 155659) (lf 155659)) (node (lf 1324087980348203014) (lf 13422477384) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14564270217) (lf 1103478675795738646) (lf 14564270217) (lf 14564270217)) (node (lf 13503516619794991923246) (lf 8191075027137100775446) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253969) (lf 1106006) (lf 253969) (lf 253969)) (node (lf 12953460911) (lf 1117009267364134996) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 6272523563778688778248) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 828759099599880230) (lf 16712130743) (lf 16712130743))) (node (node (lf 172051) (lf 981901273039798283) (lf 172051) (lf 172051)) (node (lf 12953559213) (lf 1035933474257289280) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608357357895706) (lf 909828288926007304) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227927) (lf 8781541999571487998020) (lf 3227927) (lf 3227927))) (node (node (lf 10478164982626875768844) (lf 7379562406379015110684) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 13624729795) (lf 1144040757645852758) (lf 13624729795) (lf 13624729795)) (node (lf 123709958062240) (lf 7969885229540465754124) (lf 123709958062240) (lf 123709958062240)) (lf 3490121))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 15704342614) (lf 11611234467) (lf 11611234467)) (node (lf 5436383245) (lf 1103490771094913056) (lf 5436383245) (lf 5436383245)) (node (lf 1958125) (lf 7305793441184017317910) (lf 1958125) (lf 1958125))) (node (node (lf 1695883) (lf 11543830614) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 1053968768185483366) (lf 1499191) (lf 1499191)) (node (lf 1098997070629994644) (lf 7453151213295266594824) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1007723) (lf 909828291207708714) (lf 1007723) (lf 1007723))) (node (node (lf 5838659603) (lf 136347495612427) (lf 5838659603) (lf 5838659603)) (node (lf 12953575583) (lf 8265096218100487585864) (lf 12953575583) (lf 12953575583)) (node (lf 794717) (lf 7674737322161552801800) (lf 794717) (lf 794717)) (lf 3440925)) (node (node (lf 4228128799) (lf 8043735265026314502172) (lf 4228128799) (lf 4228128799)) (node (lf 109964384813188) (lf 9371999958209550696550) (lf 109964384813188) (lf 109964384813188)) (node (lf 811077) (lf 6125012668180596998164) (lf 811077) (lf 811077)) (lf 3473749))) (node (node (node (lf 1122439) (lf 139647037456395) (lf 1122439) (lf 1122439)) (node (lf 1062952877763674252) (lf 864791195556511798) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14027448519) (lf 1103500667773452336) (lf 14027448519) (lf 14027448519)) (node (lf 1007699) (lf 7969714100451206758426) (lf 1007699) (lf 1007699))) (node (node (lf 3288604689) (lf 954863185621057590) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 9150485880549023481910) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 8191029983444245594120) (lf 66526963769431) (lf 66526963769431)) (node (lf 140203773386943) (lf 8781623053369664536624) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5972877321) (lf 1117015862219309152) (lf 5972877321) (lf 5972877321)) (node (lf 35738356162593) (lf 8634112164368642523208) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364418639) (lf 6493920523659648335884) (lf 69825364418639) (lf 69825364418639)) (lf 3309867)) (node (node (lf 14966579351) (lf 8634112140179386712092) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177416278150) (lf 1103486371437723656) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143526599) (lf 7969759133148945661972) (lf 131407143526599) (lf 131407143526599)) (lf 3318163))) (node (node (node (lf 352267) (lf 1008892084880637963) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 1053947877464555584) (lf 16040468655) (lf 16040468655)) (node (lf 15101206735) (lf 1103500669115629636) (lf 15101206735) (lf 15101206735)) (node (lf 1108019663920054450) (lf 909828290536620064) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812111379) (lf 1035933476472012864) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 8634112154473037873206) (lf 16644571321) (lf 16644571321)) (node (lf 136904298930389) (lf 828753600028393480) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178761) (lf 1071965575314260038) (lf 3178761) (lf 3178761))) (node (node (lf 10537361555) (lf 126454307012636) (lf 10537361555) (lf 10537361555)) (node (lf 869299194305118368) (lf 9150593983432754987092) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1144037465621381278) (lf 828750301761896460) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3522871)) (node (node (lf 106113677893777) (lf 116560447045686) (lf 106113677893777) (lf 106113677893777)) (node (lf 13490512069) (lf 1103464382010146836) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962059) (lf 8781532965983954173972) (lf 131407411962059) (lf 131407411962059)) (lf 3359083)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 100617059360931) (lf 136352864600136) (lf 100617059360931) (lf 100617059360931)) (node (lf 99740291233317385788735498) (lf 1103490770423824406) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 7969759134248457289750) (lf 16040943847) (lf 16040943847))) (node (node (lf 385031) (lf 15436144742) (lf 385031) (lf 385031)) (node (lf 12953460881) (lf 128654404042838) (lf 12953460881) (lf 12953460881)) (node (lf 12544200349672429731860) (lf 7674476113383164837896) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144050661371723958) (lf 909828290939273254) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 5704491029) (lf 1117009263874179083) (lf 5704491029) (lf 5704491029)) (node (lf 35738356211759) (lf 8265123235300205346880) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066907) (lf 1071957875511640072) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408153) (lf 7969930297422576746566) (lf 3408153) (lf 3408153))) (node (node (lf 103914386186389) (lf 8265006121918684200988) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235375299) (lf 8486511200076538052698) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 5682272796012252938260) (lf 1859683) (lf 1859683)) (lf 3342667))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 126458467762266) (lf 15772016811) (lf 15772016811)) (node (lf 1695823) (lf 1103490771497566246) (lf 1695823) (lf 1695823)) (node (lf 1958065) (lf 8781532967083465801750) (lf 1958065) (lf 1958065))) (node (node (lf 1433759) (lf 123156846141536) (lf 1433759) (lf 1433759)) (node (lf 65425170161703) (lf 1144042959756312682) (lf 65425170161703) (lf 65425170161703)) (node (lf 47834326425623) (lf 8781316786604770230280) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007277) (lf 7969903260431649685546) (lf 2007277) (lf 2007277))) (node (node (lf 47832447049751) (lf 139646433148939) (lf 47832447049751) (lf 47832447049751)) (node (lf 140200686117047) (lf 9371900862525073948744) (lf 140200686117047) (lf 140200686117047)) (node (lf 761885) (lf 7674755336560062316552) (lf 761885) (lf 761885)) (lf 3211553)) (node (node (lf 6375596059) (lf 9371900838335818137628) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 16443179131) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 7010456383720266088468) (lf 56631493189671) (lf 56631493189671)) (lf 3408215))) (node (node (node (lf 1122313) (lf 10470121500) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 981884785868357686) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 108864000188486) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 909828290133966874) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 981884783385329718) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 8634031089679745056822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901719) (lf 7231817306008113594376) (lf 8120901719) (lf 8120901719)) (node (lf 140203706269886) (lf 972881985465417790) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5972959241) (lf 1117021358502264843) (lf 5972959241) (lf 5972959241)) (node (lf 175926222913568) (lf 1008922871206690900) (lf 175926222913568) (lf 175926222913568)) (node (lf 105785658223678075989245982) (lf 7305577262904345001996) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244337)) (node (node (lf 6509830175) (lf 12886310976) (lf 6509830175) (lf 6509830175)) (node (lf 48933166964805) (lf 1103492968507588616) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892553) (lf 882806691967041556) (lf 1892553) (lf 1892553)) (lf 3490145))) (node (node (node (lf 1400971) (lf 1144000075715018763) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 109962706206792) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322158224) (lf 972886379418288198) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523817079) (lf 1071957877122252832) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570224147) (lf 1144019867529101376) (lf 5570224147) (lf 5570224147)) (node (lf 12819259563) (lf 900825484362317888) (lf 12819259563) (lf 12819259563)) (node (lf 123159866671304) (lf 7969741112153366380552) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178765) (lf 972891881070067792) (lf 3178765) (lf 3178765))) (node (node (lf 14698111123) (lf 900814493943660572) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 9371981933915436531796) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 828753600296828940) (lf 53332690018337) (lf 53332690018337)) (lf 3350935)) (node (node (lf 864779649745649808) (lf 126456051843126) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14564270279) (lf 1103473178103300116) (lf 14564270279) (lf 14564270279)) (node (lf 1071986469458690250) (lf 8191246162823429537812) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3506539)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 123159530176596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173398212746) (lf 972859991139221526) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 17114718439) (lf 882806692101259286) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370723245044590002182) (lf 15704612970) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 417811) (lf 1035947772606201946) (lf 417811) (lf 417811)) (node (lf 119311307530437) (lf 5903624711100845686792) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161176) (lf 1071957877524906022) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108525670533) (lf 119852807929863) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956063) (lf 8634085138372831739968) (lf 69823350956063) (lf 69823350956063)) (node (lf 122060489244826) (lf 8191210127429340741640) (lf 122060489244826) (lf 122060489244826)) (lf 3162395)) (node (node (lf 720662262378037388) (lf 900805693153017884) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 565315) (lf 8634112174264247173210) (lf 565315) (lf 565315)) (node (lf 7181492323) (lf 828744804740546580) (lf 7181492323) (lf 7181492323)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 126458870415456) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 972868787232243750) (lf 7449747535) (lf 7449747535)) (node (lf 15906513073) (lf 7969903249436533407766) (lf 15906513073) (lf 15906513073))) (node (node (lf 1187857) (lf 128654404042763) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 864791189785149494) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511405016791359471638) (lf 6272568599774962565128) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089087) (lf 972878686393663536) (lf 2089087) (lf 2089087))) (node (node (lf 100065692762246) (lf 1053962166686400523) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819292319) (lf 1053952271081717832) (lf 12819292319) (lf 12819292319)) (node (lf 53332690001999) (lf 8781587002582412951560) (lf 53332690001999) (lf 53332690001999)) (lf 3211559)) (node (node (lf 10805829787) (lf 1116978477548617756) (lf 10805829787) (lf 10805829787)) (node (lf 56630687883331) (lf 1103463281693196296) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911075) (lf 8191048004439824875540) (lf 16040911075) (lf 16040911075)) (lf 3359067))) (node (node (node (lf 900799099506311300) (lf 819740897712504843) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 1116992774689718326) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 118759604838488) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 8191327230915257237530) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 1053942377423388726) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 1035927976699150390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 8191047997842755108872) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 936856486981271620) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 11544002588) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 1144030862041071700) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862863) (lf 8191020978444014092300) (lf 140202833862863) (lf 140202833862863)) (lf 3391797)) (node (node (lf 53330676293661) (lf 14631141466) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964745) (lf 1103512759717183496) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 972878684514615316) (lf 1925227) (lf 1925227)) (lf 3391845))) (node (node (node (lf 86321394720901) (lf 12214919222) (lf 86321394720901) (lf 86321394720901)) (node (lf 1450033) (lf 1053952275511066696) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 1103512764549021776) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 8191237162221244547104) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 1053952271081603083) (lf 14161191059) (lf 14161191059)) (node (lf 104466222563498) (lf 8043735284817523802176) (lf 104466222563498) (lf 104466222563498)) (node (lf 1117015867454554312) (lf 7969759126551875895304) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326221) (lf 1071978769453793374) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236557) (lf 1035922482765021212) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 1008926169741606998) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738600517664) (lf 882806691430170636) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522881)) (node (node (lf 1008911880453079184) (lf 109964048269376) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14027399365) (lf 101165002874900) (lf 14027399365) (lf 14027399365)) (node (lf 1071985919098699946) (lf 8191327227616722354196) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3260783)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 163830319898634) (lf 139652204838996) (lf 163830319898634) (lf 163830319898634)) (node (lf 5436432397) (lf 1103492969715548186) (lf 5436432397) (lf 5436432397)) (node (lf 17114718383) (lf 972878684648833046) (lf 17114718383) (lf 17114718383))) (node (node (lf 1433745) (lf 100067101990966) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 1035951071141085280) (lf 1466531) (lf 1466531)) (node (lf 1098997070630109380) (lf 828743704423596040) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775325369) (lf 7969885243834116915238) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954848892909928580) (lf 123154631229526) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96114251527134608588390430) (lf 9371999937318829768768) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6241869909) (lf 7969876220142187741192) (lf 6241869909) (lf 6241869909)) (lf 3293467)) (node (node (lf 846764701413179532) (lf 8633977032190565351452) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 117111478853827) (lf 8634112177562782056544) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 7674521155976508391444) (lf 15504007331) (lf 15504007331)) (lf 3277139))) (node (node (node (lf 73735) (lf 100064618266635) (lf 73735) (lf 73735)) (node (lf 846773498580123788) (lf 136354877866086) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989319) (lf 1103489672657010736) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 8781623039076013375510) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 136350985707640) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 900819986804178998) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 7305586267904576503816) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093884496544902398014) (lf 7674737344151785357360) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1543675913) (lf 1035951068658057312) (lf 1543675913) (lf 1543675913)) (node (lf 140200551833775) (lf 8634058121173113978952) (lf 140200551833775) (lf 140200551833775)) (node (lf 52232909938767) (lf 5682263784414951669772) (lf 52232909938767) (lf 52232909938767)) (lf 3326247)) (node (node (lf 10671579287) (lf 8486511165991677591580) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 1103469878763061256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 7305631310497920057364) (lf 16040911047) (lf 16040911047)) (lf 3490139))) (node (node (node (lf 109960827576452) (lf 85770967367708) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449600047) (lf 105564659695680) (lf 7449600047) (lf 7449600047)) (node (lf 6510223433) (lf 1103500668712976446) (lf 6510223433) (lf 6510223433)) (node (lf 2023603) (lf 828759099197227040) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 1144014369366392843) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 9150566945342316298294) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288969) (lf 7453205256490795139080) (lf 6510288969) (lf 6510288969)) (node (lf 3449251) (lf 909835988728627270) (lf 3449251) (lf 3449251))) (node (node (lf 10404368998033136959498) (lf 116558702215196) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115557171361) (lf 9150566961834990714964) (lf 106115557171361) (lf 106115557171361)) (node (lf 1144037465621479630) (lf 828747003226963980) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3522869)) (node (node (lf 87046201075363972919820304) (lf 16644407416) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933703852041) (lf 1103475376589717516) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355992207350703931434) (lf 7969849205141493235732) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3539301))) (node (node (node (lf 702640716170477700) (lf 12885426187) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1369129474381430800) (lf 981901278542774356) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14295916691) (lf 5460866824533992112136) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 7969930276531855818784) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 116557292945492) (lf 12013756563) (lf 12013756563)) (node (lf 104465551409306) (lf 9150539929242110165056) (lf 104465551409306) (lf 104465551409306)) (node (lf 52232909840411) (lf 7969786148149640167432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 7453376426261984362564) (lf 3260687) (lf 3260687))) (node (node (lf 85837127537679366701088780) (lf 7822239228152575868956) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13356277955) (lf 1144034160575987798) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 972878683977744396) (lf 123710025179297) (lf 123710025179297)) (lf 3227975)) (node (node (lf 15235080355) (lf 126456722931776) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1103500665894404116) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 828750302432985110) (lf 1957999) (lf 1957999)) (lf 3482023))))) (node (node (node (node (node (lf 548875) (lf 3539315) (lf 548875) (lf 548875)) (node (lf 1324114368627269638) (lf 119860189937736) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7969930299079227113608) (lf 134702523662358) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13503584176538449985582) (lf 828753600967917590) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 647185) (lf 14630838362) (lf 647185) (lf 647185)) (node (lf 106114751766673) (lf 1144030865128407124) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995625029) (lf 828739306377019400) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114783975) (lf 855785095410728998) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946329107) (lf 1008922874092453972) (lf 1946329107) (lf 1946329107)) (node (lf 12953559197) (lf 1053947873035206720) (lf 12953559197) (lf 12953559197)) (node (lf 104576584816600607743361050) (lf 936849886690279432) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277079) (lf 7969930296323065118788) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397525) (lf 7822284264148849655836) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 1117021358502264918) (lf 14161600707) (lf 14161600707)) (node (lf 123709957996704) (lf 7969903243938975268876) (lf 123709957996704) (lf 123709957996704)) (lf 3162443))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 16643981398) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495245659191197764) (lf 1103500666699710496) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16040960209) (lf 7674728322658879438870) (lf 16040960209) (lf 16040960209))) (node (node (lf 1302663) (lf 11543429131) (lf 1302663) (lf 1302663)) (node (lf 34638307680295) (lf 1117019162968784998) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775721031) (lf 7674512142180183867400) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007707) (lf 972878685991010346) (lf 1007707) (lf 1007707))) (node (node (lf 3691241495) (lf 136348770959446) (lf 3691241495) (lf 3691241495)) (node (lf 17114341567) (lf 8486457146985404858440) (lf 17114341567) (lf 17114341567)) (node (lf 6510321693) (lf 7969885227341442498568) (lf 6510321693) (lf 6510321693)) (lf 3490077)) (node (node (lf 6375612447) (lf 8265096193911231774748) (lf 6375612447) (lf 6375612447)) (node (lf 954873085387358340) (lf 9372063008604333998182) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 23891558468) (lf 6272586620770541846548) (lf 23891558468) (lf 23891558468)) (lf 3490133))) (node (node (node (lf 1237127) (lf 10469212167) (lf 1237127) (lf 1237127)) (node (lf 1062952877965025420) (lf 900819992575541302) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966989007) (lf 134702926594110) (lf 14966989007) (lf 14966989007)) (node (lf 1007667) (lf 828753601236353050) (lf 1007667) (lf 1007667))) (node (node (lf 5436088337) (lf 954863182198259723) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 954863182332723254) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 8781325793804024987656) (lf 6510288983) (lf 6510288983)) (node (lf 140204243271902) (lf 882809992917844030) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214764553) (lf 1144037459715145824) (lf 2214764553) (lf 2214764553)) (node (lf 175926223028272) (lf 9150639012831959007304) (lf 175926223028272) (lf 175926223028272)) (node (lf 105784551419033653416149022) (lf 828743704692031500) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326251)) (node (node (lf 14966841503) (lf 9150638988642703196188) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 1103489669972656136) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 828759098391920660) (lf 135805726941383) (lf 135805726941383)) (lf 3342687))) (node (node (node (lf 614411) (lf 1053928081825431563) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 1116998272247857216) (lf 11745452199) (lf 11745452199)) (node (lf 15101206729) (lf 972885279906660420) (lf 15101206729) (lf 15101206729)) (node (lf 2040053) (lf 936849888300892192) (lf 2040053) (lf 2040053))) (node (node (lf 5570207763) (lf 1053947874981527616) (lf 5570207763) (lf 5570207763)) (node (lf 12819341483) (lf 9150639002936354357302) (lf 12819341483) (lf 12819341483)) (node (lf 136903762026697) (lf 7231871349203642138632) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227913) (lf 936859785516154954) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 128653330300956) (lf 120407060603027) (lf 120407060603027)) (node (lf 869299194305052832) (lf 9371954912317672259668) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1144036915530023070) (lf 7010483400919983849484) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3211583)) (node (node (lf 123705863938193) (lf 12214517814) (lf 123705863938193) (lf 123705863938193)) (node (lf 110514274869385) (lf 675621316220600340) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411962027) (lf 7453376399873705295892) (lf 131407411962027) (lf 131407411962027)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 139651399532616) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 1103492969447112726) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114718443) (lf 828759098526138390) (lf 17114718443) (lf 17114718443))) (node (node (lf 385055) (lf 15435874315) (lf 385055) (lf 385055)) (node (lf 864788446912544912) (lf 136350985551958) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544182333624451366932) (lf 7969624018563054534664) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2039929) (lf 936849888703545382) (lf 2039929) (lf 2039929))) (node (node (lf 696341) (lf 1117009265149542484) (lf 696341) (lf 696341)) (node (lf 35738356211743) (lf 8486484164185122619456) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245001371) (lf 7305766411889671651336) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424537) (lf 8191291226307494019142) (lf 3424537) (lf 3424537))) (node (node (lf 88521223348365) (lf 8486367050803601473564) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 8634085152666482901082) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 5903633724897170210836) (lf 843875) (lf 843875)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 15771984035) (lf 128657491050586) (lf 15771984035) (lf 15771984035)) (node (lf 5436465227) (lf 1103492970520854566) (lf 5436465227) (lf 5436465227)) (node (lf 16040730801) (lf 7674737329858134196246) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695903) (lf 123156845821963) (lf 1695903) (lf 1695903)) (node (lf 65424633159703) (lf 1144050656337707128) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641372183) (lf 5682272789415183171592) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007229) (lf 8781623050071129653290) (lf 2007229) (lf 2007229))) (node (node (lf 84023517546408279781031942) (lf 1008926169741606923) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117039) (lf 981894675970048072) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826911) (lf 7969903241739952013320) (lf 1826911) (lf 1826911)) (lf 3244321)) (node (node (lf 4228112407) (lf 1008892084881113116) (lf 4228112407) (lf 4228112407)) (node (lf 47834058006599) (lf 134703328747588) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808136231) (lf 7305604288900155785236) (lf 61029808136231) (lf 61029808136231)) (lf 3424599))) (node (node (node (lf 4899086345) (lf 94568469200903) (lf 4899086345) (lf 4899086345)) (node (lf 4228259887) (lf 1008906383632629814) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 134703731900490) (lf 16040714443) (lf 16040714443)) (node (lf 13651140118577370775602) (lf 936849887898239002) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 11879456909) (lf 981884780365135883) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 9150539923744552026166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 7305604282303086018568) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 1071961177267748926) (lf 3162371) (lf 3162371))) (node (node (lf 1261056276323024916) (lf 1117021359777448042) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115691421881) (lf 1035944469373567060) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195727) (lf 7453151215494289850380) (lf 123710025195727) (lf 123710025195727)) (lf 3260721)) (node (node (lf 4362346525) (lf 13423181896) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 1103496267042521096) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711999689) (lf 891813891221798932) (lf 16711999689) (lf 16711999689)) (lf 3514795))) (node (node (node (lf 1663115) (lf 1409159) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 981894681473007688) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1103503967784779846) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7305793446681575456800) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 954873081225707592) (lf 10134659219) (lf 10134659219)) (node (lf 12819259547) (lf 8633977051981774651456) (lf 12819259547) (lf 12819259547)) (node (lf 136354476007636) (lf 8191102041038283653128) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195149) (lf 999913478834339920) (lf 3195149) (lf 3195149))) (node (node (lf 8043492070650799079562) (lf 954857689472204828) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 9150639019429028773972) (lf 4765294659) (lf 4765294659)) (node (lf 53332689952801) (lf 828759097855049740) (lf 53332689952801) (lf 53332689952801)) (lf 3375425)) (node (node (lf 1008894837821505680) (lf 128655075131446) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119310502125705) (lf 1103475377126588436) (lf 119310502125705) (lf 119310502125705)) (node (lf 1071986469458690218) (lf 7674755343157132083220) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3162479)))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 126458065109076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053962173196812426) (lf 1103503964563554326) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 891813891356016662) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187979) (lf 16644104312) (lf 1187979) (lf 1187979)) (node (lf 1499315) (lf 1053962171115716698) (lf 1499315) (lf 1499315)) (node (lf 119311307530389) (lf 6124985639985762959368) (lf 119311307530389) (lf 119311307530389)) (node (lf 25233924184) (lf 8191210143922015158310) (lf 25233924184) (lf 25233924184))) (node (node (lf 85771907383428) (lf 119855827861590) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823216672815) (lf 9150593972437638709312) (lf 69823216672815) (lf 69823216672815)) (node (lf 122060489179290) (lf 7305793433487435923464) (lf 122060489179290) (lf 122060489179290)) (lf 3195163)) (node (node (lf 846764701413228692) (lf 8043681221830785957916) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 598085) (lf 9150639022727563657306) (lf 598085) (lf 598085)) (node (lf 7181459523) (lf 7231799298206673846292) (lf 7181459523) (lf 7181459523)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 136354475212896) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 134702523826218) (lf 5302214727) (lf 5302214727)) (node (lf 1712305) (lf 7969930271034297679894) (lf 1712305) (lf 1712305))) (node (node (lf 1140957193) (lf 128654404313194) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 8043645207327418089526) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 6493929528659879837704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826438225983) (lf 999900284157935664) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100066162565254) (lf 1117012563415990362) (lf 100066162565254) (lf 100066162565254)) (node (lf 17114325175) (lf 1117002666804428872) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701911) (lf 8191327221019652587528) (lf 69825498701911) (lf 69825498701911)) (lf 3227943)) (node (node (lf 10805829783) (lf 1144000075715493916) (lf 10805829783) (lf 10805829783)) (node (lf 98530627489893313900199942) (lf 666607519896076296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007367) (lf 828750302298767380) (lf 15504007367) (lf 15504007367)) (lf 3391835))) (node (node (node (lf 900799099506311300) (lf 900805692213133319) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 1144014372453990454) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 134705074077790) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007219) (lf 828753601639006240) (lf 2007219) (lf 2007219))) (node (node (lf 14026940553) (lf 1116992772206690358) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 1053942375477067830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 828750301493461000) (lf 5973385289) (lf 5973385289)) (node (lf 3260675) (lf 972885284000301124) (lf 3260675) (lf 3260675))) (node (node (lf 10404098780955983101962) (lf 100066027552796) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691389089) (lf 8265123246295321624660) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862815) (lf 8781316788803793485836) (lf 140202833862815) (lf 140202833862815)) (lf 3424565)) (node (node (lf 6509830161) (lf 15033794656) (lf 6509830161) (lf 6509830161)) (node (lf 48933703852101) (lf 1103463281961631756) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 999900282278887444) (lf 61030076604459) (lf 61030076604459)) (lf 3424613))) (node (node (node (lf 95118293082253) (lf 12214255627) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369129474381430800) (lf 1117002670294368328) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 102157552558725185994768402) (lf 1103503968992739416) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8523800663) (lf 7674737335355692335136) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 1117002667811340360) (lf 10403111059) (lf 10403111059)) (node (lf 104466222563482) (lf 8265096213702441074752) (lf 104466222563482) (lf 104466222563482)) (node (lf 1794139) (lf 828759097586614280) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 7969885257028256448574) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 1053936881274535964) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570617411) (lf 1035947767908483158) (lf 5570617411) (lf 5570617411)) (node (lf 12986944728738332016672) (lf 891813890684928012) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3547567)) (node (node (lf 1008911880453062800) (lf 116561118134336) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 114912455598217) (lf 1103486372243030036) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941739) (lf 8781623037976501747732) (lf 1941739) (lf 1941739)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 1342130966160039946) (lf 14630469718) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 6241738821) (lf 1103500666297057306) (lf 6241738821) (lf 6241738821)) (node (lf 140203773485263) (lf 999900282413105174) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695889) (lf 109962706640968) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 1053965469650600032) (lf 1466515) (lf 1466515)) (node (lf 1098997070630109332) (lf 7010429355525432049672) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16711884985) (lf 7969930279830390702118) (lf 16711884985) (lf 16711884985))) (node (node (lf 116558702747780) (lf 126452897726550) (lf 116558702747780) (lf 116558702747780)) (node (lf 11732696719070564040734) (lf 9372062987713613070400) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 761947) (lf 8191237149027105013768) (lf 761947) (lf 761947)) (lf 3326235)) (node (node (lf 1302559) (lf 9150485866255372320796) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 9150639026026098540640) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442819) (lf 7969669061156398088212) (lf 15772442819) (lf 15772442819)) (lf 3375445))) (node (node (node (lf 188423) (lf 116557292929035) (lf 188423) (lf 188423)) (node (lf 1062952877965025450) (lf 139653412798566) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 7449731143) (lf 1103490772168654896) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 828750302701420570) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 864791193073483830) (lf 2214731785) (lf 2214731785)) (node (lf 101717107859607) (lf 8043681236124437119030) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882133) (lf 7453160220494521352200) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310388959) (lf 7969885249331675054128) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5972877333) (lf 1053965467167572064) (lf 5972877333) (lf 5972877333)) (node (lf 140200551833759) (lf 9150566955237920948296) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364451415) (lf 5903624713299868942348) (lf 69825364451415) (lf 69825364451415)) (lf 3195179)) (node (node (lf 12819095707) (lf 8634085118581622439964) (lf 12819095707) (lf 12819095707)) (node (lf 927851487757353094) (lf 1103473177297993736) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040911015) (lf 7674566191972782178324) (lf 16040911015) (lf 16040911015)) (lf 3539291))) (node (node (node (lf 1138699) (lf 85767678558219) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 981890283426496576) (lf 11879702699) (lf 11879702699)) (node (lf 6510223377) (lf 972881981371777086) (lf 6510223377) (lf 6510223377)) (node (lf 1859795) (lf 7969786161343779700768) (lf 1859795) (lf 1859795))) (node (node (lf 7674638256168252833928) (lf 900825487650652224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136352328261814) (lf 8486511180285328752694) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120967257) (lf 7674566185375712411656) (lf 8120967257) (lf 8120967257)) (node (lf 3514795) (lf 936857586492899398) (lf 3514795) (lf 3514795))) (node (node (lf 87421711769747) (lf 10469687324) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115557105825) (lf 9371927890719907987540) (lf 106115557105825) (lf 106115557105825)) (node (lf 1008928926708908190) (lf 7010456379322219577356) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359031)) (node (node (lf 106113677910173) (lf 17047060606) (lf 106113677910173) (lf 106113677910173)) (node (lf 12101460473106039095364) (lf 134702523580428) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 109412288176132714901618730) (lf 7305793440084505690132) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3359079))) (node (node (node (lf 774698310208405636) (lf 13422878792) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369129474381430800) (lf 1008922876307046484) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569923) (lf 5534653800828964536328) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 8191327234213792120864) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 116554004594699) (lf 14161240211) (lf 14161240211)) (node (lf 1581245) (lf 9371900858127027437632) (lf 1581245) (lf 1581245)) (node (lf 50033349713947) (lf 855785093397463048) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 7674737355146901635140) (lf 3293455) (lf 3293455))) (node (node (lf 10478164982626875818004) (lf 819740899860201500) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13624713411) (lf 1053965465221333078) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 1071957875780075532) (lf 123710025113761) (lf 123710025113761)) (lf 3260743)) (node (node (lf 12013887651) (lf 128655746220096) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 972858891627593748) (lf 14564335817) (lf 14564335817)) (node (lf 69826438324327) (lf 7231844335302459260950) (lf 69826438324327) (lf 69826438324327)) (lf 3359091))))) (node (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 123158724870216) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1663051) (lf 101165137092630) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 7231871356900223533078) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 385035) (lf 14630871130) (lf 385035) (lf 385035)) (node (lf 12953460909) (lf 119858310889558) (lf 12953460909) (lf 12953460909)) (node (lf 51132995624981) (lf 7231754255613330292744) (lf 51132995624981) (lf 51132995624981)) (node (lf 17114783927) (lf 882806693175001126) (lf 17114783927) (lf 17114783927))) (node (node (lf 5704425491) (lf 1053958868151468043) (lf 5704425491) (lf 5704425491)) (node (lf 12684992669) (lf 1116998268757917760) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825607806998102042) (lf 972878683709308936) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293463) (lf 8191291225207982391364) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397517) (lf 864776896133988380) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 1144042956669141078) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976446263456) (lf 7969930265536739541004) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195211))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 15772000427) (lf 17046683734) (lf 15772000427) (lf 15772000427)) (node (lf 1495245659191197708) (lf 134702523793446) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16040960177) (lf 7969876227838769135638) (lf 16040960177) (lf 16040960177))) (node (node (lf 1433735) (lf 119858310889483) (lf 1433735) (lf 1433735)) (node (lf 30239992635415) (lf 1144040760733057126) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775720983) (lf 7969660047360073564168) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007709) (lf 7305793452179133595690) (lf 1007709) (lf 1007709))) (node (node (lf 5838725143) (lf 139646433148935) (lf 5838725143) (lf 5838725143)) (node (lf 106115691372719) (lf 8634031099575349706824) (lf 106115691372719) (lf 106115691372719)) (node (lf 761941) (lf 8191246156226359771144) (lf 761941) (lf 761941)) (lf 3522845)) (node (node (lf 2080595991) (lf 8634031075386093895708) (lf 2080595991) (lf 2080595991)) (node (lf 116561454579844) (lf 9372063010803357253738) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892455) (lf 6493947549655459119124) (lf 1892455) (lf 1892455)) (lf 3539285))) (node (node (node (lf 1368199) (lf 10470088732) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 954863188104085558) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 134703329247300) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 882806692369694746) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 100064618528822) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 8265096208204882935862) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 5903651732698609958920) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204243271870) (lf 891817192172601406) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5972959253) (lf 1144040758250029158) (lf 5972959253) (lf 5972959253)) (node (lf 175926223028256) (lf 9371999941716876279880) (lf 175926223028256) (lf 175926223028256)) (node (lf 105785658228184424664121374) (lf 7010429357724455305228) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178801)) (node (node (lf 1318945) (lf 9371999917527620468764) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 1103490769484300296) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 7969786154746709934100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408225))) (node (node (node (lf 1155211) (lf 1116978477548142603) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1144019870012129344) (lf 12819226795) (lf 12819226795)) (node (lf 14027399313) (lf 1103496271203270726) (lf 14027399313) (lf 14027399313)) (node (lf 2007253) (lf 972878685319921696) (lf 2007253) (lf 2007253))) (node (node (lf 1812127763) (lf 1116998269764829248) (lf 1812127763) (lf 1812127763)) (node (lf 12819341467) (lf 9371999931821271629878) (lf 12819341467) (lf 12819341467)) (node (lf 136904298930377) (lf 7305658325498614562824) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293449) (lf 972888582535184458) (lf 3293449) (lf 3293449))) (node (node (lf 14698127515) (lf 136349911810076) (lf 14698127515) (lf 14698127515)) (node (lf 869299194036617376) (lf 8634112170965712289876) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1843297) (lf 7305631306099873546252) (lf 1843297) (lf 1843297)) (lf 3277119)) (node (node (lf 123708011454621) (lf 119858981978166) (lf 123708011454621) (lf 123708011454621)) (node (lf 119311039013063) (lf 693635714730115092) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407411765419) (lf 7674737328758622568468) (lf 131407411765419) (lf 131407411765419)) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 14227783764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981897982089117834) (lf 1103496267982045206) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 7969786155846221561878) (lf 16040943823) (lf 16040943823))) (node (node (lf 647199) (lf 15436177510) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 139649520484438) (lf 1466419) (lf 1466419)) (node (lf 12544200348022960848916) (lf 5534689829625983565832) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206716307161176) (lf 972878685722574886) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5704491029) (lf 1144030862645379156) (lf 5704491029) (lf 5704491029)) (node (lf 69823350956087) (lf 8634058116775067467840) (lf 69823350956087) (lf 69823350956087)) (node (lf 120410684874907) (lf 7674701293364533772296) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490073) (lf 8781587036667273412678) (lf 3490073) (lf 3490073))) (node (node (lf 103914654638229) (lf 8633941003393546321948) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613893) (lf 9150593986731289870426) (lf 1613893) (lf 1613893)) (node (lf 876643) (lf 6272568606372032331796) (lf 876643) (lf 876643)) (lf 3457357))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 136354072559706) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 1103496269055787046) (lf 5436465223) (lf 5436465223)) (node (lf 1941713) (lf 7969885235038023893014) (lf 1941713) (lf 1941713))) (node (node (lf 1695919) (lf 123156846174304) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 7379562420672666271798) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 5903633718300100444168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1941693) (lf 909828291610361904) (lf 1941693) (lf 1941693))) (node (node (lf 819742003734659206) (lf 1035947770123173978) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117023) (lf 1008916274136924232) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034775) (lf 7969930263337716285448) (lf 53332690034775) (lf 53332690034775)) (lf 3326241)) (node (node (lf 6375596055) (lf 1035913683047989276) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 134704670924888) (lf 56630151028807) (lf 56630151028807)) (node (lf 65427854647335) (lf 7674539170375017906196) (lf 65427854647335) (lf 65427854647335)) (lf 3490135))) (node (node (node (lf 1188989885118226438) (lf 94568469200907) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7449485359) (lf 1035927981396901942) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 134704134553680) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 972878684917268506) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 1008906378532012043) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 981884780365398070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 7674539163777948139528) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 891820490707484740) (lf 3187075) (lf 3187075))) (node (node (lf 1261056275651919880) (lf 1144050653854679160) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115691421873) (lf 1053958868151484500) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202833862875) (lf 7674512144379207122956) (lf 140202833862875) (lf 140202833862875)) (lf 3309873)) (node (node (lf 6509830173) (lf 14228488276) (lf 6509830173) (lf 6509830173)) (node (lf 48933703852103) (lf 1103500665089097736) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040009) (lf 909828289731313684) (lf 2040009) (lf 2040009)) (lf 3539297))) (node (node (node (lf 1155085) (lf 1409035) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 1008916279237279816) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 1103500669518282826) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 7674728328156437577760) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 109960223178824) (lf 10403094675) (lf 10403094675)) (node (lf 12819194011) (lf 9150485886046581620800) (lf 12819194011) (lf 12819194011)) (node (lf 136354006204616) (lf 7231889363602151653384) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244301) (lf 999917876880851032) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 981879287236476956) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 9371999948313946046548) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 7010555458514021908492) (lf 53332287299617) (lf 53332287299617)) (lf 3408193)) (node (node (lf 1008911880453079196) (lf 136351656640566) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512009) (lf 1103478675661520916) (lf 13490512009) (lf 13490512009)) (node (lf 1071986469458493610) (lf 7969903248337021779988) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 128657088397396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 1103475377529241626) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 909828289865531414) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187975) (lf 16644137080) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 1117012565899018330) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 6272559592575707807752) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130777) (lf 7305793449980110340134) (lf 16712130777) (lf 16712130777))) (node (node (lf 116558702747794) (lf 119852807929867) (lf 116558702747794) (lf 116558702747794)) (node (lf 11732417495893667069982) (lf 8634112159970596012096) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 120410617757850) (lf 7453367386077380771848) (lf 120410617757850) (lf 120410617757850)) (lf 3244315)) (node (node (lf 846764701413228684) (lf 8265042150715703230492) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5704851525) (lf 9371999951612480929882) (lf 5704851525) (lf 5704851525)) (node (lf 15772475619) (lf 7305586274501646270484) (lf 15772475619) (lf 15772475619)) (lf 3293521))) (node (node (node (lf 882786900221427845) (lf 85770966892555) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 130303739125901) (lf 139653010145376) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 972870986255499306) (lf 6375989323) (lf 6375989323)) (node (lf 130857723101360) (lf 8191291199919214952470) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 2214731789) (lf 136350985674872) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 8265006136212335362102) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 828744803935240200) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 1071957878195994672) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 819742003734659206) (lf 1117012562409111563) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325167) (lf 8265123239698251857992) (lf 17114325167) (lf 17114325167)) (node (lf 53332690001951) (lf 8781623031379431981064) (lf 53332690001951) (lf 53332690001951)) (lf 3260711)) (node (node (lf 12819112095) (lf 8634058096983858167836) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 1103464381204840456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007335) (lf 7010483405318030360596) (lf 15504007335) (lf 15504007335)) (lf 3440987))) (node (node (node (lf 109960357789828) (lf 954848891969896476) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243495) (lf 900825490133680192) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 122058139721822) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 7969741125347505913888) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 1116992771199516683) (lf 11879587985) (lf 11879587985)) (node (lf 136902151184567) (lf 1116992771199778870) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901717) (lf 7231844327605877866504) (lf 8120901717) (lf 8120901717)) (node (lf 3293443) (lf 999906881764573252) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 105563585773596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 8486484175180238897236) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202699612367) (lf 828744804203675660) (lf 140202699612367) (lf 140202699612367)) (lf 3473717)) (node (node (lf 6510092321) (lf 15436447846) (lf 6510092321) (lf 6510092321)) (node (lf 44535120437257) (lf 666609718919331852) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355992209000575549514) (lf 1071957876316946452) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3457381))) (node (node (node (lf 95118293049477) (lf 12214951990) (lf 95118293049477) (lf 95118293049477)) (node (lf 167130062790702) (lf 1144024268058640456) (lf 167130062790702) (lf 167130062790702)) (node (lf 14698586323) (lf 1103512765085892696) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 7969885240535582031904) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1117002666804314123) (lf 12013723795) (lf 12013723795)) (node (lf 104466222497946) (lf 8486457142587358347328) (lf 104466222497946) (lf 104466222497946)) (node (lf 51133398278219) (lf 7305703361494888349704) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211535) (lf 8191246185913173721150) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 1116987276057837596) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 1053962166686400598) (lf 6644359235) (lf 6644359235)) (node (lf 12986944727638820388896) (lf 909828289194442764) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3162439)) (node (node (lf 11476983971) (lf 12885606464) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 1103489670777962516) (lf 14564270277) (lf 14564270277)) (node (lf 15906726061) (lf 828747003898052630) (lf 15906726061) (lf 15906726061)) (lf 3309935)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 1342130966160039946) (lf 15033172054) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 5033730061) (lf 972862190162477082) (lf 5033730061) (lf 5033730061)) (node (lf 140203773485231) (lf 1071957876451164182) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302667) (lf 116559775956999) (lf 1302667) (lf 1302667)) (node (lf 417813) (lf 1117015864433901664) (lf 417813) (lf 417813)) (node (lf 9002984002601856041108) (lf 7231790284410349322248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521802424) (lf 8191327237512327004198) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1237015) (lf 128649974693899) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 954873077937373256) (lf 12953575607) (lf 12953575607)) (node (lf 6241869853) (lf 8781532959386884407304) (lf 6241869853) (lf 6241869853)) (lf 3375389)) (node (node (lf 2214846491) (lf 9371846795140289593372) (lf 2214846491) (lf 2214846491)) (node (lf 116561655931074) (lf 9371999954911015813216) (lf 116561655931074) (lf 116561655931074)) (node (lf 15772442787) (lf 8191029990041315360788) (lf 15772442787) (lf 15772442787)) (lf 3391829))) (node (node (node (lf 319495) (lf 9060401163) (lf 319495) (lf 319495)) (node (lf 1062946280693907596) (lf 136355146301546) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 1103492971191943216) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 7010483408616565243930) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 900819990092513334) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 8265042165009354391606) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 7674521149379438624776) (lf 5973401685) (lf 5973401685)) (node (lf 140204310388927) (lf 7969903263730184568880) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214780937) (lf 1053965465221333003) (lf 2214780937) (lf 2214780937)) (node (lf 9371810785588483047582) (lf 8634085142770878251080) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825364451407) (lf 6124985642184786214924) (lf 69825364451407) (lf 69825364451407)) (lf 3244331)) (node (node (lf 14966579355) (lf 9150593952646429409308) (lf 14966579355) (lf 14966579355)) (node (lf 8486430125394151096454) (lf 1103478674856214536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 7969714097152671875092) (lf 16577781959) (lf 16577781959)) (lf 3162463))) (node (node (node (lf 106507) (lf 85771235803164) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 1008911881190768704) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502259728) (lf 1103490773510832196) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859763) (lf 882806692772347936) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 105562176667712) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 8634085132875273601078) (lf 16644513974) (lf 16644513974)) (node (lf 8120901705) (lf 7969714090555602108424) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 972886383511928902) (lf 3547567) (lf 3547567))) (node (node (lf 10671595675) (lf 119857237147676) (lf 10671595675) (lf 10671595675)) (node (lf 106115288670369) (lf 8486511196778003169364) (lf 106115288670369) (lf 106115288670369)) (node (lf 1144037465621479582) (lf 7305604284502109274124) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3408183)) (node (node (lf 123705863954589) (lf 105565330604086) (lf 123705863954589) (lf 123705863954589)) (node (lf 12101460473106039078920) (lf 1103496267310956556) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407546245291) (lf 7674728321559367811092) (lf 131407546245291) (lf 131407546245291)) (lf 3424615))) (node (node (node (lf 774704907479523466) (lf 13422362635) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 167130062790672) (lf 1035944474071318612) (lf 167130062790672) (lf 167130062790672)) (node (lf 14698569875) (lf 5682227753418909384712) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 8781623044573571514400) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 116557561380948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548461) (lf 981890277923536960) (lf 1548461) (lf 1548461)) (node (lf 104576584825608357357961290) (lf 882806691161735176) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326223) (lf 7969885260326791331908) (lf 3326223) (lf 3326223))) (node (node (lf 10478164982626875817996) (lf 8486322014807327686684) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161584323) (lf 1117015860944044118) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 7305793435686459179020) (lf 123709622460577) (lf 123709622460577)) (lf 3293511)) (node (node (lf 15235113123) (lf 139650862661696) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013001) (lf 1103503964429336596) (lf 119311039013001) (lf 119311039013001)) (node (lf 69826438324303) (lf 7305631311597431685142) (lf 69826438324303) (lf 69826438324303)) (lf 3391859))))) (node (node (node (node (node (lf 1161964988953346054) (lf 3375481) (lf 1161964988953346054) (lf 1161964988953346054)) (node (lf 10847144912193109417990) (lf 128656283091016) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7181393995) (lf 1103486372377247766) (lf 7181393995) (lf 7181393995)) (node (lf 110621361574202983892762670) (lf 828755799991205910) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 647179) (lf 15033491552) (lf 647179) (lf 647179)) (node (lf 11879686289) (lf 123156845822038) (lf 11879686289) (lf 11879686289)) (node (lf 12544200349672429731908) (lf 7305541231908302716936) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16577781943) (lf 891813892429758502) (lf 16577781943) (lf 16577781943))) (node (node (lf 237589) (lf 1117009264881107028) (lf 237589) (lf 237589)) (node (lf 1564735) (lf 1144019866924793920) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 999900281473581064) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 7674755370644922777670) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 8043645193033766928412) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 1144050653250650198) (lf 14161633475) (lf 14161633475)) (node (lf 123709555343520) (lf 8781623033578455236620) (lf 123709555343520) (lf 123709555343520)) (lf 3260747))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 123159932829786) (lf 11745452195) (lf 11745452195)) (node (lf 1495245658788495372) (lf 1103489671985922086) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 1958097) (lf 8191237156723686408214) (lf 1958097) (lf 1958097))) (node (node (lf 1695879) (lf 123156845821959) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 1117021361992040554) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 8191020976244990836744) (lf 48934106488855) (lf 48934106488855)) (node (lf 25502367836) (lf 7674737340853250474026) (lf 25502367836) (lf 25502367836))) (node (node (lf 5838921751) (lf 139647037456470) (lf 5838921751) (lf 5838921751)) (node (lf 106115691372703) (lf 9150539933640156676168) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820701) (lf 8781541966586139164680) (lf 6241820701) (lf 6241820701)) (lf 3178785)) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 116561655931012) (lf 134700107522068) (lf 116561655931012) (lf 116561655931012)) (node (lf 61029808365607) (lf 828747003763834900) (lf 61029808365607) (lf 61029808365607)) (lf 3359063))) (node (node (node (lf 1630343) (lf 10469212171) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 100067101556790) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 134703463465030) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 891813891624452122) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 100061329932299) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 8486457137089800208438) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 828747002958528520) (lf 5973401673) (lf 5973401673)) (node (lf 140204243140798) (lf 909831590682116158) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5972860937) (lf 1117021359509012586) (lf 5972860937) (lf 5972860937)) (node (lf 1441187619047604256) (lf 981901273039814740) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658228184424395685918) (lf 7231790286609372577804) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211569)) (node (node (lf 2214846493) (lf 12215222326) (lf 2214846493) (lf 2214846493)) (node (lf 44535120453701) (lf 891787501265010696) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040039) (lf 855785094202769428) (lf 2040039) (lf 2040039)) (lf 3440993))) (node (node (node (lf 1269899) (lf 1144000076319801372) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 954873083708735560) (lf 16040452267) (lf 16040452267)) (node (lf 15101206673) (lf 1103500669249847366) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 999900283084193824) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 1116998268757737483) (lf 3422740499) (lf 3422740499)) (node (lf 12684976283) (lf 7822320312737077985344) (lf 12684976283) (lf 12684976283)) (node (lf 1117015867454554312) (lf 7674593206973476683784) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326217) (lf 1071967774337515594) (lf 3326217) (lf 3326217))) (node (node (lf 14698143899) (lf 139648446742556) (lf 14698143899) (lf 14698143899)) (node (lf 869298094524989600) (lf 9150621005030519259220) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 53332690018385) (lf 7969714092754625363980) (lf 53332690018385) (lf 53332690018385)) (lf 3309887)) (node (node (lf 123708011454609) (lf 123157516910646) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027399367) (lf 1103469879568367636) (lf 14027399367) (lf 14027399367)) (node (lf 129207851638955) (lf 7969885233938512265236) (lf 129207851638955) (lf 129207851638955)) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 119860995244116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053955576127045770) (lf 1103500666028621846) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 855785094336987158) (lf 16040943791) (lf 16040943791))) (node (node (lf 647215) (lf 15704580202) (lf 647215) (lf 647215)) (node (lf 450611) (lf 1008926174841929818) (lf 450611) (lf 450611)) (node (lf 12544200349672429617172) (lf 5682263782215928414216) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 25233924214) (lf 999900283486847014) (lf 25233924214) (lf 25233924214))) (node (node (lf 117108525670547) (lf 1144030862041055243) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956079) (lf 9371927879724791709760) (lf 69823350956079) (lf 69823350956079)) (node (lf 122060489244874) (lf 7969849198544423469064) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522841) (lf 8191327255104513048646) (lf 3522841) (lf 3522841))) (node (node (lf 103914654638221) (lf 7822320292945868685340) (lf 103914654638221) (lf 103914654638221)) (node (lf 4899512387) (lf 9371954915616207143002) (lf 4899512387) (lf 4899512387)) (node (lf 811075) (lf 6493929535256949604372) (lf 811075) (lf 811075)) (lf 3490125))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511147) (lf 139652607492186) (lf 103915728511147) (lf 103915728511147)) (node (lf 6376005711) (lf 1103500667102363686) (lf 6376005711) (lf 6376005711)) (node (lf 1941681) (lf 8191246163922941165590) (lf 1941681) (lf 1941681))) (node (node (lf 7600842271574581133446) (lf 128654404042759) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 7822284278442500816950) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151126) (lf 6124994647185017716744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16376496316) (lf 936849889374634032) (lf 16376496316) (lf 16376496316))) (node (node (lf 86871553228934) (lf 1053962168632688730) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819292335) (lf 1035937872303800392) (lf 12819292335) (lf 12819292335)) (node (lf 69825498701915) (lf 8191291192222633558024) (lf 69825498701915) (lf 69825498701915)) (lf 3162407)) (node (node (lf 6375858207) (lf 1053928081825906716) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 1103458883646619656) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219142) (lf 7969687075554907602964) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539287))) (node (node (node (lf 79174032212100) (lf 819740903148535836) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 1053942379906416694) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 134704671424600) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 999900282681540634) (lf 2007267) (lf 2007267))) (node (node (lf 10805715081) (lf 1035927978913873974) (lf 10805715081) (lf 10805715081)) (node (lf 9076626847213796245654) (lf 1008906378532274230) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 7969687068957837836296) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 909834889216999492) (lf 3195139) (lf 3195139))) (node (node (lf 1261056276323008520) (lf 1144050653250650123) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115691421857) (lf 1117009263874195540) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025195679) (lf 7969660049559096819724) (lf 123710025195679) (lf 123710025195679)) (lf 3375413)) (node (node (lf 53328528777233) (lf 1409110) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535120453641) (lf 1103503963624030216) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644882632) (lf 936849887495585812) (lf 16644882632) (lf 16644882632)) (lf 3375461))) (node (node (node (lf 1206980094371930122) (lf 1409163) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8781505959783715651750) (lf 1035937877001551944) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 1103500669920936016) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 7969876233336327274528) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1008916276754251848) (lf 12013707411) (lf 12013707411)) (node (lf 12013887643) (lf 954868679890862144) (lf 12013887643) (lf 12013887643)) (node (lf 136354476007624) (lf 7305676339897124077576) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293453) (lf 1071975470918910040) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236565) (lf 1008900885000749084) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570601027) (lf 9372062998708729348180) (lf 5570601027) (lf 5570601027)) (node (lf 12986944728738600517712) (lf 855785093665898508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440961)) (node (node (lf 8265006124671624773776) (lf 139650191573046) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119311039013061) (lf 134702523645972) (lf 119311039013061) (lf 119311039013061)) (node (lf 1062978719843958954) (lf 7969930269934786052116) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (node (lf 5436432453) (lf 134702523695130) (lf 5436432453) (lf 5436432453)) (node (lf 17114718415) (lf 936849887629803542) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302673) (lf 17046757502) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 1144034163663290458) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 6493920521460625080328) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130745) (lf 7674737338654227218470) (lf 16712130745) (lf 16712130745))) (node (node (lf 116558232961156) (lf 123154362794070) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732696719620923834398) (lf 9150639008433912496192) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6510321755) (lf 7674728314962298044424) (lf 6510321755) (lf 6510321755)) (lf 3277083)) (node (node (lf 846763051944411276) (lf 8486403079600620503068) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 696389) (lf 9372063002007264231514) (lf 696389) (lf 696389)) (node (lf 15504007363) (lf 7453160227091591118868) (lf 15504007363) (lf 15504007363)) (lf 3342673))) (node (node (node (lf 1105927) (lf 1105931) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 128658296356966) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 134702523875376) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 8191327228716233981974) (lf 1007735) (lf 1007735))) (node (node (lf 3288473613) (lf 136350985551883) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 8633941017687197483062) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 7231799291609604079624) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 7305793455477668479024) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214780949) (lf 1144034161180262490) (lf 2214780949) (lf 2214780949)) (node (lf 17114325151) (lf 8486484168583169130568) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701855) (lf 5534689831825006821388) (lf 69825498701855) (lf 69825498701855)) (lf 3309863)) (node (node (lf 14966595743) (lf 9150566931048665137180) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768226848774) (lf 1103466580228128776) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577847527) (lf 7231844334202947633172) (lf 16577847527) (lf 16577847527)) (lf 3473755))) (node (node (node (lf 109960827576454) (lf 954848888546885643) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468967) (lf 954868685662224448) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 134706147819630) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023635) (lf 8191102054232423186464) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 1144014369970962486) (lf 14027071633) (lf 14027071633)) (node (lf 12886417590) (lf 8265123229802647207990) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769417) (lf 7305631303900850290696) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 1071964475802632260) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033204142090) (lf 109961632350236) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 106115557171377) (lf 8634058127770183745620) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202699612319) (lf 7231799293808627335180) (lf 140202699612319) (lf 140202699612319)) (lf 3506485)) (node (node (lf 53330676293649) (lf 15704883306) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166948361) (lf 1103466580496564236) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355992209000575549482) (lf 7231979442191768993812) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3506533))) (node (node (node (lf 6346382602072256233604) (lf 12886007872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 167129056133136) (lf 116559775973460) (lf 167129056133136) (lf 167129056133136)) (node (lf 14295916739) (lf 1071975466825269336) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 8191246169420499304480) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 1144024265575612488) (lf 14161207443) (lf 14161207443)) (node (lf 103366039781530) (lf 8634031095177303195712) (lf 103366039781530) (lf 103366039781530)) (node (lf 51133398212635) (lf 7674638242969750470664) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244303) (lf 8781650082664010203198) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521677) (lf 1144008873822109724) (lf 51129505521677) (lf 51129505521677)) (node (lf 6644392003) (lf 1117012562409111638) (lf 6644392003) (lf 6644392003)) (node (lf 123710025179345) (lf 936849886958714892) (lf 123710025179345) (lf 123710025179345)) (lf 3211591)) (node (node (lf 12013854883) (lf 123158187999296) (lf 12013854883) (lf 12013854883)) (node (lf 119310502109321) (lf 1103490770289606676) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941677) (lf 7969687076654419230742) (lf 1941677) (lf 1941677)) (lf 3342703)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 15435874390) (lf 11745468587) (lf 11745468587)) (node (lf 6241738765) (lf 134702523744288) (lf 6241738765) (lf 6241738765)) (node (lf 9372022478413690945710) (lf 7969849206241004863510) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1433739) (lf 116559775957003) (lf 1433739) (lf 1433739)) (node (lf 20669939732) (lf 1144037462198173792) (lf 20669939732) (lf 20669939732)) (node (lf 1098995421161226388) (lf 7305577260705321746440) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1040507) (lf 7969786166841337839658) (lf 1040507) (lf 1040507))) (node (node (lf 3691175955) (lf 136348502523990) (lf 3691175955) (lf 3691175955)) (node (lf 12953575599) (lf 8043735289215570313288) (lf 12953575599) (lf 12953575599)) (node (lf 6510321749) (lf 7453376393276635529224) (lf 6510321749) (lf 6510321749)) (lf 3391773)) (node (node (lf 2214846487) (lf 954848888681562140) (lf 2214846487) (lf 2214846487)) (node (lf 954873085387358340) (lf 9372063005305799114848) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1053968771877191842) (lf 8781325800401094754324) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3424597))) (node (node (node (lf 581639) (lf 136348502523915) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 139653681234026) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448523) (lf 1103496269726875696) (lf 14027448523) (lf 14027448523)) (node (lf 1007715) (lf 7305631313796454940698) (lf 1007715) (lf 1007715))) (node (node (lf 5435957257) (lf 900819985864507403) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 8633977046484216512566) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 7969669054559328321544) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310257855) (lf 7969930285327948841008) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5972959255) (lf 1117015860944044043) (lf 5972959255) (lf 5972959255)) (node (lf 1581121) (lf 9150593976835685220424) (lf 1581121) (lf 1581121)) (node (lf 69825364451359) (lf 6272559594774731063308) (lf 69825364451359) (lf 69825364451359)) (lf 3260715)) (node (node (lf 12819095703) (lf 9371954881531346681884) (lf 12819095703) (lf 12819095703)) (node (lf 1035937878814244998) (lf 134702523547656) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 828753600833699860) (lf 15503777959) (lf 15503777959)) (lf 3277151))) (node (node (node (lf 221195) (lf 981870489734168604) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 1035933478955040832) (lf 12819243183) (lf 12819243183)) (node (lf 14027448521) (lf 1103496271069052996) (lf 14027448521) (lf 14027448521)) (node (lf 1728691) (lf 891813892027105312) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 981890280943468608) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 9150593966940080570422) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622493385) (lf 8191075019440519381000) (lf 123709622493385) (lf 123709622493385)) (node (lf 3383707) (lf 999907981276201030) (lf 3383707) (lf 3383707))) (node (node (lf 120407194837147) (lf 123155772080156) (lf 120407194837147) (lf 120407194837147)) (node (lf 869299194305118384) (lf 8634085149367948017748) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9371954918371161129118) (lf 7969687071156861091852) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424567)) (node (node (lf 123708011454623) (lf 109963377180726) (lf 123708011454623) (lf 123708011454623)) (node (lf 119310502125765) (lf 1103500665357533196) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307900137643) (lf 8191237155624174780436) (lf 130307900137643) (lf 130307900137643)) (lf 3457383))) (node (node (node (lf 774704907278172292) (lf 14228185172) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702701) (lf 1053958872580833364) (lf 11879702701) (lf 11879702701)) (node (lf 981901281160872082) (lf 5903588682303826657288) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130791) (lf 828755801064947750) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 981901276059746388) (lf 1220629) (lf 1220629)) (node (lf 1548445) (lf 1008911876090413120) (lf 1548445) (lf 1548445)) (node (lf 104576584825608357357961242) (lf 891813890416492552) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 8191246189211708604484) (lf 3211543) (lf 3211543))) (node (node (lf 10478164980977407000588) (lf 8633895967397272535068) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235326147) (lf 1053968763756265558) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062288) (lf 7674737324360576057356) (lf 123709958062288) (lf 123709958062288)) (lf 3342663)) (node (node (lf 1017911383730471075) (lf 116561655005256) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 14027399305) (lf 1103469879702585366) (lf 14027399305) (lf 14027399305)) (node (lf 69826438324271) (lf 7969714098252183502870) (lf 69826438324271) (lf 69826438324271)) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p34129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f0622180ae825b04b40068fc080b300b402c50898b76083a843c33f03e142160308feea1071c4c3bb508182da07a282ec03920b910460358410a0c701141f39062a0bf0dc482f474d8e9a024283fc24f040141f606c9078a0f71ddc3c2c8170f0941e6034825b015d41de14380ae882b01ac20a5075808a0974057506f834e017c83750738886158a838c4510ac541be072906d854e3fba835c67b1e45104621f84108df7024437d87c10fea1812833c42b00720dc483350698072419e1e783b4a0bb4174100506580d6112c20850638b7e0f0237ec6fd01214186359831a89e3125c278505f8ba610227fbc097013a01e2796c56b1e593f5601c8ff68de71bcc04842039faa080a828d051012141767ab827aa0b71a6c16d47fd903a1ff43255059850a0d8a82bc6e30e9141561a0827aa0a715ac22e474d8e9a0812828c6f90ecb1fcc3b24fe5800e02447f286cea09f1f043a0504d81d6412a098c0430261412e02181c1025d40fe0d3805f207d411602180eb208941260758fd6a08f010c822c1b3025d1dfe3b4877ea0870b4c16e504183163d6281fc31502a61d9c3e087188deb1bd40484fe781223f9c0a94f2d8122117479686f2a07b40ac1a4503b86a20b4a81cc043037e04b281bc68b05c140d637186eca067145c238852d09fd08660308218a06301040158fc0a05f1a6c17043bb808e11041bc83baa05b1d043e086eea057202c3b7502990124072813c25d0419409634790238d4e202440e881aa043025c051804ea03f010c07581309f7f11bc26a85191f7d1b6e36d87a29ecf3d9c2b8501d8cd21a3a80dc82b0f6720743d950198cde1a3a7d8cfb10ae1202e406880aa02f1bec048501588c6161a418c7ad0f9620c23cec81d0f39404e09b829ea02307941b146b98ce614cc35c4fcd81923f32413c829104e3ee2807c46f1e45403622280ae9faf010c0df8fd6a01702447f2873aa013010406983ff00ad081e2d582068e6720143995007837e0ae409946e3900a1b8a099c0430265401619f827a9fdf00ec0488fef0255400e06b857d03e1400603584109f6b3ed4347407b80ca01ea7ffc02b00a11bae40b86ea9f9f3f3c13b4f238c961a9c79187fa8dbf1b7c35c4ffd902e1cea3a6c74d0e653fee0f283669ff300f4101472f816e09da366c6cd0e5d1bde37b80909fef024437986cd8d9a1b840264779900a1de239bc7370f821df27fac37109560ee27f9c06f04e61bac40b8746809f00ac0274ff180d610fc0574701900a1c027f7c7010e9b201437b46d78dae1d327e6c06503163f3238bc7f30e2d3fb603280789fbb3f743974feb902a1cba389c8170e253fa622485628eeb20543ba4fe78e263f9640b86f49fc7025c1454fe1818e013a7efc0eb02591c0e38187f30e693f7640a86e09e8301ac7a04fdb8dae1cda7ecc82b0fc720743f14fd7857204b27eac73701221b5c37d4fd387ee01527e8c2731f9f02443a288150de53f36017807680ab010402a4fcb892e045a7e4c66d15193f1e33486b71f8b3c6c3464fc3808e0de41df43f3805a0fca36fc8270dbe206640c86a69f83033c0274f1d8cd23c723b0c6110d891b7636e876083f307dc0fc86609f7f12243d186910db71b6c4084f978a423e5a7dec523039a15c27ddc66b0d193ee63348f9a9f6f0a7c7dac8090ea320743a84fb390121a427d8c7c70db31b64405868c9f5f202c36c876f06853eb613883429f5719dc1d784ac9f5314842b84fa7815a15827d2c6810cc60b5434e4fa38cea1ae23b5c76b1f4307541a2475b90521d6a7cfc5f30d5d3e760e883449f371a7c35c47538ea60d1436c876e9f33209c414874e9e8b0a7c3538f450ea53e5e22c856e9f2b049c15747ff8ffe192a7c9c7210f3f20343cf4f918cfa1b127c7c5511ee91c3636d870c9f1b0d4c34d85869f171e6c3d8c8290f613e2606a828a9f0f07942c34f858db21d7c1574f838c961ed440687fe9f031e6c3d3c8290f4d3dfe17982f5053208b27becf730cc13dee3908f79901a1d4a7bbc3631eeb0a2414080ae9ee70084011859e9ee307f4133822c9edf19ec2618f6d824e12ba7b5c3030d5d3da6131822c9ecf202c40687c6855b19d418682ac9ecb12e423684869ec70034011839e9ec30c8c1794f5f8082100402a4f5d81de044a795c3811e553d6e0358447070210527acc0eb02253d5e39788150e893d5617e82f69ea7025c04d855a9ea30c043574f4f813602ac0f54f4d808e0eea028c041019e01423bdc77b0fe61c0a7a5c5b30b7a19827a4c0a1014e009a7a3c6a70fa63d16406881e9e87011c22383ba9e83112420a4f3f8d3613c279ec451015d11fe078847e9e7737c46ce84a71bd13ce60db855a9e6f033c79ac041009d1ef6067804107ee01420f9c8150f7907b60f9809703d93cce02083ff00a53cc6331867d0d393cbe02083f900a53cb640a87909e5701ac223840c8abb01ac1bd8f2a8ab31574055855887e7010406983f300a13cae21f840c9e531a9c1a1881b103a1db2793c51b0d46101c27e8f258d4e1ec4791c82910313c8640487d1903a1f4278fc6a30a36101c2814f1d8d1e1adc78dc8071e3320a44134f178cda13243484f1581f605aa77bc66f0d213bd623b8479004d3a4e77b8ef50b563a4a789c1f504c60852788c5170d4614b423884fc87b712fc22c83af07b5) (ReplayFast.packedGroup 6 0x45ce1cb8426a2e30c8c8b6516f850a18d28b6c60b0d8945ae031806122a945a640587e4a2cf408c3485165838a0d8a8b1c6bf05e5458602f805d22bf07440be515da066456e36c87b4a2b30bec35751578886119c05751558b1a17628a9c46f0a0545463be8fdb1ff1453e03184370de5453603280c9015d452e1bc83df1e9945260188fec9adb093412c8d6ca28f06dc06b8fc08ef700ec25588050ef604aa8a2c5950bd1450e12583412283405c3b38314a27f142478a513d81a23cbe0168f2ea11f093c847513b806201ea89cc1b306aa07c289bc1b503e144d61fe8056a26718943575131837e04ba828c59d20a144be279855a8b87110c2b045c18b82170c330512d8d62158a718c0d5225937b66f68139028e38c26f6cd97028237b21c2c385070619827f3c06104a23f9a805c06104a2402a7eecfdd1ff144b601790c286b70d6c357512b88820ef2894c3ff00ad449e3f587b509f9449679b81b3001a04ba891c6170d8544867ee8200a23f010c0df80aea23b15ec0f8511b8042044a88cc3570d5d445e1508132a22b1b9c889c79708b9444631786aea21f00bc03d4fd79fae003479a510d8be6442e30585eca1ff0cf417f90fea137010c84d5109815207a2318c6310d5d441e05684689e7f15f479f5105834e054a881c1b503d1440619e90ff85260bda87ec3050bee090287dc321015d43e612f81c321153cf60e18f3ca1ef0dac1d9460d8c1a02ba87ac12f00463d32879d069074543c622683c29e7b09b479e50ef889a0f02876c5f30bdd43ae1bc90e9889a3d32873cf251e213cce0698f32a19311b486450e587ce3d32871c4411e9943862dc83c2a1bf18b435750dd86f23d3286dc02507414366370804ca1af198c35750d5895604aa869c16d023143460b68112a19f0de41e150cda05a01ba10dc0bd048e018410d50cb8dc60132864c6d50e9d431e1b583b4a18b0d4c16b50c383163fb211ec0291fd908e611e86ad04714306360826d067942fe064807aa17b0f1423447ad8f5a1e6285dc7b109f942e60df8132a16f03347f650b5819a01ea849c3790745423e037902d04394236353906f8ee20d12834c37f06fa198282fc1a90de5417628d87caa0a700ac79a5021849220927fac0eb204204ba412c0b710493fce06b84689f8f03ac0974fa387d20f0278ec3c5215501e6017818b00f10b46011812e85930b2432c82d090531cdc1da482580ba3fca411c05d2125080e01e8202904300f43a646df8d3e1b7a40fc24920b91b3601f86cc903b10bc82948178496415240ac06320bd203612a906e840f00fc1034805886a3fd2401c69f1e391be602086f88fff011c84747f9808e42323fbc42d20d11fd634f8fc68fe71a7c7d1404d807201322edc6a10bb5176635085d88baf1a842eb45d58d421752282c6a30a091406351850089fb1a8c27e415380be054a100c03d0401055602f815482b3017c0ac43b5807e0ed2037c05d00dd0ece01f83b2877300fc1dc43b7807e0eda0abc05f02ad081601e8204825700ec095421d80c20872204c06308111ad634f86b48a071a8c28144ff8d4613fa35bc69f0d6d013e021804e8fd720343ff47dd901a1f723d5c80d0f551d7e406875e8e17203438547d3901a1f4a3e5c81d10051e2e40e878a8e3f207438f46d1900a1b42379c8150de51b2e40a86ca8f0720543f54773902a1e0a3b8c7730ee11d663b987588e4b1dcc392470f8ee61c3a3e4c7cb0f911ee63e587b88f5b1f2c3d647a38f961e8a3c7c7cb0f1d1e063e587808e471f2c39147e78ff21f9a3efc7f90fbd1e363fc878c8fab1fe43ea46d590521b523f0c8290fc11f6e41487da8ed31da43fb47c38ed21f0a3cbc7690f2d1f063e087f488e71fcc23947bf8fe61efa367c8170d9d1a9e41286a69037208c353480390361a9a400c8210d4d1fee40f86a68c97200c32547999002192a36ac7fb0c9511ce3cc8472800f1b5400346d38da6001a368c6d1000d1b3e36780068d971b2c00350b3834e094418a507f807a41fa840c19d2101418e2209062a04f011481350338d4640ca35cc69f0d713dc60348f709ed301a47b4440d80d6103203fc06500fd0836022820c881f01ac207441380d6104a10ac045042908460228210841f01141074213808a084a116c0690459126e332849a877b011c1de4135808604d202bc04100ad01de032807680fb019403e412f808604ba250c66509411276332849c8933199424c449f8cca127a029c04100a51a76331869c9e2b019c78a416b80ce05aa1dfc047077d0f0602383c09e870e047a147bd805a1ef2789c0451e253f7e0218fdea103017c070816f02a541462cd80268e830c0411d473b836604ca096c043036604b210dc21b0e761d0440b87c10e8e1bbc139806f067e420203cc065019201e229cc53b0a72414418d50b1836e15e40f550af8af207b21e1c047078542b60db8562a1571a6c27750a98af206dc2b050a79e9e1582852c60b0d911d9e3e08766a14714cc54247898ed21e22388c6e9102a1c42850c05d016e01ba84fc0230749427603381bd211542260229088a13706cc0575099812e026c2b1500ba016087284bc6751e454256133861e89ef13ec27b8f22a12702dc7e85091888618d237cc5c900a5024637c80909fc300a40208fe0a11f0fb4029508d81b21104057508b81b2)) (q (ReplayFast.packedGroup 6 0x4b4605380a325a2158497352f99b664be464c804300824bee09b8cb4a5f3010c6d9804119a536ce6d9813d028636426d9cdb3027237e297bc2050e0604aa97ac0150012045a979c1391c2d4b9e34d92e7014e02542348eeaa5e304f473352ef814602540f8830303d54b9e96880a7014615849734d118086010466082a71a214bb644381d510ed4bae6838e1b0272374a7c0c51f1f014ba608588f8a5cf1a6c1fd8eeaa5cb011c76f52e3868620ce3b88832a5c305940c952df8ea20a7a6ccc13d0286366296ec91703aa2372968c69b25a14b6e17d8362a5b30114021833325af0a4c16952d18b9a029c04a846925a14b4e02380430082384c67f813d1cbd4b46051809525a207c496952d18086385c96892d59102049c43852d38086010470b8d03027a398a968c04500860ca416452cf814e02542344f8188da4b347c08f6ea59b042c8ed52cb8802015a964c24904051b363668ff8a58f196c32f81fea58b08b414992c385fa0bca960c1b9025d4afe1b583c907654af612b8ff8a53b00a494e4fd3805a3f4a95dc44f07794ae6055809b03e14ade0fa82330be63da295ac09b01321b0430f52b386f61032958c0e102e60552957c6850d894ab627c8158a0c306bc12c9060a05b091c81652ab834a039409552a9807606b480b52a786a60d6417852a587121982951c09501260dec0198026a543093c102529f81ee04d2686c6b10d8234341a08316a53b031c029529b8b56174c94ccff9252b4a5439c5297843a1d0c94ac7690c014a4e22585e10712103a948d1890b054a3e40087e70ba94a363f387b6a51704bc16951df85f6477a944c019001240541d04855820e042c42a5287808a083c00e80aea50b20243e885a2a50718847c852818c221a0c361527f8056015293ec49b094211dc1d0527b872a49e62c685a2a45f18ec31e922ea4ef1a1419486c6a4eb0e4c2d150118d5a4042939c1b523e549c62ea8fd90d69443e3568195221e064a937c58b0b46108c3c787d6a4db145c29784fca13f003484f526b861a0d12934c03100fd3f767ee804ca4cf105c74252658f4e12ba931c527021248c23b0c6830ec1498620c8ed0a4bf01ac0338512a4bb049c70d525b898649668fb8570a4af173427451838cda460a92ac51b2049494e404868e9ac717cc6b15251872e493e3cc924d8f46121a925c0650036002c0339249822e065a923c4071e21369e6d98da702e2350a922c29f24871d644098690a483137c24c523f8faa1d52910c30100ca01a41429220a47b0a3c083829ea4770a3c14f5235860601940339234a47310dc37d51cda39a1a9a91bc06b00ce1534289523583ca0652919c06b00ce48a27cac67b1f2948c623684bd091148be244922d853e1d643d2522b80ca019c0ca522988ea14522d8c5b10cc148862fb823ea21720047c2c7d50b45358e03580692215356e6b18d5a9b6b19bc9144d63a44236d40b98d629c7b3e144164d5b9ab638f2914c2af0d221b7440952278a5e13fa912d1c3090d488e30586349ab736a40ba8d5aa44305bc0b88d449acf05cc6b3521f84c607d410741fd872627fa0fdc1fb03fa198290ec66103fa0bda90dc7b30f8a15c290cc061048e405a85ad0b5060a3fb283dc43306e20ee483d84088d9700f43655217886e0dc42d583b8a42b018c21a86f2a42702dc0608c7ea42315a42b68d2ea41f00bc065823100f5483633886b6a4170354904c1b5015d481e288855ca40b0354901c1b7015d38e676983d51dd1382622783c09be717cc2f44827904e201a6f6cf210d1d37068f980af00ce0bda678c4191987105c6a34cb1a0463bda64acdc1192a3284695813b197532566e08cb1198632542e98ca8998704ec6784cb19962174c6614dc19bda370409c81471c72174c7044dc19b8205046c685d31b3d37066e085d31be548066a781411a6d47fe20685f0a11f0b5c34e4cf1991633a469a8cf11a5602dc2e9908ea3fb035c0648d4ca3f70f641ea8e24a05b01bc8168218a3f306940728152a3ef1f2440d51f58ba6180a8f9c06904ca02ba8f8c0df01ca34e28f7c5f700f547b62cb86870cc147ae123821ca3d306e40798134a39f111c8e751e785d643fa8f2c237019601ea8f1c6ad032615e428851e19ef21dba8efc31d05260bc278dcf1b1f3547761b390f90b0d476e23684b709111f6e3ed87ce822b046c0068114a3b30c1c35c51d784ca0cf28eac54b081d474e23a8498a3a313848de51cf87020ef28e6c72502fd0e9e17e83a6a397198c1d351c98fa61f928e3c663238b0c141d3c5f70d5d0e761ce8011074d470e3d1881aa38307142c051bf8a2e15c28dec475093546ee3ce87d10b46191424351738a4a45ca8dcc475093d46de0b28196a36b1e2c3e251b3851e0c3415751b190021f9c2ec51af8f6a46b6405868ea357192414f51a9844a3d528d3c6530d5d46960f28360a34714bc28051a180be018c8a9846f233f1ed43cf8488a33b19a434851618a4645828cdc4750a1d41de13f9076a3330bf43575197a3261b228a9c51922a546560b28510a327186430b80af2312119c2c151918c3202ba8c7c2e50d5d4636348918ba0560d128c4c1e303ba02ba8c3c1c50b054616086817ea30712ec8b35181860e0d128bfc2250bd545f63908725101645ee35386370d2145e6332917785fe1aba8bac22505e1) (ReplayFast.packedGroup 6 0x23145e3c68525b1169e05380a30ac503a664d8041008e33fc34d80871a4a15e466b80c3008632e40cf804519ca2f1c01b854d1c5e39b448f89270cd2407440488071e323e6c35a8255054e10c47f786f701ce03a439987fd0b4e0812736c0411936011c0218cb9000a33fc043869b024e39b446982e10082011c5e280150012044c18186af0c5e0c748084e6d8082326c02384b5010e34942bc8cd70cda1a3440488070ea21e9c9968041008e010c8098cb89c5f011c020806300be347c2858cca9937021c023804319360f541e58e2f1e1638ac2bc813d1ce538be02380430aee15f4717813d1ced326e0028c9b010d389e3578dbb85fe044a6c2ce63079e397a6c0c49725e9343624b8d64993700540048fcb008e010c64d83cf1dfe38842bc932a9937326c7828e230af204f47364c9b8aee15f4713813d1ce11cd60518095008e07ac0f8816d03160cfc8108d808b5b18f414f44f190120dd63a8923a8557011c0228e9926123a5a002c005008e0aac6f2932125fd0aae0208047000a327c6f480431b2a021c2bb81411bcd0a9685a90de810f021c4434005810e221c1e2800507960f441e78043054a0aac6f785791b750aae02185770af6366c09e8dbc854b4c7c6ef40058082329c1e280050f9a23bc2778ca4800b01040228c930086323464c80a7006e1cd4648819f027e32942bb8ca325fe10b4061869b000a0ebc15582a500c6017c6508c8f06e7142c95942ab808201146498257049232a43148c96854b067c80b8fdb024e0812002c041176601146498043191a00dc41e891f054a0aac12a82a70dee3fbc3bc800501ce03a41dc85ad0b5220d2155c04109e232a2152c5ab04ae1bdc3bc83b9000a0dd41b98fef05560a9441ac68d0daa201a39ac5790af61c2e65283cd194513c664d88030d82249a1eec5890b45021e1e280a7012a01042b284591b0a021c2348ca2810f15946c28459078a011c0208087259e34821d6c01500121abc1818112810f361422c87cd010e4c942b987c70e16053a043c3c5014e02546c28469010d047e1ee87811021021e22c87cd0082021c9928d2c810f010422c8d2f1a062f2c1e287cd09e2345c1b583ad010e33dc31786af06ae0b82043c043008232f40cf804519ce0304043811e875b010402e805f191233340e681871069047e1248037202e3f6c08f8200810f01140208ce70492010c65e819f014e028c01b808708760eb42198d311ff234a439887350d9e1d940728ccd0a1634342af533382264c5618182e09b0b4c5422c83c526660f4499a869310221f242b980a7012a11a46c253378f0a1cc274dc58b0b453616021813d1c6520960228e9b0492010c71980a3012a04f473c81eb03e205b40c5833f104a361299ac7cd11254cce3e6932508b21f344498047008638b434988110f9204f42b94dbb9b3236ea998c0a3012a07c2997cedb1c7f0f2c7684d65803200241d14d5d9aba38fc0b98d649abb05d40b78d5ca65b192431e84aca65704f47355329808e010c6fe81391b714c9e33486b4a64b135c25f891ea6470d4c0f852dd814e006496e5321878a4c7a63fcc7f192231e40b88c8e98ff4c8463f817319894c860ba816f18f94c7e00c800907414c561e287cd09dd4c3e0518095261707c497c52dd8be6103a470c257049234243148cf28f9b028c04a80410f9a238496e869b26164c3c0f89315079e0f1c67e849725f14c5634d92d2a61f0f14023804100320024987931519fd4c3e1e28041003200241e783c7261d4c767798cfea6370a4c16752e185fe4b8298cc301050a0d9a98bc3d51c414c561e783d507463b32987c3a319f94c360208cfca5ff011c97f83cf07aa376a97fc0470082327c1e38c9ca5f3010c02092f8a5bb010c470869b008a4b7418e82c8a5bb238434d87cd25ba4bfc98583cf07aa011c0218e131d9a04e424b8dcaa617238496e84e310f54bfe47092dd09c64c2c45e92ff11d94c2e470869b008e010444092ff0b8e233c1d78cfea5ff049c470869b0086010465a52dda4ae238208fc123023e3f92779c3cf07aa3b3249cc6e10eea0eca470d30b00824c343e68043262e4bfc4708fa5261e3e94023804500860f3c98a8e2d1d320d4c7798871854e21c2470c0a3012a07c498a80a3012a07c40208cdd008e348c96e83af11c2171c49c48e183aa171c4705317808e010469983cf1e1d4c560238043079e38b4989c13d1ce94c2e2e6887aa613011c0228041079a0f646725303908a074473a52ed808e010469a85ab1a454b4682b82768f9b4c2498182d7014602540f8930b25fa4b44020930d0f9a4bb466e47cd808a010c443887725da15cc6ff87c50f9a04e43a88771053e0d141469311860e0b4a986c5cd11dd4c26984930c91df23bc48b84d911d923be26184c711dd4bf605380a325f94c3e96a8cbea61b4c0c968930f00864c34719530fa6060b5498592d1014e028c2ad8881110e21c47c0887f08ea12641f892cea6174c0c9688043261238dc985930d85aa4b52985d2d12612010c71b8881260a028c04a81f1027a39ea984c881260f130c4435305808e010c0208d331982129c6924d118086010466082d5118a04fc688835319bd4c0e968804125fe341c96892ff0086011c7768edf1c360f4425393018b9a23b297fc0a701461a7497ec67d0ac14b9e682813f1969))) (q (q (ReplayFast.packedGroup 6 0x339c66d81ad0956322c03c8c890c5e33dc470877f077216ac3108d3091c3017412480b70df90a961d6821b264200140238041034630245df8cff19fa10e41e3836b1a0633e447082a519052386020803700ba02d447086fc99f301040238cff008632d425584390efe0ee42d586271a11302610d8005008e010464d8c09193e39c40e2852b21be160a604c0050a5607146498c0899cf010c0208cb7078e32f2604c21b010e326c0028c090d5d338e02092ff1945326e02080150012199408b8bb0992718b42c14c21808601045da8cb7078e437c65e4c09808601046048c8d1a1e1a6c98a4c098956228617e88a0875b086c9908047008a010400a800919ca324c67183c719ce36ec02080451776437a10dc3ad010e086c6048c9b0afa308467c8d0c9a1f005400481129a1b010c023813d1c2533e602380431a1a33a609e8d949843011c00a80091b7230847134c9b814e302404a90bc9813086c60483d5075a4c840238de5095a010c0238e2b027a39cc645cd110d5d086e10d8c0907aa4c84023862d265d086e0438c0907aa0eb400283c5008e1a6c317862d1d72086c295858309dd086e05280a3012a011c00480170c5a17cc2fb862125ba08b403d8f071e1a3a9c10d8d7e98130eb49908087000a011c7668ddb18ba302478e8c8b1cd634443578047014a028c04a8009002e18bc2f985f70c424b7475b822d00f63c0477c8ea51afa086e2e9821a991714ac8c34c09878a4b3c99083ad008e010c71080870afa4caa1d6c3c5000a021c99083cb079e3024645869b09de39b421c80450086012c64d8e231c0a189c2be83ad054a38a46fd8d5704ae16ac0d182db00ba0a844104c9b9f6a0012645c3cf07964c8404383c5014e02540238043265e3844234813d0afa3972604c0431bba364c967857d027a36da48bc0430082068c0d68cac904b06147f647358146005417f816a897f15f496742ab855633fc1eb8ecc85570f441e48cfc81d319b43484087800a14ac02280430082021c6048c8b097e0aac39a8439104a33e46968cbf19d2031412484ab107a4aa47ed8201054e343c2bf80a3012a4c8c07448258a560f142bf88ee8e6b011c020852b008634846918cb90ace12942bf89168557011c021882505560f646f78e2a8557011c155852b00863aec716857f0e6a4c4a412c52b07a20f3c75f857f10493026002852b078a010c64d8d8118120f2c1e88e971f9634d46cd4fcb800a3ed4604c0051b0214ac02380431f96302469a8d949f9700146c0852b1bde3f2a7dbcfb70d1d3f2e0238de718ce34d26f7c4a51101326e64d8d81878a4b3a64dc005193614ac6c08e6d21bd3606688858099370f140238041193e32941e4931f19391c2e35783590b01021e0438633097f011c25f870b1bce0f646f2470b87a20f3c6f744bf808e01043858c9e810f0014295804119363604645857f1a2212fc04380e909460f3448b856919b512fe02184bf07a20f3c7198fb58956220225fc357014a0254023828b110221dc4438305097e4c0a6c0c52b078a029c04a8d110b0211a2645c047191636041e88f0b879e3ba26c0cedd19db0f6476d4c9b878a011c8888c9b19da18cc6c04e9998ce0f5c62e4d81895a0f3c1e583d11e0512b663283d518b903a6021804119ba34b465f856b0956245a043c52b008e010c0208cd71a46484465c84a5122d001600280e9095a021c6c083d10796010c68893211cde04f47124d81878a0f2c1e88e9721be360274bcc9b18c136061e883cb079e0f1400c800907423c0a043c0e9095a011c02180871b020f640a08e2a9b03011c1e28f0907aa4c7c77e4c6b849e3fe2043c4ad01d2010c0238d811c5a021c0028c6b0af64c4a6c0c4ad07ae021c00280e918d615ec944857b008e010c735813d1c4131ae0238f0f18d60f647858d358b02344486f44ad81d20f140238041095a34d46918d2107a64c7c6894d3580820f1469a8d2d078e4c7c68c4d3580820f141e683c9263e345a695c8272039344600a8009031a044a645c047008233fc68283cd1a0512b6043800501d212b464583c5003200241d0857b008601046888cb7027e3352688c041008e010c1e48cb9027e335a645c0a70af6011c0228043008200dc00c8d23179a32fc6748cdd033e0a94645805d016a4c8468c86330c4e33e49768d35049210ec37e87690c021744207841d1a550a9604a8009054933b60238041179a2f141e48bc299d73ed491d4c9b8032002433283a2895b01046838041008e349469983cd1a5e4c140228ceb179e028c04a858109ba247c68881e9031a437a074c087000a010464d80e90aee341c0208bcf205e0eb631683ac81d3001464d80e9078a12b41e380411d2e33b46c08cfc9d2f01140208d8119c533b66768d0d9cda005400486af0d364cca676c42d008234346764d1d885a0104676ce9719da093c31092dd1a3a4a6c68a4e97814a005c2fb85f3045939b600a80091cd939c600a80091b7539b633281168b4f059414982f2895b326c020800525ea125c1c98d1681d3326c02380411a42169c0748c9b0082011c67f869b1a4a010c65c84b5014e028c2b184ad024e38be5e388d2895b19b434688070f4e12b42388127178e23222d3c0e9193601040238cff0d3634940228ce5008632e405380a30b4e0a841538d0b0ac60c8c16d45a78b4e) (ReplayFast.packedGroup 6 0x3f9a78ec1a720153c3606780569e0f02dc8164ef9872649ba75fc0c504f51dee0d6877a8637094418d481f817a207a64dc5f519353aee06a91389d73147c966421b807a086a75bc1a925593a9e06691ee9d4b097c9054e998a2e468a74bc25104312076061881c902f030440b481588662052738c253040d201601f8804995f06f46574e6b81e64b02720c0bd242538ae18687f29c53070c8604e278a3e476a712c519234138460688fd68fff03443ff4e0585f63d82649c5b5192537ee0de913e9a63178c7b8407f9fda00c4698407d8bee17cc6f7807f013601f403d8d5f0022104a03fc5f70be637bc800840f1abe004403f4def9a5e36dc03d4de5a002103c23a8ddd86f6127a6ddd001081e0e1c8ca4db7801e00446c9c22d015a103a6c0c6c30d92195c17685109acf16ac3664d6582ca144a6afc6ad1aaf059469ac5110cbe0bda698c011005e46e42094d2f8132026c1168025081d34a62fb886c9a4f114413380ae9a4b11348a54d1f9ef60a7a48ec063123a3c444984d1d8cb20bc268ac4df0afd34460f285829a1f059466a4d0d85260b2a685c10b246133e6270869c8a0b1ee42824cf7a2b63c4267ac4df23a533be19492ae99cf09741094ce58cbe0b3a385c70b1ace39025d1c6770cda19cc5d14ce384aa080211ec0c7047933661cb896a99ab11d42884ccd8cc241a4665c599004d32263348c8899930cf417d82f6998b16e495d4cb983ea3da2659c0cf259532be224850b0abd327606a81e9238a0a2a160c06b00860b1c16081f90cc20e240134b13993a2bcc25d8b12993b12dc2608af89937089411d4c938caa193c32d81f918fb09741074c7b806201da610c05f01ca06947f24c09897a130c2648b60922f3d440f448ef81a24b2a25fc05700aa026c1d6c0111e99037e33580de854b0a3c79140df8b164a1434740878b564af2002c00501be021c1e282a507a2010c1e5931f1c490a960218041078a32fc1e4931f196d001606f8005010e360499082a4800b037c0438005075a12fc1e5857d00860f140a1931f1bf512fe1d680430082037c0438bb5097e1abc4778c7d18f6010c02080df075a021c2be85771982245c21c8cad000a02d40ba80410086011465780370c6632cc12486f50e6b1bac03744bf878a1ab498f8c20875b0f1404380df263e0a960218ce707960f3c71140df800a04e499084bf000a037c04380ff026e3c7434d83c5008213b4332849f08ea1cd41d6857918120f1c68d84ab12260f1c053809500820064004840d1a2a106427c82a5104a3322604c579014e028c0208019002a34bc68b84ab1226103469484f9083a3334152818502d51cd60538041003215f42bb8cdf0956244c60486af0e6a331427c840d19b1322e28c846f090d32267e286b4990f0c346954c85a3ee15d2641c577225d3206332866309cd31f602f805d00c201044778c7d05ce3202477c095001242d2385c17502de357a25fc0050272001409d8041010e001407f83c50146025409b8cdd264234641e38d2d097e07c42bd84a11a6612ac97444bf81fe4b3c250870a81bf001402080df097e228609c813b1a0912fe06f80870086010465a83d11c31037e00280ff25f2010404383c50086037c65a83cf097e4bca06fc00502724c84020800501fe4be404383c5261a0f1c25f8d02810f021c0028043008e037c367c1391c25037e1e2931f010e001406f86cf02722282470c3970a4a46ea450c04700864c5c71546cf8c5a1b3a385c1e510a91b3e6c0857b078a011c45084bf0e161b3a450c3c50cca3cfc74c46cf808e010c3678147027238b2367c57d2661037e00280df01fe4ca404340df800a050c043c047008200140218cff1972021c06f88a08437018436740df808e010410d8d23008632e406f83c5014e025447788e108d23482470d3310082011c0218cb906a6342c0d5804519ca0d7467a8249054e23840628c831fde203402e8ccb030a321a641d2ef0082011c5e2842b1a3e4b7435748ef808e010410d8d23008632e434d80df11c2079417048e1808a011c0208ce5008632e40518095216207a40f58d2506ba0d4c2be81ad19ea342c6908249018a0a9c217883d1fdd086e0208047008604ec65c4087800a010402383c5043634840438d2307a6344c07f800924fa3592043c041008e086c6908087000a010c65c80df19fe2f140938137024a335c2bc8d250d36238435785f7085e0114023804119ca320c477824904ae33d43128d2691df32140228047008233940528037002e024437b87170eca1ccc4778cef045a177c2ee8d1f1a4e4ab48308ccb05da342a642c0a5008e010400b806100c633bc68f85df0459320e04a80470082002405c807b190d23be12783c5040a16942e748e186b20b8210dc0050082011c0218cb9010e086c450c13719ad086e0208047008632e42bd857d1a4a129469140878082011c67f8041008e0f1447790ab1a4500161e280a7012a0014234821b2642011c020808719fe33f41e38d02875b011c0208cd519b60f1c66b4087810e001478e42a599120f1c642400584364c840438005008e01041d682a51142344c66b8c9f0afa348403c8421190d228664d80411142327466a857d1916347468b48a18082010c470857d195a12ac64d8c0911421aba604c52b192523861b583c70872326c020803719c6)) (q (ReplayFast.packedGroup 6 0x840118d92884b206c3c78426868f0d1c17e913f084a47bc9059199066a194428882ed20c21b6629285290a42268a212d13f05fa0d1c86b8425245e14944c688e305fa14a44d491990ca60bc418393892039109689f8347080a085c17e90d70a4a1b64212898d8a52269a471c52913051b6629489a4884b14a44d485210cd2268c2c691550fca202c3e9869124ea12d49b4898e868f0bf486b88e305fa44fc956935d068e4a0468e9373060e0cdc83084250db125fe25a9110884b1a8421289a715f22d844bf86a6884b26343508af50cd610948b3498d8d420bf49c18f28868f238c1a38b6d16d61a7c334916716be2d321a3d13f11c61a841a389a9134e19a48b384b5133e1314260898f26d2268a1a3c8e305fa4ab49178a170d4210141a38afb10021f542c6928f24ea17ec57385c915e910965898aee868f1a8417e8405068e466432982f1060e1a9c40d8f290ee21e3c1388345047e0714036858308aa10921a3c6a1068e1a9c3e5880912fe4064562497f8ee20bf40e8938306910d1e35082930d4e1f2c1a38809203a2d8a471c2fd227e4ab49ae88e31a3a4dac9b98307066e41849b392ed021a270c4c6897f25fe3bdc9c4c8130ee24e0c1a152eda6fa4bb45cd537da5fe402a9b3c6a110021f54979c58d217b0e5c2d1506180d648442078019015e41dc233823f229a160a471d2ad227e41849be88e325e6270c4e2869f25b23ed2471d13f05fa4ab4917806b080a2c644718b110d3e34d40b3839710364d9c3d19077217a4e1621f857ea5e744fc17e935d080a4bcc8cc8d350ca6059c1788307021a4e145d283970d3e1a9c9b387711f594bce5cd810d25e6402a9c3cb1315fd4e1680584b5097613442bf843f08c6119c4768dc0a0c30bf489f92ad245e41829aec099015a09fc207823f00223fb2917c285047546c6334866d13651d4e1868752868f1c943b881d105fa3d541788151060e457c1a3806d04e208fa830c2fd26fa46c45d289c30d3e04341cb881b0f46418424751b1899a4d749178b19021a1a7c1cb881b0f4646c29bed2ad05fa1014350881b072e1e3c9be8426a45f48bc9c1c27104754e062d18f2123394dfe3d1848ea6fb01b4120537b8bf64a3a2cfc3890b3d4de6335868ea487490c91d522f821a133491784cd03a240f28e6c43f23994dde23e81690a214dd610b84051fcd3be622c8ef8a6e70c8c8f753718cb238129b7c43f081d4d9e40d878f084e01b412152ad842e44fc17e840526ce4dac86b8fe7142a3f9c1cb92ad13862b8c086923b0eaf1d5c3ac87a30d4e190424652ad9fce4a049b292ac962b037c58a52ad9fce402c06f92aca6db0e5c06f536b86661a143635367842e0bf420293671fce2db45a6936d26d62d7e25a84c509822c949b48b5ea6db19cc34f916726d7435c5b5536988c615fa9b3c2fd21ae085c89f84051fce4d7c9b28ba513862e0c34f810d072e11b49445365896a4d4c9b1c4bb09a215fc2318b30a6bf3f9c9af810d20162e9434f9361872e470e8e1848ea01748bc805535f93864d764d789c50cda1a7c8b3535b872e48929acc29323d94d5e2999258a6ab0e04223840ea6a7133425d8fe716f54d463ce8397090d44fe0b2913ea20305ac8804d1d9a3a1b1a791c28f08e23c8a918c1510a013e0e7c19230a51f1a842c6928ea69f3e4c713534d83d2160a323c6470bb14d2e0358ef50932126c1bd810f004d4d263329198a68f19cc29d86dea5db270c58b81d125d937760358027022637729a2c0ab06794d0e008837b267d4d063f287d324f14cfe24f933d81da044a479c00511e54cee1869110a67303fc81153338cda3d82998c023265f004408b532d81fe0a7a995c46d0fd53efe08584d51f7d4ca6085829ea62b006498a503da07a1a42992c2171fcd3efe9178fbea64319d418686b6a62f18e43465315814e1052989c0d703294c363d187d6a6133c948a950c18d061712416d0c110594c0e25d84d116614bfe26692f389762dea962c307061a4b1457152ef837203cc0b5500b8d2220243a8879d2015456e183915b0d214bb6183833315c61d4e3a9923aa5d31a7c81452d9897626ba93ecba517261a7c93e52cfa35a1f92966c7cb0ff620247bc92c18b5a1a3a956c10d13814a6e3d1848ca513470c246527d9e4a48c2937c69b19a53ace331866125861a0419e4e599d5e39642b58eb2a05b14bc2998b46961716448164b0196163c44580523188de49b28d7c46f24da19a48d74e938a763a4a909c67d22453e2e23791531f16121a908d1db22453a4e1868e92a4170cdc8f7502b869240ac3474e399c7234128fbc53b24b947be36391db8c9a1aba8e6c44b0c6946c6266848ea3470a0c12151a1815207c2413c8270d21462e1d785ae8bb716442fd85da9ecb0e547b2518789ca15fa8add02b1f3944fe2888651233144e63ac829e8db32d7c4d28af716d62d347ce866d09821b643b74fc59f8a1ae2278c4f11ded44468c58ef6a183202c80e50bd896a123c243810d08da26ba85acf79053d42ae3fd8f79247540a63e59028a0c312dc5c1502d8d4246c2475c00511d5408e0e8817aa02719f436344cb8996133425b8b3283df06c40f74fe78d423f9a805d1ab09113f9e2c691b09faf04348e64fcb8d3e19a48b34fb5a0461a4a7b8c66d22cd3da616c8c4e9ec313048b34f3f834e) (q (ReplayFast.packedGroup 6 0x49e203ec0e7068e17dc2098011004601f4356840517223efc5d0913f12e52e8634f8a93022e14640cb815126112e461a380e70bee176c800843f172215fc25a84050b1a13b42e4839724f24e043e787e120c12e46800843f0a4a15fc25a86a1152e11bc9ad45db81ce17dc2028de10b8e176c2928a9b15423be42e68a708bb70d1c0738413200237842e385f7015a0094116802301561ab42028b910d4214942c68ba126a617345fe846f0bb6293454c828f0cea3e0a5feca8f15223be45354ba191c605b48664b918bee171c29284050b9a19c2152c58d0d420a94525470fa6b20cf429fc2f10cb2053e10685c481cf0d1c0a78411245e2ff40738dbb1a2225ca073c0e70cc646620a7c347245e46bc0738f5b080a4004209809b087e00441bd85c70b9a014c0a7830f072e14fc29d852f16f514fe7828eff1a360f3c503453d88b23c12187cb8b17223be459c414f973a2e8477c8b4481cf0d1c5fe922f1bc23efc515846f0a320d1c208840524fa270c4a485831a2215fc0e28b17096a042c244879b0f4a1ec43b8870f0eb213f41a483450296053c14f853b0a7e14f4187830d01ce02f47f7527d8a320d1c20892ff0afd3efe5ca8ba50a323efa6f0c347245e37828d7c5190a3e2e2a6f0c4050a4a37849af91af25d22e6a8d7cde10a4a46bc93e535f8a4a4ba45c94de18a4a2e545d28b9d0d4611bc266935a8ce32a7c53a8ef91549176e23786a10b2217ec3388bf30bb61f9441587eb1bc21ada97fc4b51f95297e87f82f48bb7164423786a10f661f8c3fe915314be176a962c151042e0bda94dc5fb0ce21ad28c3c46f244944063508f24906b0a3c41a50298a3e46744048397237533661cb8cd90f42121a759d0ff1efd3786183828d05e13606085900a97fb36045fe913e9baf00941164dbb97ee40026c0c34702da0bf429384130046400405680ab087e112c8b788e317fa004408c816b06f60e241c380251b0204346dd91cd04e240a475982e9072e37846ef86b31bad40a634f8b17258a3ca26ddc34717fa149c9748d818a4e2e54351846f021a0e5c9444a5f842e297a6afca53024e2a3203bc0c900ed2a8e99288e294bf054414682f691c705ac88082f4868f10141a385f714be238c5858a7f253625aa471ca5f068e17dc53f83470bee238c52f8aa30bee25aa551caa3068e297c2fb840515062a0429485c725fd2a8e52f83470bee1a8454185292051297e1a385f70d524d7c94093631616297c55189c326da2702551d187154d297e1a3935f0d524d8c52f8aa29617357c6dd844b1b012a8e94085f7080a4d944ba8aa30a4a357c10b8b0aa6cb4a042fb84050a4a0e5c7f380df042e355c4b84d2fa5ba17dc356806b0d92347422586191a5e02ba9b1c67d2026484c361840f25260e1c28882eb0cc134d610b915494bf149c350834726be17dc356840510361c8c086852726d64a047f3928f042e17e469a8d1d0d860544191867d02f6072c52f535f868e17dc471935f12e617dc89fc10d0a4e44fa916d22d091d4d7e1a385f711c62ff44bb840521994d769bf87d6a19b0e5c29286a1251e20047f385ff0f1a109c2118219017243329a9c29323be0c7434082d519720b2a9a6c68700d62d7c8ef850d1b6e07ec9ac802691c7238c6af516982ce0cdc28886570d8d43268b485d494bf04343508a6314be290452c923b0cde164414790c88cf30a3c33c86d48c8f1d443f18647053d462e2c885fb23153eb61838faca5ff4dec53e4c8583aa3212976c2930d0e0b3a96cc4bb09a22cb2905d20b10354a9617f90d6a4171e8c68551efa45a342a8b2cf7522c9263625a9166868f0d1c4c6920b23de4a944b552ad8cfa1b0a952c347131a47bc53f840525374a6c294928f0bf21b0c33e8a80a5371a8429487fb251e202c2fc86c30cce1a3a924c679204947be1a3898d241647bc4b9922f8a4a4d9a905c2ff242236ea8f7c98d26d60d1c5fe810d0a4e0e5c3ab923b149d461e086852726fa402c25a936299b31f5493c4bfd8a4e4d9a4c6c98d1aae33641a38bfd0a4a25aa66cc52917fb0d1c66c8a7f19b20d1c5fe8a83080a1a8440087e717e62a042e38a7c97fb2ff45414cd9931a355c1a3918712e60d1c4c68d57230e336284bc28f212d336666c8ba69aaf0bfc6ab5187868e4d9c086913ea2830e1c952513f95520e5c34f881b0f4612342368a88a0c32aac5f98aa29bdf118c8c34d9385f6435a5fec6a120512fde056809b13492fce2c885fb0ba92e9e2c686a1221526361a3898d174e14a44b588e391c636dc6f78d92974f14944c6498f85fe059428886510d5d26364c6834726ea29fa4c6c98d174e263c1a3937512e52e9e0b291590ca214424c7c98d068e238c6db816d023204346f78cb926aa263a5afc2fb05260c74179498f867e45643288ba717ee2fa45fe8bd30a221a9c01f843900ba054417687250eb205ec5f9923b034602d412a9140931b0d1c6f78217080a2d7c4c7898d1fce270c5d282ff02ca065c34f83970a2203fc40d846b2535364e17f8165249126364c7834716be37bc10b8405131a4dd496c935e931b0bfc0b28197131a03fc805498f868e263c5af9375154d2d7e6978b5f081e0e1c86b82e70a212d7e05689a5851647324d1c43f2699263e086900b042e10147f39364931b12d42028511070e4d4c9c2840e91c7) (ReplayFast.packedGroup 6 0xbfc9a584b5055a27dc4fe86691f063ecc01286650fc6455410b870f0f662c02156c6a10cca16b415685f70c8e19a45c7c521171d0ab6290858d11562e3c7c182ad14964d6454c4b8f8a362e3a471c0230d4216b48158dbb042e0bf44714fbf8a42146c584464785fe191c10b8fbf048140ae1a386690c8d3f66334866d16f1191e24c849f096a03fc348864710113efe17f8499093e12d407f81870d220bdc404828d25bd3ebe1c7841306f60e1c03e85290d4216b268fc51d0a462a3a666c30705e916b63fd8f790932127c25a80ff0b5a459a4d1c0ab134529360e8902a934b104c0129001015a08b401180ab0136238c35689a490971974178438f871e01f4425866522b217dc4ec417f851e041c68f817e8fbb19cc2c685fb17e60ebc3f287dd0b5d0e3e425838f00fa29346664f299e421a32526c66522b24b742fb847526ee1a84202853f149a4d344e34a4d8d4219948ac853f10021f9c5f985f71fce085c8ef8a4c8a7f1fec7bc8669247614fc8b34ccd88ea14440b3866522b22bdc2fb89da954b1a843fd880b26f22a921c7c07d08ea14440b3866522b22bdc69485f71a1e10142948ccd16aa25dc3348f23096a0e3c7d94f2388ea12648de8d2f86f6345601983a0999b14a403e866522b217dc6878dba96ab118c68a4af7864634ba531d16712eb1fec31e90b4909701f423a851102ce4ddc687884b12ea2e8457c497580fa343c5aa884b12ea2d544258a6300fa11d468793770a22059c5d08b5510962a7423a851102a22bda425cb5500fa11d4288816726ee343c7918ccc871f163423a87d10ea21f8c8aa85d504a6212c4b482190e7a49e41c6838f093e1b4407f8291053d3c8e23a8ba10a5236ee290896e999b01f46878b55199a1a843fd87d3101636ec25a8f229b774de47e58971250225da666cb5500fa11d42888d0f26ee059c5d089c900fa11d428881510d421fec40d880b0fa61c8c6668f23096a3bdc6dd936b14953c8e23a8499071a49e26ddcfcb153d333681180ff093612d43494ba19346103c0128019002237724d1c09b13452d9e1c680ff093d2d96149832f05e12d562fb934900f92be6294852113792bde35085fd90361c8c0839022855b0c341478ef7267636d440488071026067c3f1875b0ee2175415683430bfa2bd606092c895934ce48de49bf8a52257a4bfc687199914fe07f84b509350d1e2908529137d01f603e853f14fe0d1c03e853f16ae146c2098389070e4004225843f0d4617dc8b78af712fe2dac90987990c6a2db45648271061a3ca24bfc7fb10164de45b29281203a2db2450c5fb17e63f64906453f8a7e01f44e68663074d1e6633182930d02198237cca790a2e29ea29fc53f174201f41a38f5b2002104c056843f0896009401180110712192c11686f90c962a0237cc43f0896192c20280ad23be02ac17d86f91a2205ac17b8659029e25fa37cc43f0896477c3258a450cde0a3c21f844b0c96477c04d807b015602b417d84050f32053c32c82f105ee0c1c0b592530ea20a7c07f8199254e13ac37c868f100e1d6c45082ae955f11c453b47998d421a3c404905d0f3125fe5418f8314f91e665ad8f8316a9192e2fb916e8a7f01f429f897f15f201f49b58aaf051e4a0457a85910d420d1c3378af1080a4004225851b0d920c1c57784710f32192c36a87b90dba201c27e82af094a1a324bfc53f00fa0d1c9b592812002112c89186c90cce0c1c5b386a112fe2d645658b4f0b1a146c791497f887e2dbc2fb85830afe29140e2897e96cf1a845b38b6f0bee291492a8b5316aa14849244b6fa39a2da61388afa96cf1a845ac8b6115962d3c2c68b5d8a2e3c8a57dcfaf0d1d14fe03e83470a7e2bec57884050a364dec6dd8af48a7f0d1c03e853f16de2d64202851b251e17ec6dd8b668a7f0d1c5ae807d08223d6c2029001082602b42258025070e0e245b486691f063efc2c1857f038a12d4348880910261f8c3b8915506920d1410b8271060e473435486ad26b214fa7dfcb550a364ba27c1c669259e2fca5b4c6a116b6146c3fd8dbb10164de45b44f4785260be26f6cded24f12d761a3807d080a2d7267bc4c119ed2d765ae8b5916de2d842978f2716c711c45a74b5d96ba2d8c28d8dbb8d4220043ea85c903fa49e25b1cb531e8e2d6a5aecdbb16c62da45ae8f478a424ba25b1c6a10cd61a3c40487e30f962fcc28b8b629b772d4c5ad8b550a424dea5fecbf31fb24a6a03ec07d068e2ff46dd4eff8cd619b45bf4dbba45e01f45d0936b25020d1c800843f0896448c36486590c9a0c1c1d38eff0b0615fc25a8dba9e0b0a3c9284dbb9e0a07142098025200202b411684051b761ab417b81511e8e2e4c073c51901cd3d1e8888a4e9e0b2c5c1cb8b149dff01f491783472002448c32c864d0cce0e9c8d78413004a02b411684051dfe1ab417b81511e0a2e6c5c18b93096e039a782c68f10121ecc8a98a929dff01f45d083472002448c3268bf7874e2fda6f7cb9b17063c445c94de1872a49ec6efd24d0fad376e2368b769a374c947aa4bfda42640025d0c3470646419436445db85f60c8c3648d1d089618646eb841481cf0e5c7c5407d868e039c2fb8413004600441bd85db00fa37bc08b922f17420e5c5498a89021614ec6ef4ba188263d6c2e3837b151a2a9453a8397075e042c6ed4b919e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x3be4598414f855a01fc2098025200202b411683890046112c0558f5b00fa01ac202853d05f6176c8ef8a9b0a4214fc0b58f7f029e0c1c54986a310321ec47888b851dfe14bc36f453f8a42104c012837b070e004498a934b093e12d407f8aa90d3e298a29ec2ad00fe104c0129001015a08b41bd83870046112c055807d0a7e05ac2d6853d134a448c36486590cce0c1c17b86ad16de126458684b50d46459a2d6c53f08260dec1c38b8b13761a8c29485ac8a7f104c1bd83870022009498a934b093e12d407f853f0a4216b43518a928a7f2e2c351851b14c514f629185171369059e40c87b11bdd01fe03e847500fe059c27091d10afe12642318d2e82cf01f4332807f074e11d428881671a1e0ab429e915915ee2d544b98f23096a2aa4553869f0cd214a48b3453d80fa01fc23a851102ce4ddc6878ba080ff01f4332807f074e4d8c68782ad08ea14440a88a9b12e6148c554869f10361c8c208c1070a4607340bd407f80fa0ab403f866522b217dc54d8aa70cca45642fb8d0f12e611d428881670cca456457b85f702a210142918411096a46f424c80ff071a2aa434f881b0e461e3c0bd856d0845104633291590bee19c203fc07d1a1e0ab4332807f074e2a9c54d8973250211d428881510fba03fc8de8de5093e12d42259123071a1b24333915b162901fe156807d1a1e11d428881510a7a17dc03f8ba513862c5c5cd8af90d3e17f21a3c107082101fe17e84750a224ddc6878347096a46f424c803306f6103c04d8f4900fe0884120434780d614fc1a389c50d3e19a42cf434780d614fc29183471f962c621a3c151020e0d1a29fc4750cca2e744dd893b0d3e19a429485ad0a7e459c1c68add096a037c14991bd173200cc4bf453d855a2a9c03e82ad08ea343c2888151153614f425a84c1237a03fc4d787dd8a461f742088a608fbb1c843928f790d4e190c14f453d80fa0ab46878a9b0fba14f44e247dd8a4619c67e58aa88a7b19a429e89c50d3e167e29091668a7b148c8b3869f155110462919022871f130426b8b30868f0744291917d02f50ab603e82ad068e13842bf843f0822103c23a837b09310d1e1a3807d055a4004209838706f61264271843f0cca268c2fb85c7242610141c7859f12ee4dec548852f14de0e4c29e459f8a42146c5c48b710fba2cd21c7cb8f0ce10d1e156807d0cca4d8c15685c700fa11d428882ad1a1e4d0c207843f0b9a19944d185f70d5a10142cf935308ea14440b39377025e343c1a388a10a4225ec1c7937b135a265c2998459024e38d24bdc6a1130e20647f3928f051a0a3c78c82170bf60bc48ec8ad0914322842948977a51e17ec54c48a1935626e43ee8994868f0d1c338459f855a173403e82ad1a1e11d428889bd080a4d0c2078665134617dc4bb86ad015a059c1d0800f1b6e167c3cc833d12f60bc4146898711420e3c186852113163be44c049878a46041c4c349bd880a11d49a1840f0cca268c2fb89770d5a02b40b3933f093e12640078db701fe138c2cf8799067a0bc4146897b0a42261e3508f4492f7261c4bd8a5c92ef054435083470d4e1c945328a9f0ce225dc2718ac8934745645fb497d861a1ae2450c8a112e125ee18688a113721d4e08381cb0ea50e3e4be838f12f5261e56d8acf0fba2af21c7c53317f90ab603e866500d60e3c98a82ad0e1f10442c19001082602b40558025004600441c3837b0e1e377424f82ff03061abc2fb822d0c8e3dfc87f865922450ab61c79001130e4dac8918659055a26f403e8665080a268c17f86af0bee1a8440c87b1153a2a547888a8a9347104c80089bd004602ac202816b1a360dec1c3849f01fe1a843fd8f79247629424c3c38f055a26f4209837b070e4004225843f00fa10144d189870c96127c99282fd0bee02ac0568241030e297a4dec51b0a422e324c3c38f2002112c21f89a30c960bf42098023015602b41568405130e2a8a4d1c38f055a01f44fe8413004a4c54008934b080a268c4de85c909dd27f61c782ad0826008c80080ab02d6261c01280ad045a0e242258f5b080a269417d91df029e26f635088010fce41824d1ca950a2e2a72471c67511c5166634385990cc1262629d852f16f9261e4c38b8d0a3a26f24c3c5170a4626da4c2ccb905e1238e18686de829f191c32c85c5029e32e413482f48c8f0bdc179826504590ab61c7931500fa0ab48008413087e112c012802300220e1c325870f0bb6191a387cd111bb9191e2098025200202b421f844b0c9608b48ef837b070e004498a86472696127c25a80ff0c961c3c3508a628e1f2e3c334869110121d4414f828f0a362922323d001087e112c3258413004a02b41168389004602ac17d8f5b02d62d7c17b8659029e191c21f844b0c9610145528f8313a9191e68f8dba855b0e3c98a807d1f5e400420980ad087e0094008838706f60ab489186590c8e160c4d1849f03060bfc17b92110bee08b2323d36b2246112c36483070cce191c17f934b242212d42fb849f01fe1a842d6869110121d4414f828f1496145c5244647880a191c4c4898719ee2612323c6a116de17dc6dd9024855b0e3c209837b070e0094800843f015602b403e866500d60ab42c189a3093e060c17f86af0bee08b475942ad871e104c1bd8389070e00440129001089602ac0568faf262a3d6c03e840511c6) (ReplayFast.packedGroup 6 0x20643d887cb10560bfc35c8f11060e25d449d858b0b8e2b82583c517114220643d88aa9248e2a324bac51710321ec43e5882b0ce61ae4819897509ed297e17f8a5f14c629824bac30702a20a3417948e3884634d44508a5b152e14843e5876d12ea238c583893b060e3e82587c5170986486c7884b07a1462b3252fcb07161e297c58c50a383aa496a4bac52f2145175e2c685d68dbf25d436f4d35884634d46dd4e93a43a191a6ddc16505fe465428a89971a3534d623a8e9297231a8c3508a92963f3e848f0829e962b1d443844af79f2211448094abb855a12ba4dec4490ab526e694685d48a031234986927888470bfc57b85210b9a198c17f850114e226f422c839315260594357926d0a562c5423a8515080a3c8c21184b5137126f63518a6108b226f2280c6a10a020e4c5c8478f82ca48a2280c5cd157614043508a5514d605943c784751a1e14542958f23096a48423c7cb15163d14063c786a105fe20642038d350a023f9c1468151042e0bd4183928f0bf24ab429586a10f961db49088f45028a0d123c7ca550d42206c3c784590726101c2114abb8b9a456c2408b150a3e36ec9628a930a3e1a8455d84590a3e26f255dd0ab15754b165808ab32157042c8554dbb872e147c26785da9a6b101c35188191fce4b1428047a1880e0e5c6458dbb0f4205443f38d3505ed4bfe83483a09543168c2c58aa0a5c719f48474def872e37ba58ac2ff02ca3a4c96791950a2a191c2aa85570536103c9978b1494bf11c452f506b851e11c483552d9872e176a187c4710a5a0c3c81945018f621f8428052cf801e00848ec52a78326065494dc02f022d4a2e26c84c3163949f626984bd165949b60b28b0b0a254956350881aa4a719b48ae524d815611a2924c5f9246314ac956522f81ee04c2913c2ad1e2148460ea9258a41b003c0108116a3df103c00891d9822e40aa749c16505fe3a4a8ebc031032d1916238852d1edd14062038f1f0a02191429585d50bf24ab23eec4890fba49628dac2b705e1461e68d8514a2fb45ec04b81b5221d45ee17b91d705e52bde56e816515ed45be08591ee9d27197c23e8647001e3a4a8adc33312752b761918adca27f0cf47bf51118d3e1a845d250e78892103a6dbc16505fe053c57c80ff0ee240ac0c9800f038a191c1a2865f060e14546db82f4a19b0264887473d8da21cf410c4d8189aa36027d7c2ff1f5d42fe29586c69f330bfc7cc50b5851e0aba2c9c6a30ff60a3c40d87b90b253c9e29592308b271a8c79387eb1e3e06a42c980e120c13e0e2928f82a0cb19bc812506182a6417638b86d29f5f19c40ae81611f5d40ae0c990bf032d408e0078025073d3ebe8ef8cb90d0a26927ccc67102ba3e625c5c6a30d422e2a7ccc33326d64abc7c5c6170ab53e0e290851b16a53e062908b2091431a844504f5b88de489a77fc6a30d422d5a77ccead1aea3c1c7504eb38a3e14645c64e93822e33da5b0cb8d08de2d824cbc09d132d37be23692248027019c0098ccc9b7714647c5422797320bc20ffc01703fe089c05744cb9b76132c26d8c09169d36ee6f792d91b7538d62998f809bdf2d245b084c516413776033801d0c8d36ee59f84b916f934c670c8d05027a3992697d1e9026a02a47bf4d1f825e0b2257bc67d06462a947c884510ab6027457b4d1b8892158267bc2ff162a0bcc0da8192999b0bcc17a806917313216049809d03e248aa5fec2ff1732009c5fbc1610c8d261617f867102c226125d0c4c909ba2cb24c2c2ff0ce226140ae812e973b2a548198a8a97330a6414d8026972b019c0328196971314847a24b7f8d222ac6337866d15612b7617a82f300d2196456e4b6fa6e22a9259ac32306c12c560c98197019207c2588c6a30d422e4a56ccad915aa297c5714b018d461a845864af9902645ea57bc1bd132d2b761918f7f05ea2b6e13386c495a319b43378ace930b0a4c1998685130a0b4a564c2f11a621982552c3230d8d2a8e40c87b11e3d2a7e28d8cb095230dec2074a659f320a7a531c407130d297e2968f2693fb1a8c40c87b1248d270e3508f70937b136464249bba35613fa4dcd1b50add26be0f0836292ef11ac32489769357054417946b7a5c61ada4d2c31d05264a2a4d1c46b0931265e05481c31efd261e28b8986931719bc7b049878d4220643d888010fce14bc74c926d02a2191431d85d90dbe085c666497f81fe49124bdc533098232224bbd32d093d25ce0a8850292771a0414985ad85fe16b2450c69f0d462e523eec0ff038a064a387c1510ce30a4c19982f28bfb0a4c19982f08bb71a8c8c345ad85e60bc40ae816119724a2a29ec7510f510c3e3da87ab1edd0ab63d587b482cf19a43378ae4829f298c03fc6370c86491203ec06b00fa199403f93150e1e01fc2098389070e0094800844b087e3d6c1568405029e192c29e85ad0a420c3c2028b930d46059a2d6c0ab015a2e2c5888b9b2426171c3cc8b7b173a2e6419e8add042a3a4a29ec07f2002112c21f814f0c9617dc156853d0b5a448c3648667060e2dbc4fd45ad855a01fc29085ad25d22e522d6c2ad00fe14842098389070e01f433286a30b5a4094333866f0cc20a4c57245ad8a4219a429fc6a3204914f65c586a30a364094333866922462e720a7c07f055a10140a78a9b0a422a9c187c5c70b9a0c3c35190e716fe)) (q (ReplayFast.packedGroup 6 0x22be19a86190d891f762a886c88e1f22bc3ee85930d460bfc458858d0ff61e842c986a3169e1fac551870f159522c69ad8b6a8fbb1a8c17f915b0fba22c49ad8a7e91631f74351858d0f4229144fe8a76915f059c4578b1116b237bc5bb48af82ce456c5498b91149229e4542858d051e19ec2369250915b46242c348a9a3261b0a3eec46f155d164e2378b628b1f2b243624423866a2b6c1784167820a15346b28b0b131d0416082816715350a9617f832315ba1b140ae8ab682cf04143ee829b0532197c0b382a5084612d424d8499022222a4456802709ba0e645364423854a163435081050fba0a4c2118a4b151e20d42388a8688472c1c21181050fba0a4c4558a4b151e164c5434423854a059c08287dd05260a3432f8165232a14542aa8ad112fe3792152c423020a2a720b3c975020a1f741498adf02ce2a3c28c8a7a82cf29ec5258a8f0cde11bc15241058fba0a6c14c865f0846294c0828167096a126c24c811109b6252c4a3802709b20e645a14167820a294c3ee81670b1e22bc28b8a92915f1f74529810502ce163c14985a197222e6a2c7c293051a197c0b291950a2a11246f280ff248a19b43378ad282cf294c2118aa6820b294c4ba8105099a29fa082c7dd052625d452985a102ce05b45b38adf11422a4c55488b1115e29fc527846f0a5e20d4348858f1012201c3ce87b31e3212247ad8fb9020a2d7256fcadf0fb92d9e28f8a7e96bb069c8304a8d9eea0d9a4c3ca8d08e2261a529cb6716ba1f741498a530a2e136c5234b678a421f7456f865f02ca36ec8ca85550a2a379407f86a1051a3d125aec4230b1a1a843ee829314a22a2c33d8b6716ba2a525b3c975051a197c68781651b7614542aa8de501fe2e224d5c53b0a3626aa551c6a10a362a8a453c4dd1bda2d9c9224593914e05b42c945978b2e332a4d5c47110364d1c3dc8307135613fa3eec7dd13a52c063d38f1908e214ec2578f9b023a4c424d1c38d134520c641884ae8fbb2c0426d87dc973732c45274ad99ee22a223eec7dd16022e6c56c4b9d8f2e1cb25cdc5171f952b663ee8b010a2e1a8c17f8a4715b219c40a88a61139d2c6e3518a47130a2b667b88a8c948f1a8c7b88cb1148d209e33488268fbb2b645808b1b0fb92d8653c8a49150a11b441a4b1b8cd21a7c58d8b611f06459a5b0c4c1099a2d1a58dcb0105fe05941798307162e40a458b86691f8a29da58bc4c1099a29da589d265100d294e2908a5317223d845424b019602145c35184f308462c5c5898b5f02a2206c3dc8b9c962f2c0428b86a309e6108c40c87b1162e2c6c0a88b9c96370bfc1798307268e2a2a58bc42316022c4c28b86a3162e054421185170d4613cc40c87b120663e645c34b1785fe19c41798b1b060e1a9c3b88fa09627108c58085170d462a9c2c68a5120d62a2a582c1d5024e37e2580c97515b327440b282ff05e6199423a8d0f1b761afc7494a618982494a529c66d0cde2b324c3c83514a51f764ba85a10fba22845308a828fbb168455489750b422a0c266851f05fe059417b82170d421fec7f3879f080a14546b2846b0a561f724bac423153a108c2d0911105fe2b645558aa7152a16344c3897515152b6621185a115b2147c88882ff02ca2b7c179830715561f2c41586b915152b7e2d0865f1b752b662118a8095af14948c14ab78c2e26ba530c4cd0a3e3ed24e1cb91196229223fed3410bad1be6062824d1f9d168637c82ff0ffa2b740b285a117163ebc4e18ad114c22dec5678b710b1a0a3c28c900e94c31ff47d785a105fe2b740b286f913862e2c25d846d14c22b5c28c918294c32e2c41a858d235e32c24e1cb8b08462e6c5be8b611d662b7c2c689fc8df329ec2d0c7fd1f5e0bfc56e81650df2147c2d084cd138629845698b750d4632c2530c6a10b1a29842378a47106b19bc41a4a6199622b324e1c4cd0a3e0bfc56e816502a219b48ae89c315251ff63fe82ff14f62adc5308a9b0d422b442c68a87149612ec2368834956f108c54e4a618ce205947cc498b8cf6493a3fec7fd0df2147c2d084cd13162e4465891831f32291a4c5c4cd0a3e36da2d0c6f90846262c2d084b71515168628f84231f322a5453085a10bb5298628f8b110ff62a542378ad90fd62a2a4c5c423154e108c37c82ff02ca19c428f86a10b1a1fec54590a314a11ff65308b010df2262c266851f1f321ff46588ab68ffb163452c8a410cda11b414787fd10122dfa530c2ff02ca19c437c898b099a147c52c8a61148219b423686a10b1a3c124c5c6f90a3e108c5828b17162611b466c46f988462a0469a8f990df2262a69ac2ff02ca19c4290898b94fe29dc52286a113152aee33d8127157526be30c8f75135e02ba55dcabb09fd2fde85d87ce8b271a8428d828f1e8a11c433d85928a7b0a7c29e84ae971f0bfc0108bf695cb0bfc8be4a63a0262bdc2ad49fd8fd61fea211c42313a5238e14793288847238c2118d350a424d4c4fe8a93151214bc34f87cb0f5211c47b78a4e93fb0bfc53189d08847238c9a984231a6a22845c787cb0f522a5c57289fd15192b965c2864515c91fae147867b0fd5428e147867b265534d62118b0785fe05946dd865f08ea2b8696786468f031e043eb4a5fa3d204c4010829b0c8d238e2118d3511c6145c45082ff14be2c1c2978a630f9620ac7158a210a2e) (ReplayFast.packedGroup 6 0x163417f818305ea085c52385d885d304140b292331a1e15e44a5416786da197c27f810509c20b6c17f86650d5e01c44e182e905d6443c0ee857923ce343c03e825f0c4605b40c58167154d0db627f810509c20bfc038911106da2926458898486db13fc08284e100e2444417f836d05e622c60b288ac86db13fc08284e105b60bfc33286af00e22b940ae816505da0cf4056825f20020db4458494b85fe06544a58f7e8c47188c0cb49c38132025c19e49ab95162aac8fb8a50916344445c98ba513562e0a456ca8b152a26ac5554623a276127a1b6c16d030e059e5238ef880e313fc332810505fe1abc038816706da197c32c8299093622bc362822d0c4622c417a436d820a199417f86af02ce4a0c6ee8b8f05e616b4697836d0cae126c24c818305b6161c1f98d3086db0bfc1788ddd020a22bc36386c5045a154431180171159059e332810505fe1abc199833725c6059c32f865905360ba438788b9026a154471490011385059e19b8335020a199417f8ddd06da059c24d8a49030616042c39015263e455a524c337066a041417f86471d26005c35f898b0afd059e1b6810506660cdc5c7813502ce0bfc33292e30d5e195c23b84951172104c714898505da270e16d8e191dde3b9475185d315c6049c5c1498585fe191c007902a86db04141998337171e04d40b382ff1bba0cd433286af0932128432b8477082622e484782db1c323b94769806306da26140c18587202a23cc8ab4985807605b472691f901ca417245cc57f0c461b0a458c1830b0d1ee67608eab1e0e361a2c7cebd1d523c1c6c144538afe07fe2c38551231101c608284ff05fe137c270898511e60b6c038865f0cb20a6438788af045a07fc3b086c705ea2a9c87785510af2019c800838b03324a745238dcd1a02050c730438b8cba197c088849707162e620ffc0710cb2041427f84df09c223cc17f82eb03fe2e5454d819283ff01c417583370532041432c88af045a197c38784ff0cca13844c282db09be23cc17f8a5f0d5e044455381ff0aa215dc2bc8e29200248ac8878195173202c4065929d06d2291c7718d011d5a3b9c7248e151d4210c401c8247184107fe45c88a880e313fc08284e1130a0b6c26f88f305fe37740b388b100e20bcc1788151154e085c8cb852b03fe15e40cc850508a6127a282c03122760e8404c8dd688a711ac32b86c50bf2175c3f489d1148e14120ffc1670cca041417f8ddd1162465c2a8900109be1d84877857705e232e4179898514be1abc358816d0222124c24b8183030e163c32a86bb07162ff40ff80b10c5e1ee422989c3083a49824e1c0631aaa35a46b98d6f1ada00ec0d585ab2471114e75a8e691d2235ec2298eca8f7335d47568ec71d123984229c341204101c6458816705fe377427f8665020a137c270898511e60cd44c587b908a6160c0cc85510d7e4a746e0807113864bfc24f49c3a002138416d84df08ee12447a68aa71386291e20389d093873b646808ecf079629ca229c33509be2a6c2bc91890cae1a0c35e807d08a63f0c24f47b985fe041426f84e111e622c419a898b0cca1abc08884930f72160c2a886bf1b823a4c0c380550c5e036a4c5c46108ce37023dcc33511620bfc6ee81051536060c801857923121a0c35e864700fa114c01283be8f4316342ea462596062c3458c85db8ce62c02152c53b0bb50a0608281e505fe0a0432986590c4a1aba140c105246a079417f83230f420bc41b1864d05020a9400b822c8f43041491a81e505fe22c419182f106c60a04318822d1a22005c7c744ff8f721e8414984ff155e2a4c2d0851913151ee63dc87a1052613fc5578a7b0a4a270a3dcc7a1052613fc3dc8aaf14f11ee63508a9f14891e8627f87b90f42291c55485251f95291e5b68a5313163f2a3d0c2ff139a294c3d089d093fb146c7e547b989fe059c2d687b913fa2a4c3518519173527f62d6816713fa146452349fd8b1a1a845b047b994fe1ee42d6c685066616b23dcc16714f2146c27f816705fe29e477f87b890030ccc3b047b9996249543fd88010f72202c3f384071f764554563821725023c9c17b498b8a362d5a1a1c30d0685176e2388f6c89ff13fc2ed898a8c4b0c8c1b186250d89262e149828d0cbe262c8888aaf13fa2a04553858d152a11bc555909714a1262e082870f162227f45408aa70b1a2a542378a8b131629424a5c09900f51c4638891f88bb7252c1468aaf139a176c524839719161e943ac93289497171c55045db9296273455785cd0526176c525494b820a0bfc86b894b020a0bfc86b829b150a4a9c1759282950b0a4c32c908f05fe0a6c54286590af22a6c809800905d647624c5c39713152abe14d865f020a0bfc0b291950a2a152c8f74a9b83ba15e44544a858016045c5ca45db88de14642c686a10bb61fec1ca8a690fd6290a387c54d232913fe38784fe94a70bfc0b28ae0932f11842c344ff85fe265c0b288a109fe29245298a7b8a324b62529cb6d13562d32524c8a116ea29245ab44ff932e059417f8a4b09fe1e8453b44ff932e0544529853b08e2146c88084fe94a70bfc3d08a8294972a144508a79149311b41cb85252449265e17f8ae092eb0bfc0ae89968e1f25d438749fd8a3614945ac497582ce251a4a5c1e506460d8c3128f90928f146c2928a7891630bfc19b815d05e5))) (q (q (ReplayFast.packedGroup 6 0xbf48ba4b95972608944254b938bea45fa5c8c24d1d7d0c6e0d3831a95cb17cc5724b8f85fa326a27bc6a309ed2e360d091428e6f16ac90b873704092e262d58829010d0a0e191836305062b725c1c4ed189d2e0606b900c88471b14133842305ea03e40b54b778c2e46425b6c617015d2dae2a8912296cf0d7c5b1c26124092d86196832b015d2d760f3836296b315342c14b3585f62cd25abcdd11a0a04e470c4b538a5e1fca5a3c073234503f6033806b0a29027e32b865901f9004e17f806700d2027404f90ff00252c6e063807a96330c0c0f28198961b14947c04469887e11a2527cb99149d2c2e2909332949f293c0134b0781324682311cba30c452c0e8e0834483bb077425d84d115d12c066d98cd325f63262573c0db0a9e02ba572c6090bd52b8e033806905ed2b867618ed50d663b5a55bc06b156d2b7e0e182f295b70bfc8db464782c6191a56cc5610a250a2e056828a95a300b402a4ac9812e4932563c0a91fc50a2e04d828a9577026405688f2956f0dec0134aab955636f4652813d1b352abe142824295572aa465f81431bfd2aa609b813919b92a8616e9318953f189c2c34a9b8ba6087254ac38708192a4e1679131059526264c48b770a662e32544c269041d2a16136861e82b7056c0c981b301f929fe33a91b294f736146694a5f9d923bb43598eee94a7439c28a45938b26376c5ac415f82be1442527c10f02c233da525c687130a1982524c4db1741291e16789fd81ee19824d5c669233a0c1c78d4985852a26124c3c0990136187a4c2c297004d252e221846890f7001443d494384d6083a49dc63b090d22c681688b091e711a431a48b9928624dc296892691673bd4013810f093522c65a4853b16a522b6267928a914f14cc2978a1a913700cc08b48998d0220b614b82ca8f9f146c9a347b980e60652323c47d0a2118961708d1e8c4719ac5c045d98bea16b618286ae8b4320b4993458f861a1fd227fc31f21f513160ae82f4871717d47a842e989aa0ba21b6c47b081d0ab626a82ac85d313245a3416782ce134c25e8b32855b13245a642818502134425d8a68850329dc2628a6683ff4c0c59284c51699077657384c515dd059e5a784c7164d01c608282ff09fe199403881e50d5e059c0ee831d0c5e0d8a0eec1ff050204140f2862309be0ab43348691100e1e9c1748a93149e19a40ee42e98cd21a4440487d10a0a1f3a156c8a1155216344c38a9683ff0a04082866505fe1abc0f2847502ca343c1b684130326443c0ca852b12ea0a6414d92dd26aa4a8c0888467018e04bc9a5924105d20c1c4138d5f14ea0e4c0ff41dd854a2a220b3c07102ce4d4c4ec416780e2041427f866505fe1abc14081e502ce161c233910f02ca188a0b3c281020a13840ee865f02ce0bfc08281e509c2297c26f86650d5e059468785d90826443c0ca8577092e4d540638a8b14e60e4c0ff812714a107fe7118cb7079e38820eec36d02cf2a9c54a8aab1516294433d8471080e146c29d82a5055a13f2038c4ff0cca041417f807102ce197c14686590526077424d84990222163c1d0838b00320dec20986af0f7222bc45c897522ae07fa2c7c4ff00e2059c082865f03ba126424d868b05260b6c14c811105360e647a4840f1dca118c80a8ee9031610646bc438b9132226c459866f114d07760b382930cbe01c427f8665020a0bfc26f86af03ba0e2c549851b0b410e2e32386931e4214120eec10505fe05949198d0f0e1e25d42bc90cd227d059e2d6858f09fe04141b680710c4607740b38b5508c6158c226869310121f441c5838d24f22a4c4fe8aa887170e2c25045ad8b1e0bfc08284ff00e216b4345866505b631441b686af0aca1a4c86f86210c5e20247748eef1d621f44218824d115a191c2828625152522b606283c508ba1e5436b82768b1f13fc082807109be163c0b3c36d11421a4c40481670f96146c54941678d2620243e8858d02ce49d43e7c9fd14d51ee645086470d26202440587d10a0a2a4c36fc51b0ff5191e535851b1f962c6a2c7c07109fe0db42c7869310121f442828a930d46189628d8ad88b1f1ac427f810509be0db40388a6b0a362c6a282c58d24e9059e93a8a7480e313fc0b380710cbe196414c82930936044484782db116a4d2c7728413154e101c54a441382ca1452038c07109fe0db445082ff115a0414038816709fe19941b68623171e077409781e3038a0bfc357816d0a0a126c25089850cae11dc1c6913b0d3a423c20986210c5e3cbc49d830705da0adc2c78a4b0f9e1f643b883450c49163e2c787b90ba6325474f45058cca04141b6862311420bfc07f850512760c1c86f857f0a5627444ed851b0dbd188e08285810b0e25d4230856286db041417f847502ca191c012836c8a0b0bfc0ee818322f50e2e818840282cf01c427f810505fe138488881670526292417f8071020a13fc270911102ce0a4c458849305fe0a4c08284e12222191c012836d09c20bfc456436d9a1e475428a4167820a13fc33282ff0d5e01c427084df06da197c0b3838b093e1764282815115162a545558a510a7611c428d8aba8a0b0bfc17a8505032d17660b291e28717059c1b6828d09fe041427082db05fe297c26f88f300e2044455382e90bb248ac4a5815d071626ac54a438b8ac61124226838a8bb303fc14f87550fce) (ReplayFast.packedGroup 6 0x10c2b48127000a12bc3e6853318a2138c486810b0d363642257c569024e029c0518561110e010c5fe84af1c3515a61ba81c90032224c44387cd174a15a434d930e8ad30b541a343758392221c00a8009022e0dd45fe84e3196d0dd60e480150012045c08980ff096a029c05185610032221c3e6894d06ea12bc46980a3008a010c00a8d0f134a0a4c49988e505a6176c183876a895f0a8416e44898ce638f435c437580860dd492e88d286eb2534022804305920b3c183828d14ca1ae21a3c04500864c6a0e4c1c9014e028c2b08887008e010c1ba8699095e15a41ba8699233a20243ce88870392029c0518561012a010c0208867117246f447c851f1556042c0f5848902da11ac1a34867808601046994699992a15a6443856909861a622b4c3750392029c05185610ad21a6648f856f800a4c022b4c887008e010c257c533260a38dc09c8f3a86eb07244938887008601042618aab038a0dd44a680e9101220443ce87c91d7224348de88b9237e24da1bac927110e322c3e641c9802a00240e4892725ea001447b930702260dd42e6894c86eb249c05380a30ac2221c02180e91022343c3e488b9126e4c1471b8517027a15c20e9c4a5094615a46fe41c9802a002408b80a70146158400c8887039222e43e681d3123e12bc462856f06e915ce6658e8e86eb03fc7dc8375105515be25788c509b63592257c045008612bc18392d6895f136c41341d3839222e405380a30ac2074c99a44a9808e010c70d8eed094e3b7a0e9c0150012434400a80090226221c26080431c6e4c1409e8673110e13040228e9d008638dc0238f0f0952336405180951cf607c40c1833f1ca2069407281d302aa1c64413876704aa0c520e9c4c10ce6145c7d841c9814e028c2b08475002a00248ca8112803332c400c8c9500324c1c48f4019839200640e984af0f9a15cc34c86850add210632c865702ca465417f91628adf234c44380a3012a010c2b746998392006425780a7014615843e681d3110e02540f881d505c2399a2b9c019095e1f3448f44af839200640e98887014a028c257891f0cfa1a0419e8ba5124e0c340028c510ae61a5c76445738392028c04a80150012138c34c8117261515be0f882db160912be2578019112512be0e4801903a61a0444385330cfa235c0518095008607c40ea81271bf21a646ff41d3910e23943e6867d11d214cc46e40198392006446e81c90032074c443868b0cce14cc474868511760b6c1d8c28f12fe4c3a00cc1d300320ec433388870d22204c3b8868b0392028c04a8045008607547d081f105b6394c4388df887631a1445c40198032075444340198032074a1a3d19510b1006633388870d22204c3b883450cae14ac404871f0a22054428780a70032103c2578347076112be32b852b23290ec6183852b214a219c299885883af204c3b888110f92075c2b980c50691074e0e481d30d62025405181f10d16029c02180410ac20ec416d84ae8763074c05181c90d16011400a8827060e18920e9c68b0392074c1d882db261e074c1d8866701fe490c46243b18d0a249a0e9c1c9012a028c0f888870cce029c0238045008601040e986870d0a25144748561108207540028e011cae39dc66f903d02420ec405e86ca83a7074c0e48095014607c43458887014e0b6c2b788e90ac2217e0ea8e668adf072404a80a303e21a2c16d8659002a002497c81130ade1afc41ec1650d130bfc17945dd88762e220e9c1c9012a028c0f888870d16199c053855b03a61a1416d856f80860104257ce1b25e2341a0e9c8e9126e1a440ea85171ecd07264438c9b110617744d581c9124e24dc2388f1714c2201c0a887a71ede2d7c46b41c99a5e26ac05380a30bba1584441888719361a2c19f8667006e12bc41e89131ada145c2778691104e322440882590f9215c42b781c903a610c404886fd0eca1dfc34482a106291a261e286890b4a0edc16e92e4895f1a2c19f86671e2e209c644880704b21e9c42f868711920a9425748c98086357c464485f9e2e20443e48fbd104e322412c868b067e199c3268689054212bc496885f0bf60c0c7cf892e895f3c5c40887c91f7a201c3d3847114c212bc090903e9adb011c0228e9d1e1e33dc48d8687118a35944134d2f992a326a4d5c8871936136c05380a30bba158444188871936195c4d589271e2e20443e48fbd1a5d359602280431d3a0a9c71b4d5f85ba49726aac5e5081d26ae05380a30bba158432b850f1106326c3268659003226ac17d82f1081e177c8ac4d339c6e34cc09c8df08bbb220c64d8887192a177435d86670d2220443e485210ade1154325886a91a314843e586a10be6234264ac887098222022eec64d014600545b782fb064634743648c9502d645642ee8d35874e0412698c10d24751c3626080e910221c3469881071a5d34c60a581cd1a5f465443348839102221c296852b110632563268657192933de2d58c8899b3209c1538b13962603a2665c043054e386a658c88719621f3245cc887117214cc2978912996f00146284cb18cfa322c4404c9b910e224c3e6867d25fa322c3268657124e14bc4898c958a1e4b748ac4c8b8a66225a628c8ed0a6623da5fec94d0a66247a5d2c8c50a66235a5d1c2dd25f1123e293848e974333842d58cfe8d971b2c86c45d78fc6175c10b823a9737)) (q (ReplayFast.packedGroup 6 0x328249bc5770382126c23c812e926719941ab48f783ea422220fc4f9083e26dc7e5854486af07141ab81c51609208e1e283bb016a01740e2833f0aca323c6d5803907a236bc2bb8db1034610e40ec87270de623dc5fe8da915220bec1b04177838a05b40b88175126e05dc1e2893307762e944118ba31b5e0f446d54823974a24dc0bb83c5126629940b881750cca12442bb882317fa04f46c44bfd837e2f8e496812e904705d47358823125f068c0cf8d9c904739ac1e283bb02da05d41a6813d1b3a10e46ca434d9cd602d409e81bb00720f1419f892f0a1e25fc1a68d8f104623745f14be5837639ac01c83c5016a017409e8d9d125e13cc287854312fe1efc1a680911b1e091c5f1c24d1b1a17946cf4ba5926e05dc49988db14ca05c40ba8ba5191d2ece279816a974b0014033846108ce13fa499ca6511b605c40bb83c5126e071433284970b02070c1a682fb063e0d9c98f893300ce455a499d049126509ce82b8272926724cc667813d1bed0d361a68630974716046fd849a94cb24dc0e28a65160b18cc1b24a91849609541288da51b42368c95b911894cb0714332893706af0d5c96d49a58742008c089435786ae18c20bbc98d0d5a24dc0e28177092e160424a89a506c629941f881c30646110c2b18f230a2929960bb803302da4cf24d2c937131a1ab43328630931b19948ac4933829204fc65541778cca456449b89a5093615dc26f84b511b626340ba817702e224cc2fb8fcb14ea49dc8b389ab8cde19b455c49a5838a236c0ba817102da12442c08dfb191e05246d7498d82ea05c40b688db038a26342708fa50b02126c47f8dfb11ed25fe21f8a90926f0714332858709be138449b915912fe26362fb8a7292ff236c0e285870b06349424b866522b205c40ba89131cd602d402e833f038e253464f8ca3007e10b4310862f1952325c1268fd0929b04f46cc83cf1b2924de0e28587092e05d40bb817111b624cc1c689370c7218f44a2c29f1f0a1d5249bc98d0b0d24ce5d98be5027a39ac5f1492f82d624b6011800d0741244e6d58dad079e323a47fc1c1026523de6c4813d191d23a60e28b0091b7071401688db01a6161c26f805491cb10c421d8d7e91bf04dc6a148dd80c2091c7e848db838a236a1f9c3f30b0d236e01683f300a60fdc2c348d381a644d2468c0cf036607c2467c1f504c60832464c02b022d22f606781f09177111c1c083c29173000c101488786f6439a441c43d0c0d21c601d803d05611d062fb874090df1534288486784d6084a42fc10b25bd213e05e92d100991b6e36d80e89073148c92c43898cb6144428a838921cd1fce224840c8f9b3bd424c45418a8202423cec32706c91dae2fc864a8e1b14a497446b98602416233ac6751c7a1fca34cc1f90421176e0348065047221ba2b7c5bf219d15a621684a7257d13c6069804103863f02257c0cf0b0d0ec60348263015d0d3e21983710765075e070819d02a9074e1a786ae839306b486a40a78c1617aa00cc019006e07240e9891f014e2f1c16e40a7910e136c00288ed014e028c021804103ae03fc0858b57261e23e41fa849f08ea15a20ebcbc709e223120e9c56f039300dc00c8887008e010c0e481d7095e1f34798852b0d8e1b0c2ed81d30bb61f3444383b10ad6049c02186271c65176e0518095264512be44384c3095e049c0e445739d1a0a9c76444af83ae0724150804305ba38620ebc1c9006e075c09380190f9a14ac3638307110e14b433d8005051e0abc3ae875f0ea21e743b78eb9095e2a947d088da895f12bc27188ff247600643e6852b0146025442a8aa503e24b822b4c55b154912a62fb8f5086eb0c1c85f4347817a01320ebc89303920a3c01b84eb024e12d41508019110e3c5c6da8809100e204418387510f4e1f24363852b1ede25dc24b8fa9038a2e8a0e4c005006e221c0518095008a010c02083470a561f341ba81f1095212d4275856910720b6c45d88d325f24b4c0ea8f17092e37e46698e5303ae397409081c88ad32f1c01b44a989862f1c16d88bb03aa39921bac3470a561f3401b8887178e234c2618f17101220443ce87c91d723ef4460884f0cca0dd21a3c03700322a9401b8887068e07545e388ba868f0d1c04a80a303e200dc2548569095640bc9694569868e025405181f1006e12a4021902f1bf112a600c8aa5110e130c29680a3012a010c0208015001207c45558113022e0ec40ea8d0f11bd0ec602380431bfe12ac73a4347806e006444380a3012a010c261834709524c1471b813d1cf607c41a986c6868f1f3401b84eb1c5e199444384c301d2202440887c91f7a2f1c427834706eb0c0c46886ae868f1f3444380a3012a0b6c45d81f110bd07261b586ca806f00640e483750ad200dc34580a3008a005417089a505b900de25a888701d2201c78c868b014e028c2b08043006e15cc27581271c3622e423a870c806f12d401b8887014e028c2b08045002a0d1c4d288d6868f03a44038f19000a011c02280430a661ae476f8e8f060e33dc16488cf0b9222f201bc88701d2029c0518561008e011401b834707622e9441c88d7117632244138edf1d1e075c12c843b062233dc3a643b18cda0ec22b9c0450a6615cc35c459f8b2a2e4a2b4c1c906ea249c334869f110e12d42cf44af802a0024271811686eb22041ba81c9110e) (q (ReplayFast.packedGroup 6 0x10a495c81e90af205b44548197046230cc87f8f3f1885333e0d990029997198c7b44cc18cc60b845f74cb796360a1433182e1028e2fba519ca3313612c6e0068287050a32da519c66319822c6c25d8a329983198c33284b70982285a65ec44f078532ee33182d9177d32de79a8ca89963487c1204cab873a317a654c66305c22efa653ca4709da3182523c031148d3296332839c9947199408a81e905c2307c0a18bee9943094c8fa4c9f9eaa06ec17849f78cba178c66444fd88de467c27e455f8abe07540e689548abf27dc0e5895e8143157c05080ae9233083c169405981a20162481c0d100ad23f608692c08e171c2c25d84cd12311c2e47e84c11205107e385841e9937137c80a4c9789aa402a5ffd221192e041432e8bfe95b3019403490fc8c6318c471549b9880e26e427e40a181420274035806715b1325e17d8ae2992b0c346ad4c8f85262b8a646c52524150eee6ae83ba99171c5c0ac4c5180d2019c1998f4697ff01ac03490ec97fb007c00583a097ef1de41da4be58efe1caa5d2c30d19f52e8e0348067100b0bec17a47eb900a420c75b45d58d4211c420387eb0fca175231ed2791bda1f6431e913897133ca493c4b6f844a0bf45c7824116cf032c7f64b638522040c14f4b13879e319a582c50b1e712b9e05f80bd187d26c625a86ab0cc604ec0a281471626135426d89b1183e2ffc5dc82e105ba0ae41b180d100ae2c6c1ff858693632c4c26a84db028e051407f8ae7163626c406780571fc2198c0f28b0505c22f6c1ff8b358842313258dc66514212b9e58984d509b6051c0a280ff0cc619945df82e113622b9c5a44b138cc619940858a16960b198c57382e1188a307c5df81e31e5d2b9e0f28b191fc22ee2572c1e50b0126c633289b109aa041c4cf4adf87ae0f6462f4a91964204344ca4993803e264a4d8c6630cca2d3c08689b0948f199484949a78216269a4dbc135004208524c9c66500160e924a6c39d178503f632880a101fa156a49bc1b703622dba499c32315ee404c7c882fb16ce2cd2497c073048516b633285ac870f0e1c283841485970b2c16781bf148e04ba489c32306bd23a68dd8fb291b7003c86d422788a22d8a0ecc1bd15bd00762b581d8802f009400e8017001e0bfc113485d8cca1aba418c67310623e6a014c029163521663348dec90a71464237858d072e168c2038bf689a349ec2688f28906700cc24c47358066044a1abc59515c90af639a82bd06ad208e07680f10a211cd60ba83568e5b02cc026472b8342030c37e472988820f02318c83324d5151e2bf80d70b010eee1dd8d4889670044029441f9a9e36bc0b88dbc877736e40b88daa86e7351c69e8d4908760dac1e48b8886af35840b78d58857b05cc71d41f3a5ce052409e8e1882ef084c10782bd03f102d64c68177038a02d424b85870b0200cc33286ad0c620d8c0e1831f263e455c00f83a082ef02d424b81c5202904860728154823f0c0c0ca40b591b6071408f8145016a161c5828580816b047c46d8177026e04840f9857706ae0cfc2b28cbd016a06746558373083232ea1b9c44906e502d605a81d90e521c4c20c8cbb08924acc279850b256232aa0f9c11f016a236c0bb8565067e04dc09083bb03e633021ddc11f016a05dc2b2833f077606740ec87290e2642021ddc0b511b639ac0908177067e159466881f38346076439a87288243050c08fc1c511b605dc08f858709be13840f98121038a160c2c38d2506ae2532090c665016a236c0bb81c5023e161c2c18d2500da2c6402e833f0aca328c64f803f085a0d5c646819f0242076442c885d0e4e23a43798245083232841bd844921ce17cc959911915cd0d5e7358b5f11fd048646d8177038a047c2c384df09c207cc2c18565067e02d40cf81d90e521c4c6518d25024210646508449256613cc2858155122507ce0e285830b0e349425a852b00da2c6405a833f0aca26444cd81f31946327c2168357191a067c0ec91130e590d5e05a8e6b2096323c06e819d03b21ca4389815509e61064650834d88924aca0f9c66d10a602d402e81c50aca04f41a681d90e4e07cc33688271912467412c88070de61e9c21d84b2869b19b40e281a1104e07ce4ce8b59132611c4589411f91b601b458c8177023e07cc1a68357033a068c4978e6b1b610d5e05a88db02ee01b458c811f03e60cfc2b281d921961caa1a6c13d0aee24dc0a48d9a83e707145488581194e137c24883bb1322327c2558c8d1cd6323c66a9207136e264a08fc455038a02d446d806d163205dc19f838d0aca199420f8e6b174612d427084910aee208c49781d9069a1c9c6468ca703e610e42558547136219a408f8690869b208c735834d027a367421c8be506ad0d361d5834d06ad208e73583c5077633a464f441f878a0eec0e280b511b601b458c8177067e15943328823033a076439487270e2607cc4998ba50b0233546f484b509c215746f18435083d2e9649b91f91b2924ce19f80b502ee159433288db104606740ec87290e2624cc5d28a918aee24dc5484ba599aa329c2ae8ca109f2055a499c933067e02d40bb85650cca236c0e28823033a076439381f30e521c4c1e2806d16320f445d2858119aa13842ae91f917fa06746ce8d970872107a5d2c3d111b607142bb8b05926e2aaa548cca514cb04fc64649b789f2) (ReplayFast.packedGroup 6 0x24c6a5805307fe35341f68d6f1a91365e02080d1015d36561e783d11a9a15dc6a74d8f8342092c3794d8d80c2094437b4d8b8492093c6a0907d1a7d362622286c10aee15826c3d1fd085a361621584311a92352c6a985b91175360e079812e9adf360c6b78d409b0744f46784d6f9ade35fe0cf819d1a6e35ee7358d389adf23dc01f80630856030c37987911ade030c3768d4e9adf3f4c67848f7848a091c124824d1a7e34f447b8d529acb0f1c6a3802d078a01525f2c09b0896352c7978cf0850f1d0c01f8d41018a01343708feb050e34f41248ce30402354c1508451089635446a59215136f06b40d48be51a6d0a1e3a18d41018a013437387970dca1b5c3708775085235942d28d6d1aa611442258d511a96018c1a784ab1a6e26dc73582c31a7235140d382869adb3504062824d04ed359621480c520ce352c2258d5306d30da422e4d61819e47f463c87431941357e1a88d429abb04d469b44f1887213c46a84c21963634f412480cf007e32cc7978d4f1a8e0dac02b83ff1a9a10b4062856918421ddc3be8d391ffa3f6c10082a71a8a0864699c2ed1a7d2c6e4148d5304d616ec107800f1e6d20a62fc88291a6e34cc58d8d409a6744f46a3843b1a6632cc6a792bf0efa3f6c06780571e6a003c6ae825d0b92083a6aecbd31a7a095c2d582051a860a9c1ae8d4504be32be0da8c9c9637033c79a80cf1e5e351c699843b008200446578d3d1966015c6a783c507fe4afc6a687770ef203147fe879308ba2c6c2b38d51036e112487383b10ba247ac69f4caf8b6e16ac3be8fdb257920a6067882922523532414cd53019e06cc5e98caf1a823cdc0058829015a32746adc35d1a8520a6020907520f234f44148d3e995f354c21d8d33019e3cbc6a3836b0e860ecc3bc879308aa06cc65980c51a9e04b422e8b1b0aca159c0f881eb1aa233bc1818caf032d35661b58d469a6732cc6a784a71ab11ef669987bd1ab3449469b47bd894e12ac6a78d510f7a10042bc8f39237213a2699c0ab08a2354425184ab1a9e34dc200812f001a0142650c0bf00991fde062845c8e870f3c1e683c718f2353c3de8d46884b099c22585e5081e00941d3822c876f0aec6a14369879e10ec3fb9067076e10946a5853506d23542188c5d3048e01848f587431ffa1da43a386f519420c4413c4d2f84a64a5a696c2b71a853466030820299ef34fc674c2ed1a71338e062825719bf0f3c6b344f1886610b46a58d4d00d613c2669c5d10c012f560d781a71aa2142c69c47ef9e86352a1b4c42d19a61fbc3bc83b506d20dac5ea8d4699a7066c12680c5085a180430285d10d62334c1da87790f2611742b290e7195e008c69c81a7034a351469b82c30269334e1b490e697ab0934216834d21ce142c2e88d39034e06946a28d3717aa34f42d5929897ab0b0c472442580060934062842d007e1bf43cb845d0a420dc41b58bd508492f968f48d3891cb066c099482992060f1489e8d4707da0ffc6a488e50b560dac414913d1a8e03440308257007a16ac738843b06d60a840968d3b1a8638446a28057078a0ffc1da8be51a9916de2d5836b08760ee22d8c5b70b6133061f08cc4996f02bc5bb9091224532ae6558d19079e3c0a655c3c7079634b215ec2bd1b4d328e7328cd3028237e264fc141028e05246c54bdd85fa327a5edcbbd06822f024b5c107021625aa58dc9b11bd610746a649b188421bae20b8d4a850f092c7ea4231850a1bac65482870cc60a1411882d9183e26c46598cca93630a14331823105b20a1c60f812d18062f6c5f780411362129c2528c4718a606dc58d42318cc60a141708287183e08c46598c4e84632f6c5f78287183e010411889b1208e0a1c60f864d0ca6300c16684a7094a06d46238c531637113458d4bdb8462328a143c2870dd60a145ed8ca8850f07141188287050a2f7433288c90cc60b8402b8cc1189e40545194bdb9956234c7f08fd3166b337c59a8bda9957198c1704ca38cca23225eec6eb050a32a2376c42d0ada0f3422e46eb8cc60a1417086eb0462199414286ed17ba33048238139180531c62758c4e96272c4c6374bdd83163362376c6eb04621994142929b183e050c66046eb97ba02fc3758287050a338c638806f21961bb2638c66305c219940b68ca3022a33040ba8139183e06cc6014bdd8cc60a141708cb6970710f437946eb8cc619941e286330c52173c2d28b8317ba31c43758c2d0b7e31966328bf5879632aa375c0b3078a199495e87310dd601bc0b6810707260e7408a8bf49707198c1e28665050a0f641708b8299bf198c66f4ce38cc60b845ed4cdf85c23112625c66305c2312a66cc02f0231305e018866506f60e9258dc6ab050e17dc83b90790de3019412042318cc60a141708c17163600341438231017602cc60f90c317b508c600a801b19b241dc60b80ed1636194c3558665050e0a143788115032a08c47aa46f1804600342148665022a38c40f8816d17b61594230806f189a1bc43cb845d078a0f541d18c4499b32c6c60b80eb1806005400d80210c9a194c332827f015604f408a8c1f02da3a940c582cd18862f6c10680b300de309437682a719a31ccc6714cb78c66313260bcb1b050a198c1708cc1196e313c3198c4d017e00e406e801500361934355828704fe04e40a18c03183e03cc84d81b3182e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb060fb812e806b35241e280350b5634f42008d4f0ad2207201acd4906d610b41e283b50ef21e4c40e40179a8e35241b5842d007e01ac1e28c2103ee11243148d53193a34ec00b804101a2365c83a907904be34f469f8d450b5606845fb8d8c802f01ac22486291aa6327469d8d491a8e0f140fb8bd318f2005c2d285ab1a7a097483a8c93006a487c673820f004200946d382c3058234da00bc36b085a00fc1da813d0efe350c69b801711fe39ac69e82b91a72095c6a2805f0e55327622a81f70efa035420185791ab607c23ffc44f03ee09846cb800b0ffd2db6610803d0efa34ec2008fd31a8e0e1c1e38d5110fa368254dc26d0efa34ec02081f701a20d446cc8b6d067920a641481af0346351469d8d5f04be07dc5e98c9c90530184129843b18420f3c7ea480d84a62a6a1c3c77d1a7635bc6a5844900d607dc1c38d4101a241d43148d3d0b56354a1c3c77d1a7635fc47b82710b4a1df469d8d6f1a9610b4610803f00822f4c40686051a7e0e1c6a985ab243e34f21c3c099089218842f28987070e1aec0fd822d05fa090a406c44900d610b4610803f03ee02bc4068d3d0b56354c79e82671a8a34fc1a088dc901b07dc1d8826b1a7e354c03086f88c0b01847e743ad9fb64a820fbc60518f207dc1e2880d1a9202ac04b83ac8c0b07dc70a8d4d101a352405583d907aa37f46a741f79c2a35340fb880d1b0907de6ac8e211a76181463c8deb1a8a06fc69b88291c2a3534610880d1a9207dc69e819b027e353c1f58903259235026f5ce151a9a30846ac860518f220a47108d3b03ee34f401e819b04aa37ac69b81c11b423542414ce151a9a30844068d4903ee34f4055806300be02146a58d39070206e40dd81bd1a6e35146a8874d094a3d341f58d4e8c0b388469d860500be34e40dc8df08c0b07dc69e86051aa620a470a8d4d1842066c7ea4e219c2a353461081f71a7a066c3be81b1036a31e469c8d4500be09547ea4c21817e030c6104d598b4a20346a48d5918f20fb44068d4901560f026acc5a5101a352470a8d4d015635641de91cf06f233c46a54d599ab220341f48d48901b38546a681f71a7a00f40cd880d1a6e06fc0dc81c10366351469c8d511a76095402f80c31c4231e41e78da09c43388470a8d4d101a34dc0dc8d3900be066c0fb8d3d007a06cc69d80c3037e351412a81c11aa20f146d0480d901a34ec09e8c791c46353c04b92ca901b38546a6842d03ee34f43be81b1036e06d463c8d391aa2351405f84ab1019388e70a8d4d085a07dc69e84a7027e34ec3be81b1036a31e469c8d45017e203270ace1518f20ffc710c09700ad38563028e118c4e354a700c0bd1bb937f68a58d469bf30f943944def818202f4610cd3b0efa31e20fbc1f7015230846a141f783ee37bc69b4df79a5a35126edc5bf041d07de0fb8d530c0a31e20fbcddb012e003c79a81f718f237c609e8d3683ef34ec0da81b103ee07d417c43ad875a014a6f7c77d1a7637ae04b813f00ae10046a74de9818237763198d409bb702a484446058c0a35666a79201029206cc69d46059ab2181469d4d59815204f469b8d431ab2308469e4d59815637a409e8d371a861a6c6ee8d490176066c01c81bf1a8a09640dc8d3900be02443df90170f821bdc3bc81c11aa21acc6ed88830ba237ac1e283f51ab20ed26f5cd511a72066c05584ef09da159466a854509f240046a54ddd87d2452c7a684ed0706127a6edc5a50b563e8c6a446059bd200e40d981b1036e06d469b8d391aa235146ed8d3d1bba0964359805f033602ac37e880d0ed212ac3028d490b4a3e8a6f4c43d1bc635440e0920098430aec6104de3887610c421b8d491a9a352c1f28f429bb704f469d803b1bb6377605e80bf1bae35026edc1b51a8a09640db8d510d6610f40d88d3900be066c05480910dfa1d943b486050b4a084c90f82a1063634fa6ebc6331a9937360018d3f0772169490f4dbb919e018469f4dad85420832283c0bf1fa90b1e09e8d3a8587141c8ff8386802f324c216825d017e0f3c659803f17a61b843718775076a169490f820f042634fc0fb82c3058e19846a28d8d035e069c6a88d39002e37ea659c3cf19413086106802102611b4606a909a86e71df469d80c307520f1420083f91a9e351c1b986ed0ad30dac061842d007e1e4c3cb87790ad24afc1da8d37094616946a8921f038234fc03082530da21bf406e8dad026920a61248dba8efb37346a488291aa636ec4148d531966353c3be8b1b885a1ef63138d4c8efb033c7978d47163634f44148d5311ee1ef495f8c210efa34dc7ed812d054208026e6c3ed1e1936ee3148d409b7316943008d4d04c634fc12e8d4104d6354c01d824524321f043028db7815a02a435886b31aa215842bd85771b6b34ec6d9c13f1a9d18061318d3f00c209746a0826b1aa600ec12280ad0152031421886fd0dea1da438986010c0a174c35886b31a9635442b184f30a1634e48f881588e9b06ac01d82a70e9a000600092f684ef0314122826904ca34f469f8c6b1eae09da6d8c24504ba097c69e8d45054e36be1028703255508e611c89ca9b5b067c0d08dab9a6e0b0c6a24da9848e09da4fec0f513f9369e06a8d3b01a204f463c4da59a9622ec6a44da3827a35726d0c42f1e59367e1f38d4c9b3b070c36085e50a2a158a6ccc00b00d6) (ReplayFast.packedGroup 6 0x37401186bd0852113422384411aa2352c6a681ad00c630847f784a51a9e1c0c1df83df19851c0e35e844d1aa2020c69b8429035a11046a68c21010a111c6a580630076405c7ed85a50b7e081469e46bd80463d3404183eb9a6e0fac63c83e924010fae3be83eb1b69178e38192a08b8302bc6cb80d50b630b1c63c454584ba00846d643c39fde0ede150821085471c648278e968107008c1518d530a8a1e1c04182a31aa609ac69e83b704ce34fc83f82a11b090ede04182a31aa609ac69e803d01e634e41338d3f04c235046f783b7015a017c04280dd00461cc43998ffd0e261bdc10e8159086617441e145458546354c07b80f517a616c2151c08305463504079825f04b603d417c43c389e610546a542a3854634f46a182bb1b090a8e01182a3086210ec6a68bf71a910a8e01e8def076e020c0798d3900be03dc07a80850046405c7ed80ad010e0a8c6a443b7810602b404c80f31a7203dc07a80850046005400d8081035206740d38d511a76351479e877d1d4a09a46a98c791a8234f41518d491ace338c1e28d9512963532151cbd3076d020e07b80f500462f4c15180831a920ede7a583c284f7352c2d288ba810709ec6a9801b002a07dc15180af0162020c6a283b71a7a03cc69c80850b5610ec2a28d3b033a1af22a2c0b10efa47f427bc7431ace31e213dc1f7010635141db8d3d01e603dc07a808517a613dc2e085d104f619842f189f71a7e0a8483f87311ffa087213dc4f705462f4c0fb80f301ea03dc0418d450b821efc6a5801b002a02bc0588d39010a03741628545067a0cfc7ba8d4104f61d1c3898eb71abd1efe2f085e50a8a19822e0c4f70546020c6a280f701ea008c5e98a850b4a17046a487bf081e352a3dfc01b002a07dc15180af0162020c6a283b71a7a03cc69c808508661af40ce8d3b0efa47f43a186cd18f11af602f8821054242e227bc01b002a07dc15180af0162020c6a283b71a7a00f40798d3900be03dc07a808501ba008c5e986bd0d8219846a881a90f7e352c21a84f68f7f178420745458d7a0b1466444f781221c5c75b44378892352a151c2a3055330846a682a91c0231e2154cc211a9a1df46f48d3a8547020c6a282a31a860ae447242a388520edc69e803d01e634e402f80850122405c38b87c10546354c1548447089235242d58cd300f90aa60798d3900be021421483b71a7a00f404887170546354c37b8779013603740068d4b1d6e354422684431a9235342d5837120ce0ed463c83c500a50a8e06e82a8810703cc69c80dd010610dc38b82a3055311442258d7b1aa10a8e04180f701ea2f4c2d8801b002a07dc05784370e2e020c0e780f31a72069c1db8d3d01ba008c2a288830546352c3f88f4109e60562151c0230106220c65e8d49039e03cc69c805f010a069c1db8d3d007a03d407b801b002a07dc05785450dfa1e2421b87650e2e0c1c06e802117a60dc43df822d0c3e34fc35886bb063619840ac82a90546162427b47bf807a07dc5e985d1081213cc65c86610bc61efa65cc6bb0ac5220e04181cf01e634e41db8d3d0046006c00a81f7015e151421b871701ba35446bd8d39081e1fc601e85d10bca1efe78e8d3e8a8b15146a884390f0f32f46a4454583ee32f46a4842d1a9a15142198d4a8a8b119c873860b0ac110de04181cf01e634e40d383b71a7a00f402f80f701ea02145e98091086e10b42158d491a96170445d4437804603d407b808301e634e40d3805f010a0edc69e803d039e024400d801503ee10a405784371aa21d2c6a691fd211634ec82a8d40886f2f4c21784391a9217046cf92ba839f005400d81f70162308405784451a99020e0798d39034e0c1c1db8d3d01ea021406e8015003600840fb8d53086e02c461080af1a9a1104221843f1a9235446a585ab0d6613e404187f10f0e220c40a85d1045a34fa041cc211a9a110c6a8843f1a9613e404187170f7e05542a2816d0aca073c7a78d3a886f354c65c80f31a72017c04281a7076e34f401e8437202e1f047ed80231b1635446ce85ab1a9222ec1df8bf71a960f846618d4c9b3b1acc18383b71a7a03d40798085004207dc44185d1045a34fc88b92a09b1710dc01190f11a9223fc1db8d3d0b5600f40798d3900be02140d390171fb60a841024437887610dc6d24cb983ee32e43438132997303cc18380f701ea00845e986610b2a0be4116d2c304590ede1db8cb89b0b07dc0994d7f8042083a65cc021041902160428245004232e41064d7b9d6e352a65cc0851972354c12c8df69acb0f3c6b28c78997302141228021211102269618cb905f102161228015003600840fb8d3d0492093c6a08d3f010a022483b822c811334f41278d3f04aa3514176808504ae354c0fb80891abf3544047c6c11b3a11f42b140899a7a093c69f82571aa617946a585d104aa35141768d39049235040fb801b048a02146cb8c79002a3a9469d8d5f1a9a023c06e84f91d6e1c6c3c4840906e233c46a4914b0292353a042cd3d04ae354c2258d4b089e35241b884511aa2093c69f82551a8a022404280dd05da34e482e8eb69abf095c6a981f7088a362a6adc1af11ca0ae46a24d59825e34da649c02511760efc6498d4a993b068c6d04c9387c233c25fbc3e721c51e4e12b84ab0b5636ba395c43104b21bda2b4cd45058706ac69b81a71af5)) (q (ReplayFast.packedGroup 6 0x354c16686850d6624a20b0c3eb1a9203740418d37013e0724383877f0e02000469e81ad095600ec04281611fde36346e64161810e34e407d8bd31bde350412e81770b4a0aa204fc0011a7a15146a08def0542020c69b81ad004208446dc820c8003020c69b8001054e0edc6a24001813e35041f58d4902c2354c2d581cf010634dc0d684ab010a037415480011fdd0ede04f8d4107d635240b08d530b56073c29581f70542350c1a8833d255a0b7a0e7c3eb1a92020c69b80dd04b6097c69f8d45054e178c0e44161813e35040418d37035a0fac6a484ab010e34e404280dd03ee09840e781531fde0edc1538d3b1a8a0d5406a816103d1054e0438d390046054a1dbc09f1a8209840e780831a6e06b41f58d490956021406e8fef027a237c15082a718f22a6c6a2409f810634dc006809f18f21df469d8387827e3d7c6a742a38b56023a04fcdef010634dc0d683eb1a9212ac0438d39010a008c04785ab1aa6027c0a9c06100c634fc6a5844b0bca05a420a409f810634dc04281ad1a860fac6a484ab01ba3fbc09e920105420a9c69d8d4506a6416a047d15111720ee2043c3eb1a92020c69b808500be069404f8d3d076e35040478def0b4a021c6a884390405021e0438d5307d6352458d80871aa6054c6a286c100360edc6a082a3002a07dc6f78387015e020c69b81a500be00ec04280dd0dea1c4c0ac84f32131054e1db8d41013e34f40418d37054e054a1dbc0871aa6020c69b8015003607dc13081cf0b820e1e0438d53010634dc0d2805f07d6352401d80850852112c22884450dfa352c6a88d4d0efe0e1a047c0871aa6020c69b81a500be0fac6a4803b010a35046f784f10dfa1dfc047844b08a211146a58d511a9a0e1e1b884ab1aca0eca047cd411bde020c69b81a5010a017c01d84f10dfa1f0c04f8d3d070e350c1538d4505420a8c0438d5302a2008c0068015003607dc0478d510c0e0edc1f58d49010634dc25581a500461ac42a484f309f210346a5460787d635240418d3703ee05440438d531a820a8c1c382a1013e34f41538d451a86023c6a884ab003600540578def034a021402f803b09e21bf43e186f50e26037401186070d62152427984f91a96179420a4607930e17946bd408f803600540578023001a4ad4714834b1732023c17b44f1810634dc04f8d3d070e0a9c6a282a11a820a8c0438d5302a20fac6a48023001a005400d81f7085210e421980af1aa2352c36092b50bca0ede5cc8cc8870f350415183eb1a92020c69b8015003607dc0a98d45070e10a421684f1076e02ba1c3cd4102a635146f780871aa6027c69e80831a6e069402f815107d6352401d808501ba005400d81f7202e3fbc7ed84ab094e35446a784511e7a1b0495a8d892152023c6a680db1a7e0e1c9504153854637bc0a983eb1a92020c69b8015003607dc214842d015e18066a680d3076f47f42d842a39bde021c6a9809f1a7a020c69b81a507d6352406e802303ee02b413682671a8a34fc15382a30d7a056421c843309e635446a584150c3a158a043c09f1a7a020c69b81a507d6352404285ab0876021c3008d411bde0edc15387f11a89180604380ad07d6352404f8d3d0b56020c69b81a501ba07dc12d825f1a7e35146d882a70f26129c73883b71aa2353c3988c210e2635346418158810f0fac6a4809f1a7a16ac0418d3701ba005400d81f7010e02c461080af1a9a110c21f8d510fd6352a043c3eb1a9210ec04f8d3d010634dc0d2805f0076021480b8fdb010d0ede1f58d490876020c69b81a5010a017c04f8d3d0b562082154c3eb1a92020c69b80dd002a006c0fb80b1184202bc6a68443087e35443bd8d4a813f008404f82a91bde31f46a042a9813e0aa4010860104c609a412e8d3f1a8a35041db86bc8c03027c6bf42a987d635240418d37002a006c0fb8429087610b46a98d4d04d62e0405780d30b61027e010809f04d234b4106409f855216946a285b50b76181c1f58d491aa610ec0418151013e34dc0d2805f0076021406e8023001a005400d802103ee2f4c80b86fd1fde1d9c3bf84ab094e35446a786010df63504845902711de353414b8a4b059a31e477a869b20ce13b46a583f5002d1bee2d28d450b76354c2da860707d6352421d815387d635240418d3700be069406e80851fde129c6a784ab1aa200ec80b87670dea1c4c5c6831502a634ec19f816d215d1af61f58d49010634dc02f81a501ba02147f784a71a9e12ac6a8803b202e1d9c37a8713220a42cc0b68b8d067e42bc69d4601834a098c3008d3f1a9a36dc18d460787d635246a9843b010634dc0d2805f0076021406e8023004207dc15085451a8237bc10688cf0dea405c0568d3f0e261f040ac84f323fe10546a585d31d6e181c8968d5087d71af40418d370246020c69b86bd0f7e34f46a182a71a8a1d1c1f585a5054200ec0428023001a005400d81f717a61fc44418d410ff20d446a6833d18421ac43418b990b6616e43308d5301f634e402f86fa910702146f7874707d6169468c8d3f010634dc35e82a71a8a4b2402f8ce88fe3097c1328d411a7e37bc68c47bf8b7e0faa3c3c09b1e991d1e1f587471a9a10c42dc8d528e8f008c21490e48e3335148f98d3e8e07020c69b8015003607dc87c80d91a8a41d41538d3c87d7020c01183eb077d1af60418d37010a) (ReplayFast.packedGroup 6 0x354c6a285690e5508362d985b90be2354c2e98890840f18cc1038d4903ee35341178d3f00d241d469e8629041a354a13bc2a111ca34da117c22f1a9635246a681c9002e31e483387771ffa18a44068d52845f081c0fb806b20ea34f46a486291aa63534106c257002e31e46108cde840f35245e9820d051618bc103420d8c5e0724214801718f22f4c31486331aa63534357822f1a7e20a46978d510ba610da103d1191a8507260e48dd683df368c69d41cfa22a32820e4c6291aa6072469e85ab1a9216940e791cf1a96105c7e18d46839f0f9c1f08d470b4a22ec4d88d4c839316940fb825d250e18bc0e4828b05fa32c20e4cce7243e477a01ac1f9041d005e01a8d53002e35241f68cc50022015200bc0171a8223dc8048d4d18421df469d80031a6e067c01d842d027e353c2008ad11a8e0f1c43e86f70ef2073c0f78b6d1a7900d600b8d410efa34ec0018d37006a36cc80481c91a9900d61f687ef201235345688cf0802f1df469d8d99006a005c6a94035a01235343be8d3b03ee1ffc1038d491ade352a00bc903227a351c8048d4d0efa34ec1f68d49006a35bc6a880171a95081e22582611b2d07d68258d5083df10b41e390c6839335240e48d3d0b564af4399874917220cfc8178d42839310040e487490ef2073e21680571fa6015404c8d47001e0f1c1b5820f0b4a0ed20e4c77d1a762e4440b833f1a8a350c15b905a82c7352404d8d3d02c6354c6718c7906e6015a0b1c24904e2112c6a584511aa235940318c21085202b40fb8be518f20a1c7ea81a31a7505866a984511aa200fc610842903ea34fc123860502a726dc095c1ad035e36aa07dcc931bb5027e06a8d3b011f350c15d8df0810f1b8c1a34085849237bc2d28fdc81070de466040038582000601183eb1a92021c69c8001085210e4219808f1aa100060418d37002a006c0fb80011aa204ac0018d5308a202bc300809f010a34ea04fc0031aa600046a883eb1a92005400d877d044e1d0c63c8d41013e1dfc3738346813f0fac6a487430006354c0008d5102a611440438d3900460d3c047c09f1a9502160418d37001a04f41c38c78800704ac0008d51002a021c69c81611a8242746a683eb1a9203ec69e85ab0006054c0418d37010a023c0cf8d3b0efa13da0b0c3eb1a9203ec69e85ab00023544095800302a6020c69b8085002a006c047819f1a761df48a38c7919c63532095c15301f634f41f58d49010634dc04281610256058c6a985ab0e9a351412f82651a8234fc13b8c6b1a9a1ce43bf92170b6e352c2ae8d46825702b40a980fb1a7a00046a883eb1a92020c69b80dd010230846f78d4d1a821c0c130825b0256354c69f87050b560eb20b1c15301f634f40418d37010a037413682671a8a34fc0d582a7210905860a980fb1a7a00046a880871a72020c69b808501ba142c6a5806302c2058c6a9826d1a8a06ac836416382c2021c69c80011aa2142c6a584f302a603ec69e83eb1a92020c69b80850b561d3483d8d450ba6099469f4161815a054c0008d51010634dc06e8081184237bc6a68d410e06098412d812b1aa634fc37f8785039d054e07d8d3d000235441f58d49010634dc0fb84a71a9e054c6108def000635346a080ad0aee1c0c130825b0ab6354c69f85ab25424cdc0e7415387d635240418d37094e353c07d8d3d000235440438d39002a006c0a9819f035634ec6a2877d0af2072463c8d5302c2451c6a68ce31a8248141aa92b882c315e404c80ad21523ce4195816303dd054e0418d37024e08346a283eb1a92020c69b84a71a9e03ec69e80011aa2021400a801b03ee05846a981531b12072479e82071a9a18a45b680da841b020c69b80fb1a7a00ec04282a702c2354c0a98cd10ded081e04280fb104234f20b0c16101f634f41f58d49010a16ac41083eb1a9203ec69e85ab0bf200046a880871a72008c00a801b03ee0184031888b1a7e352c224850b082a02bc84c85e72181058607d8d3d000235440438d3907d6352401181f7015a058403080631a7e352c133850b082a354c2b185e70b564304445416181f634f40418d370076021437b873302c2354c133907f1a7d05861f58d49010a081a07dc0fb02c209746a08def010634dc1348d45035636e20b0c0011aa203ec1318d3f04d6354c030808504ba35046f780831a6e00ec1348d4503561bf43c481cf202e1d9c05680dd004207dc0b08d3b06820f0c0d585630d62049c18c41cf810e34e41f58d4909e6142c40a8d4a82c303ec1318d3f00c2021412e8d411bde020c69b803b04d235140d586fd0f1209ac6a980ad000235440438d3907d635240e784a71a9e15e40b08f391a9613cc40a41cf81f609746a08def010634dc1348d450356098c69f8061010a037401083c281f7021c69c80fb0046003400a801b00422f4c106820f0b6a292a0e4c4510d8242a20b0c449160903e6224809f8a161032001c015003607dc0588c21015e110c6a640018042000469e800304d236b40008d3d000609a40418d37035a0fac6a484ab010e34e404280dd013e3fbc0308d32813f008407c4003800234f40108d45013e000c6f78d4104ba03e615485a5041d000e6a2816107d6352406e80831a6e027c0e487070efe1c040008d3d035a12ac0438d3901f200ec04280211fde36340018d3f0772098c2d28153042a))) (q (q (ReplayFast.packedGroup 6 0x6bc379408584da482200bc04107ee22ca001c30306c500060018d37002e31e41638001010a035447b8d40800302140008d87000634dc00b85b08003023469e8001000634dc00b8c79027a350c69d82b72189023604686e11fd6080400080850162005c63c80390246023c379408d802e31e40018d37010a026c900813d1a7647f40b08cb3011a351a047c06100be33da046d14b1a91000604280b1002e31e401c80031a6e35140d5809f0de61b84046809b033e351c0008d3d054e20840b185a51966023a000c08d000634dc6a281ab002e31e401c80850162027c37986e1033e351c00081f71b46054c69d419f810a005c63c800103ee05848fe81ee813f02340018d371a8a027c69e82a710e5027e6dd808d9a8a023404f8d3c82a7021404d8152813f027c02f8d3900c6352c0308d3f010a026c5e9921f1a8616d434382b30cc2143454a409f8542000c69b81ab010a02c400b8c7900721bcc3708163013e05846a34163810a02c400b8c79007235348fe80d91a762e346a0409f800634dc0d5801718f200e404280b10de61b8404d8455013e036c0a9cd610ade352204fc085002e027c63c408fa19e3522046c2a1000634dc042809b002e31e4900813d1a7647f406a8d41011a351c8a58d49079e44841a3408da2420582043c4c1099a2bba042c085011e34f40e4801718f207dc0018d37035a067c6a88d3b0246480440f8579210d02160a98d4d010a02346a481c9011e34f4124801718f237bc0438d4707aa3f547ee806304f5021e042808d1a9207240478d3d0492005c63c8def00720de404386f700c6352c0b185a51fba0f147a14163811a35240318d4b088e433a043c08d1a92021c7a68087010a02346a481c9011e34f46f784471a96018c1df85a52591021e00b8c7903920f14043416187aa32820a9c62702c202346a481f502c6352c6a9808d1a9211040fb804702c2054c0d091f31a7e174c0478d3d010a0724124929518d5054e0b18d4b00c602346a48441010a011c0e4808f1a7a09246f781f7040a34640a98718840b02346a4816103eb16943944153810a07240478d3d049237bc00081f702a620820d0cd45088207dc0d781a11aa234ec877857b0ec215820b0c08d02c1058e0468d4907ce3d0a042c01718f2000c900808d1a92011c0fb8de31aa602146a8842f086a35346a583e51fe218548e740859bc6354c0468d491a4a351c0428d4d07ca03ee2dc8e08810b005c63c808d1a9207240478d3d08560f546a580851175023600081f701f602340fa40fb800207dc10282a11aba083410280fb1a8a005c63c81c9011e34f412481631a9a081c6f786cd03ee06b40cf8d511a76350c6ca932282470a8400081f702463572102c20d02c6353400b8c79039237bc0478d3d0492081c3138d530d9a0f2c6a382050e721da411c87371a96334c4bf4239800207dc0928d58841b00040fb81f5825e07d2103c5ab1c2107d60b18d4d1c2207d42d2801718f207240478d3d1a6e058c6a682491bde07dc6b3843b05460f440028d190956353c69f8d510aee110c2b091f30ec107d669b81c9011e34f41248def03ea354c2d5843b0546222c093882083eb1ef40b1c3a90392023c69e8249002e31e46f781f719c6058c1e7842d1aa607d469f806904ce02bc0218d37040e20dc7ea4207835608e46a241f5811e34f400b8c790392338c6a983a902c600041038d4504da083411c8d37223e019c69c81a903e908e65e981a51a7208be310918e841b023c69e8061085a005c63c83cf039209246f78fd4840f023c69e8061085a005c63c81c9049237bc01c800103ee0b0c37b87330402054e1538d5881f706ac13b408f839237bc00b8c79011e098c69f80fb1a9a081c6a483cf02a5081e10380fb1a9a023c056856f0b7e351c8e786ea840f023c0e482631a7e37bc00b820718f103ee04782631a7e07246f7801718f203ec103c3c502a505861f38d4882a70134372812b8dae36a207dc0fb20c6352207dc08f04c634fc03082691a8a09ac6a98245039237bc00b8c79007210ec07d812b1a9625fc2ae85d117aa405c82791ea8257023c1318d3f04d6354c21d82691a8a07246f7801718f200e418840fb802e31e46a383cb011e098c0e482710471023e02281f701f635347f88d4b0256023c6a4412b81f6353402281f7088202bc00f85bf07ce44aa047c0fb1a9a01140fb8405011e354422183b1015e34fc3138d530ba6189c31685ed1121023e07d8d4d0392005c63c800103ee054c1e886271a9e354c095824d1bde005c63c8039229e1d1400081f702c234ec0478da282c30934802900282a710cc03180fb1a9a07246f7801718f2189c6a9824d02a63f52095c12b035a357207dc1c901f635240b085a50b76354c1038017196631e2103c42d002e31e41e78def0dc21b9c3ba879706d1058607d8d49039209c400b8c7903ee32cc37286d71ada083c0b09286839335041038ddd1a9a072469e825d01f716fc07d41c99bba35346108d41040e011c0e481f71a86083483c8429089a111c2278d511a96354c03192bd04ae3f6c1438202841b350c6ee8d4d1842350410380470392005c63c803903ee34fc030824f18d61ccc7ed822f041a02bc214844d202e3544143cd5b255234da106cd3f00d622341068d4a845f34fc0308c21002e31e401c826104be) (ReplayFast.packedGroup 6 0x130407441f3872e1d5a051c57925c100de4c180470086010400a8009006e120408b823916024c3c2bc80a3123e042c052cd911b9612ac6e940a38086010400480150902045c11c84b502161494805403790f60f1443b80a3008e01140218041002a00241db8037022e20ec11c8b01038a400c13188f91e2e204c3b88345060e0b2446081270616384c65a80a51c0500de1db803710f621dc05180950086010425181ab047207a407f818b030605b40f9866f19d507ce021804103e62f1c47488c5099238646bc8e4d207a1c4485043b7806e21ec4c18907076e128e26f8018876f260c48f8e2f012a010c02081ab047203fc4c1883f10f60f1443b8047008a0a3c91d81270e9e384c65a8e031c321d6c2518f951c360c2c3b48e17014b10b41db4037930600dc4838665074e22d201bc87b10ee010c020890d014a06ac26f8036814b21ec05280a3012a011402181f109be1c04150833d11ae15ce2b98e1891af0294051870105420cf443b84c9008601044938ba5061a05047074701814602540f48043008221ec0f884df0472060c0c680ff0e02235c334917b051a491426488c48e03028c04a804310f607c426f81c5008a0b24380830709324bb41c68623130e132406f891a930f463443b490d808a010c02080150012045c4868239160219a425a81c50d224cec40988c10ee24604164489b892e226a4c1c5cd10f519fe33f869c92ff139400c47b983c21ee24a5c22b05ed24ee01991d6927317d48d391a8922711d478a48f785de1982474c66d0cde2312472d21f1a19237e3ab829f0c86192494448b9866645b23c3d27923921e8205bc0b71aee03146b540b7816e02e4757476386f20f8c3c3471389be128218dc1a706361d8c389815688fb11f423d8026915b1b142b148918976133450e488d88621172441c587036e15fa23fc49508fd02163638581010a15fa43ec08f08962e4a439c521137d093e2338634843b093c10e48398896355241bc0691a4d20a602f905e904b0c8c17d82f0904301f48cd481f94d2290c2868968902b205425e84d515a9205656184c91595203652484c3167d1ffe3ab829e8ff314941cb935d21791fc65248b3309b22df23f7c2a31bc91fae04d80ab03d11f162c592748ae30e142e243758ea207563e2876d03aa3e841ba85708f8f112c20647c18216041c4d447bf8036044a3dec0230022046213fc27f0c6909a610682690e011c7628e817b0e421c747bc87b113751e4e2a381e90b011e2608389a68f0b074441c4781925a127a3bec25504a239fa3bdc98103aa26523bbd2930a1d1dd607a90388ddb26245cb408581ae0212079c29701e5146606186ec89fb146427e4769836e44723b3c303168d1d3629391848e93148c8af4741a46a2ffa0ebc2850e8103f604e80fc814f05bc0eb401f8be6029a009c01f0025188e34586228a9317dc2a44423866a108a37cc4310df11d1e2938fd6854b19cc152474382762aa2009c00b0025188e33486228a930c0455741678a92059a39cc4cf24f91cde17d8adc8e67155c8b44599852a1662398c0c922911cae0648824848b142c12247198226045401991d28e0f00c4382c37b07411c0e0dd91f28e03195c67241f583ea32ac1e883cd0792345a0fac1f50e020f5c1e98d208e033bec1ec8d1283eb07d477e46ffa63a3b6a37dc4e10afd1bae13482128d7b14841cb84cd11d118363fd91670fa618e493a460789ae3e5c3e287c70fa2202c98b927487b71e041ed45ad8bee16b2284c65f0cae2a942848e0485070bec141460587d23312074cf6701d118062aa91228be3459c346863f2509178e0db90a68ba7138424d43dd8fa20f722e0c4e1025e03ac07b849a8b6f4a7c7ef849a8b6b0c0c8ee8204810b111404245b38d9218ac1b145b186724aba2cfcdfb02ed07d60fa8f088adf153495641f7860207da247c10d091d15a67348e1d027a34222aec4eb08c613b22adc4d516a1152626e84c909aa2c722a2c8ad24fa2c842638b488a1b049c1b445018066125c7b1811689ef1d648d544f1859a0b3c1348034890f394c701813d19c108561348214844f089c552444785f6244a220c3f7073910de0e186c1086e11440b28562886f0bfc0ca4435820e042c4c1422786c20d7c11386c4870b0e147a64429813244220fec39703f90fae49d86908787182c67743b9887e10321dbc2550a0d0ed6659842d12710ec60ca802f03250eb63fd863f0b450ea61cb850082a70c040a9438781da05aa1b9c02f216d0da6083814b162a48ea1a7c385077d0c664c48b9e8623153c0af42418bea089417e8240858f163451542c386462bda079cb5f23be0c74079921f05a50b06304859e8567183c30642a99fb20aa4336866f159a199c19986c485533f64336866b0c222dca151c0230022044a13bcc0904ee135426d8b48850f01ac224920284f714b4587427798122df460484cf169d098e70b8dcf0272340a122c1bd137908e65ab82391b22051c65a4239828204ec64c420d8cae197c1664207928617aa102c303234907de142835e83eb32ac1ea8d2283df1a040e4ce6b059906ae0f98ca2834311d433491bd093e12d41c68b8882470a4c17f8122833f03047e741638976058623683970a4a121a091d1950246104a0a9c5f710b9048e0ec8d1a813f070c2b0408f8bea08942f7408d885e)) (q (ReplayFast.packedGroup 6 0x114a1b6c54d10de0db428944259e861712171c39700821fec912879f0c76459c1714389800a1a14363833b1151058e0b18ae8829f182c2a6838f029e429432b801f05da21ba171cb3f1d722cca114c525072e1af431c863b1bbe168a10ac8e11f6507fe065819481d34434074801e822f0e5c203885324921e1a052c2fd1271010634f8041014a1a845a285f30cca045a0f9c2251096023a08bd19914e90296020869f014a0bf453a40a5873a010434f8b29072e2eac3508f9f1689028e2f9917680ff001417f81650f1e102c6664045814646f2020c0410d42011459286a50c8645bc5984045808a19f40208117014a182c2f992a522da0e3c199807f13fe1a9425b8957084a04340f940a5808a01042f992a513fe18fc4ab810d0ff101fe59086a5132a2af41cb8a910eae34c2022c0410d4201145a181ff042a045c2a6852b0d4201145a18041164a128c08680ff00fe029210ac6a1008a2d0c0208b250d4a19049b58abf1dee4d44404407f9332071497040458082011426584e7042a03fc1ce8c6300fe086e1cb8b26842b011402084cb008a01041c484e717f62eb47cf82150ec20b8c1ab42158c1631dc6b181170aae155402086a10d3e43bc634843b0bc2003c114910d186a007c28582530cba0e7417c8c1d0c06318c199821501c21fb41b5821b186108a6002843b007e1a8c11482e705c602bc60e8c5b0162017c0d380e104b2322c04845e18082182c63b8bad0bc2197432a859d21e645b46318333042a025461845e1800a182c63b843b007e01046b1801f04520b9c171839d015e307462d8c630162017c0d380e104b20dac7f24389822e182c36486c30cae193428882e51f3d011608b8045029f153432d86550a1e17841c74045822e153430585f30d92007c1c782e323b5010608b814f0e6611d4020849f071200c456d804523a207b4006812f005a46f423ec69b1601053e08b8041237a13bc08b8389008a11d4020849f029e00c412091bd096a1534387936b05310e260a781170cca11d4020849f237a0e841bd837f233614542a684ef0cfa23dc886429994aa207c0e5896883f717d48cc414f8d4219941d38a708083045c0a7847d0cfa03fc0fd84b5053200bc020824113950a660228117029e11f414c81fb096a19f407f84750cca3d74330811302d24ddc28a852b0082179c17c83070666190431b8389155a011c57443898c86190431b8b1f165a011c55e4041808a1a94350864315d6010459e4299800a053c0fd84b5022e19f407f923308ea199435086410c6e0bfc0b28d0f0f1e043c08886710a560a643308b9908162cc40238abe853348cc2eb838883f7001408b84750cca126401986bf05fe0594687878f26960dec14c81fa8d7f045c35dc4751e4614542eec1690e3111f633e84e108f9053e07f811708ea011435285dd1e861aec2a6870f10de1ccc9b58e6b0f2612d416d8c4918aa3014255814f16651aee08b84ef1e46177608b84752336104c28a854d02d213bc38c45d7800a4142251c6a50d42053c5a141fb800a333417b86bf03f511f6002854d246e02141c74425957226446988b1c871f15343614161a17a4c340b04375848a17a208bc6a3140503a62cd87f2808b1a843518323008a03a42a68b3922da001402280e90a9a1a8c3508b390aa2154c1918ba305f619644128229015e079c7bb40e98d4603a43508b39008a045c32c86550d7638141228df2822f1a8c07486a122e22ce2074c04506462e8c17d85550aae045c0744221901a1fc208bc0051eea182c2f983631fe618d2074c005008a155c2aa852b06462e8c17d86a50d4218dc59e80e916860e3c8b28fb081d300143508b3106462e8c49984c305aa1a845988abf0266049c34d8c10814b1a943508b3d16620e3c07440458646010c35086a3214a2ce2021caa50c9a195c19186c905f63474212850e80830dd414f4037800a355c8ca822108f900660d8818303d100561aa8cae801327f40974005803200dc0048015008a0014089830321ae02940f2862d0b0d001600280a509424c7c2e68044800b001444084bd10fd00160048037008a001400a8117014a0b5400c804300822aac0f2885525aa366a052c0050d360112002c005014a0062002c019008a13844bf8004812b0dac2ee4045803221ec0228e6d094600dc04a862f06b5025604a8c9b10fd025602280150012120408b4045806e010c020887b0032011411c92f909be0794388887e808b0064449887b094600dc022804306ba0d442eb884510fe1c4404a865320852116021804109be22042648aaa8e23224c24088448baf00dc251864d0e21128e25185d707f621ea2ebc5d70032224c01b83031076079457282dd06c614ac18383291a56225a2ebc8930bae211642a884510fe149c64b45d789460054004811310f60fc425044a3912600dc4358301094617dc32593790bf220242eb8b8f111d20fe76e8e8d0b563bba41dc3031ff51c4631791188e033e7c082453d820e3eda052c0370012010c0208239002a1c040d54095806e02540048b19238a01ea023c127051e14f2002c8eb000a23b401b8095008e010c02080150012045c00c92f90472042c0f290b101491c060f281128b4f0bfc2d343479fd61b841a346df89e61032251c8890b9221ea01bc0371306224a01bd037006d0ede35186de868b) (q (ReplayFast.packedGroup 6 0x15c632b85708bff197c2ff886e92ef1af40c947118b1a37b424186d4866f12d42c38276866b0cdc19a87108ff714a428d89b48fa71fec81287d30c72168a4bac5250a4228424b4c16522f5249e098901f08f2126a260c4c1124e2b12260c4cd09822b0a476c52911d924e6294851b12b923b629288ec8eef0a3c3bb49338492213a493c4bb159d247e03e8512904b1b04412435f85ba0d7a48dc5290a4a26a2486c5250a5225e2460c52511811ffe147810d072e1ffa483c1511545209e29489608eef149c086922c8b1f19543bb419f8b1e0c340cf88268bff153417586c686870c34505419f8bfe3bdc40987710b1e10f499d83430346067a3bbc65b0a9a1ddc1c748fda0de2be219cc3390c324aba460c52912b1225e4fd89f3118227d2448c891112d081e90f82068c4339ac3104087810e2bfc25d8af291831a8456b433b8d0a0cec46048f989aa13245a548f7873221aa106c20d006923b628d89a091d7199423a866091d3117c23280ae912f28342608a1090670cbc19880ae904715840de85149043385c09e8d02903f08c456347ef9066126a2adc4c90ab51e060e180ae8ef749dc2288cee8e6f39ac16947018666169a320c24b01191886075841e859f03ac16745b585fa2e522cfc52f1a1e29aa286c52912d101160228d0e891323fc70c4425824e1222001c1e500050d2e0f292350b6a2b9214cc425228907863f790e6822f045c0f0829905f60c8c7c8862110b905ee33e82c3059a0c8c8b68aa502f63ce40de86b90e6d0b3633284e11e620b341a58359153e3e42166cf3121ae437c7c692828533078433e8117115e0a64199936b0ec245b428685550b3e0a4c199867d0cca298c23a87991ee604bc16981770599167e14981c1037a0224169455585260ccc33e866509c2154c79885c105a6167c044450da50645e21c4d2ef05a50a661c481e10cfa045c84784b509c2088414c4389822e0e1e33283a683c3078450443758c1617cc8b690a50cb219541ba82f283c3075408b83230ec20e241c3822103c201043fd880b26f229ba1c3c32317460bec33286af00863e7c39b850d0512404478a816b070e1e02286c32305f6154c49b86c922660d8a1c4c11702a6075210dc14f0a9a20820eac1d50a52045c0ea8665074e29cc52a804103961f2c8468809060e3c5c9bc8761165d07560ea821b03c2086c08b82218cca16b417f8700843707544ab81170cca207c1f5851b112d07561c4821b1302208c0f6877b132a075434282db09de39920eac04103a9086e11081170b5a199417f821a871301041c482a10aaa266c4c889ab0a19155608b866507d619948e28a69099229ca1c4c0410712266c4c8866d0a1b13248b34389822e199417f83eb096a14343428c510ce222bc0ae83888a1b2b042648ab887130e24229c64108a5108e0e684c30a1907761918ba30fba154c33e82fb0646108c05781e70b0e0bec1b180d90aaa1e1c0ee8422810b021436148239336136c4ca480590461c620f0c5290a4226520edc1e103b63ce400281651009235e46b88e90832105c6b848e99d9e10846ba48d79aee3b8c20e8ed0918b091c73f48c18aa61b1a45ac38d094122ce1c689771069225e59d84c91655207e23a870e83ab1f2c0ea40478cf6011a3eec67d010a4ab239cc031074115c632d865f0ae1045e4ff811705f60c8c5d187dd1f22404c41282c30cfa45b4247889705aa22a439b81bd09960d8c0e28739103d22a633184a8904b154c1448b5d10fd123e1918ba305f621140ed86b912e90a26144848e8fbb1f7408b40f380861a145af927701e6154c0b547dd86461d842e7448f899621fc3ee417b864605ec55241dd8cb22092021c54d0085045e4ff811703ba281425b8a0083bb045c586804103ba1fec3cf895703fa123a0eec1dd0cc6045c17f8837a1ae17cc69a4005800a20da042c0050109225e00289328e07001438145b5800a16d2113c005044d0a1e0028286912700149484597800a165a159c0050565223e0028cb69113001452540a1800a02823e6c0050f9922060028b6090ff00145bb487b800a293a43bc005156d13fe00284fe90d700144594855800a22a2429c0051315212e0028984908b00144d7480d800a2a323fcc00517311fce0028ccc8fe300149a547ed800a49ca3c3c00520f11d5e00292048e6700148f94711800a370236dc00520ed1afe002914c8d7b00148c446a5800a464a320c00522ad179e0028f3c8aab001484544cb800a3dd2057c005015d009e0028026891b001477a40e98c16089407442e38c162e4c112865d0caa44347aa82450d85077608b84cb161a0b8a0bdcf8b0d89058e29380412415045e0bd8163021a149c33e83970bce0ccc9b5876122da15342aa811708da077424645e7821a149c33e8041211e12d48e1417b82c605ec4ab4117966e045c5a041dda61a3a6a0bdc67d0cc60bfc35783eb096a4a0c199908e82c705ec5768ae903ba1b6c0b1446f8f961fec4048f7911f903a607486c287d70bfc8e2821b9f3e01c20bdc17b05fe492c1f585250bce2cec085846f0082086c94445e78a4a36021f5c0050a9a210439988a882f71494020881b0ff61c8c3d1880b07d6086c4cd8109039612340bd846b08de05444378b3a87d7149426a839707d517862a6936a8aab2cc408b8b2a8947175c5c94453800a) (ReplayFast.packedGroup 6 0xcb40f28303064a154416e880c864b48d40f283031a22119c2d941d78ec20c92079c00301e6075c2a48323043e1ae449b86bf0c2e111432540f381e6000c17d832306ea21cc193c9d3139e275c3509332864b1b242a88553099617b41af40f38d1603cc001428988e22612079c2fb06461d845d180f3064a0a2405582dd06c10c9616e844680070c94193822100050ea625a88b480070c9400189bc864b0c9c1928504864f14140a989910006246c4b38a19147e043497983a909ee1f62001c505064e17dc001901d10121a7c4d882211f061f2a30ec2251306268c4a0800d002246e43b5865d0c3a46a23b5c08f10fa1032193c3270a0a1a2c0eb85490fda0b7410f876a8fdb4c640fb8f4f01921fb23b5c31d16be1ae47a78980864f14140eb8549050a17dc345821f064e0b7418e8b5f0d721cac0d886bf001a47340b583a70a9619442874327a63207dc0ef86bf060e11843b58802864b1a2c0f283010bee0a144dc93190d720b74192832709ba173c30984610c6926ee332838a932314141428b8e8e1b136c4c8426583b21582001c1d7050a0c043868003060e09941938d2b09ba14ac2308d10937348d40f285f708c61ae42c187670bce192a386c1e50d162a82282c9db13761c3428282208e1b26e4282c70d03ca0c0c332901d10121f4464d89cb0a0a3e7c4eb470d8e1a25424deca19045228d24ddc69f203a20244e685250f9526e643992e8936f48f44a849b586060d7a4d8c165131e3dac29586531a560c1c344481d973a20721b0cba306c2077c2654889a46611d444448b99ea6001242ac6851171114e2298854935f48dc2a68854935b411482585808e6f0a4c39b82f291db05a436d48e58d462a5a36cc68505fa0ccc47285fc8cd71b642f088ec88df4094336866b135a11bc5a549ab8a2a221c28849a9905a412c16447318e620d9a113c3290d0a089a4d3c6a1145508ae115887a8b6711842d945bd83be16f20f3c6350b0e220c0f382b29347260c0188240934314a4213499f837a02ba4cdc63723590e261c492c29333487c8da46ad80e64c4a2f8c55f0be117b6356863508c6173a1f9c02d1e6e0fca222c44508861b2214cc60b0d0617242ca829881d308942f680e88c3b2f740b5461b8c3a186c05747ad8cf61eb226ec5f709b923ce30885c911e526562f9922284a70e4412944b795022a2c25b8a9c8f5b1eb432248e986560cb4474864a932313245bd498b8b1a1b524c4cf9324c525fe22586c28bdb195400f437380f20dcc2c3439b873646e22cdc5eb0bda166c206415f8aae057a4a0c983005e09022f8ccdd1cb639f472a8e751cde39041e581a283770bc419e82f103760bda11cc131047111ee31b85f08817059423d840b0a29248e056934492171a7c3518b5a8e171c2c4858941096e248a497c1ad1c9d24362ef82f68ddb461c288431993120c64376852d170d238621c842f1a41225e71991fb197d22064708a048fa71f4c4f645b3910216ca433c867112d23862998a0a911b223467048b39e9e3fca387ce8d0282380a155c2ab0e1d225e76e8f0b1a09223674383cf1d15175e2f585ed00d6175a2dec1e710fd0e162de83848e23026405481ea8dff1bfc3888e3f1a05219e4338d03079a33fa433c3d119d920d62558ee0902b43bc70492ac8fa7049c511470f8e1e3b4a3d0c9e1024e283239ec67323151c4677983c719f91c3e68283cb1db91bc69378cdc8db711d410c837b0a29165e8f68597111113062608fb4875b1a3c404880b0fa20eb225dc4bb042914f603486f089eb101c12944dd95b21b6c49780ae84a745ac3d0915504a61cf2157c4710cf104a61858129055d11fe23f866088e71a842c685a313461b521dac50b037a3fa210cc47514a63352071c0e304320ed42648ad2876b038c26a84dd0992086433784b50d162d3459889270d1e20243a884b505b648ec07f84a107f208e210cc0e304321a2c40a80e30432132435084b5076a146c56691bd23a603fc1c6863c876b1f4c966838d01fe128210cc0e3076a086426484d514ed0ed61da80e30432132426a866f08e6267a10cc21901c511ce147853c876b038c2d684d50992283210cc66f0d1e20243a887d1096a48ec07f897e81c7038c4f5821901c619bc34688090ea248f44b1421980e219bc34688090ea2238c07185ad1429038e10c80e3138d08661c3821901c61a844868fb48433038c34988090fa21a843e585050a4223844ef89e713c2137c239419f99ce084c4338aba81c7038c459866f0d1a20243a88219247a2562071c3b5116619bc34688090fa249e43f1916b0b1a201c3ad87510d420a3c8b388350432038c438819f08d611c450c8a0f0e1e25d2239cccb23890ed6459889686df0dac1da42199dee201c350866f051e1c448b340e3a2d61634350866f051e48ec41a887106de038c00386d3209e11cc27a87a122aa094c10c44cd88521afa0adc131026603d40ad43838706126201bd25f006d08a626682288f730c043dc45ff818a223200ec0c3003911fe32c85fe83e70bf40f9437d86fa11fa3b4c0d70ed11dd615f877483df0b540f749878d3e4232422c3031089005e0168016876b0f3c1da40c18182363a4c2c51b1371260e2fa8b6e8347095c6b3401d834600724c0c1b10d7d22ce34988090ea21f44350858d116649e24bfc8b524f1))))) (q (q (q (ReplayFast.packedGroup 6 0x1d447458e8f085e150c6b480c70196032474086d119c200e43a88e8b085e02c43c888290f62121a368c7610ea21fdc74545438ea23a2c747842f0162026c02e86d11c0600ec0d686fd0f86108420c8e851d123cac2798543094a452c74646d18ea23a2c747842f0162026c04c80930e86394c06786d119c23a0401c87810f9b20a43d8ce6b1c851e063b087511d161e442ff84211d22020c742476f88323a223a1c7511d16026c21084191d0a3a248a58f431d1a0f8c3a147618ea23a2c04d83c50ec23a341e983cd1d0a437474347618ec2026c3b7914b1d091dbe3a88e8b07aa3384063876b884235a23b3c4171d111d861e287511d16223474380c7078e35a43b08e848e0b00b43a887051d151d86016870588321c14744475f890e050c8268dbe8ea3035c0698749812e33847298737890e050c39b47438292338239bcfc71b7d1cbe7218e6b1c051c4e7298ce1090e050c7ef8dbe814b059405247018382170a206c023125a46e420646ed820e256236cc733000a22b2164c523020e48f40e682c88da73bc441a8e1c86870d0c4ef443b898e3eaa070c17301c2017c01f843b049a024438b86df02a91b26221878089670f142598fc3077e1ca40118131112d19d634d8e2c886f003c88d40658bce019421b466b89e61562325c11514be1f046e8463b8006276231cc0f313b116b60938f950cea1d7c295876f16051666238853b04bd0fe614989990e6d0ea60678f2e84d71a7c3e08bf082ef09ac2dd81768403092410043578332065407688c886230fe456841a18146187c34380178b5a028c00b89d70d42082c290851b13a6274423a81a1062226bc4ed420b875a0ea47da401785fe082c24a86650146187c345800305c2166400b8111092e0e3407f85c921be0e841bc88670c7a281a00bc1111e6a015404980168417028c30f868b06ae000c24c84770cbe044433282e10596082c571886a86af1994051861f0222043c2498c8f06ad187e00180e281471994051461d9a02341c27c8cc68c2f46a432e808e8c1b04c4099800d012e3cd22f6caab193e17b43a18145195917b664f8a65192116ce4f38127143912be02b80d3095d165e04c910689670f041df809b0965163e340869c8b1b00e401f8cfe859f0a8c089884b059d14fe1df8edc852f0a5c7be450d8d0a0ca44d492768a0b01747ea42cb8cae0b2a27bce8708723a3a27ac5e50c3d135e6e78dc9078e372a265c4b5069609da25cc68119f1072614981c905e5123e40086d885933dec0c041e78be6199423184df19360d6c0f342278602089a106c6810cc60834164447f8d3e4d5a18ec0091ee604ba0f7c293063a07bc5af447b9132347a237ce6b0dd90e6e088839a8597196c32f82ca87b70e4c1ed87c4888f11b425c8de087bb11b433b924e87230a4c1998b9a8713149c4ad43578526165a193c0a90156187a185c8f70f990a76143897e834b06944978df4834b06940d48e1a83af075c633407f82ca01fc088893b23710116022816508161e3c08887f912190a661498102851314ec14441d58cda12ea0acc76d0ede266c3e5410397363eb45c740f381e60564081833303aa1484294829912be146c342829d05524abc3fd83910d1e17e42c6841b21910756079815902060ccc14980030d160eb41c6839303aa0dd407f91b90e260c2c1ab8327258605441c48b0b14c2269a1c4c3ad071a0dd407f91b907121a8c3508b7487130eb41c6837501fe46e481288190c761ec45108f1f14350d5e199829317160d5c81292c30c7619b4154890714410d5e5438a8f0cda14fa185c103053321540ac40f382b2040c335815902060ccc14983ad072e27345cd8299142a1a84079429985260ccc5cd86850bc24abc77f83890b7611ba081c1590526040c294851b11820a6406f835706160e463fd82a91bd90c2e06f830b138a270480e868710120f744754357852618744b689710d0e165447542998a3614a4290838d07260e1c4b6896f19ea1432081c35725d20dd41d680ff071a0e448dc82990c3a228481288190cda1f844d98925170a2de408184f485330eb41c6837501fe46e497488e505310d5e97483ad072e2862185d1b11bd90a7633284750b1e11fa14cd2e91f9240920fdc5f306ae233c14c41598006038c0ac88c10a5218744a841598616000c34582d901c60eb41ba838d072e0e4c1c880ff053a111c23d866f20ca1a3c3518ba90082201c3ad887102b207ec8dc8713144d07ee0fd89cc88f7000c07189e10c3a271a223c95912a646e483286a312b90c2e00180e313ba000c4aa8447139218744f941598cde1a3c409877110121d4438f8b63149a45847ce80070da60c2c18486d70e2e05643978748875b0eb431c86372215111e29487fe888b0a4c47543c389ae18341c9847a86eb4b3431b86431f6d0d8624d82c38fde269424c41db88a2076a0eec2c303b9078622481e084bf1a8c89340c38186327200ac25f0029048e3808122802f0e6400b432d900a46f2192c39301bd075e1e58c6081e722447da4003800603cc0eb877b19de0f0c247927683af000c079868b03ae17dc14292210ece26d4196832b10fe223c47486830b9d075e07981d7020a075c00180f306460c0c1ba41d7800603cc91a81d7065233bc3bd833b1089075e00180f30d16075c91a8303104a0c920ebd23503ae) (ReplayFast.packedGroup 6 0x380c612801d0ed63a147e98ce1027236fc00a8e83007635a405c81eb02da060c7b58e4301ca029c747842f08323cfc7448e7f0bbe08cc08240a7817200746928e87085a3cfc73f825b050e1dba015c0c30ed63a146b480b908aa00b4729801d03664114099812f1cd636fc1508021003603d4721817301c23a1c01f80a719c222340a380ef14023a3409084ed09de15e4747841903523a240648e9102aa0b143428e8300561acc12d822d133a177c8bc4155905a0d540f482ff032d04860d9812f00460034099847b1d7617041d140a7805a394c0d9812f001a029a077c02d1ca641146df876b1d0a051c1fa8e8c81c300b472990451b7e35a43b58e8501de0f7c1f180e11d1903be7a1876e81c3051c67040c984c2112c84d40c38ed63a140168e53003a3cbc670804f003a1dac7428f2f08aa00b47298c250192380c0d980c3078a22341bc80f9077e04cc1658f4a8187030c0b68d69003a1dac7428f2f19c23a0485090351941032600e876b1d0a3cbc67081390709031e075889a818700743b58e851e5e33840618e8d0e1e051c6df80eb0e69030e0168e53003a42c4747842f0ed63a147978ce100723a046b4805d08aa030c44680831d221be40d4872e818702e465086e50dce1b5c3cb87f70aca07b419f827c809f3a343878147208a36fa016c01d005a33840278e03026e414c6df40a7803a3cd2027c02d19c2013c6df81451d1a3f4c742809107fa3a2c2108fe11ad1024600e8056809f00b4670801d009d00b60168049038a05247468381028636fc24380eb0122029c0618115092e33547428113054600bc6b4841d08423a241dc8e8a818706fc34440a78092071439b4091809207147358486805739fc3be802a805b01240e281431b7e121c149901e8057017c29c805f02ae0c6c38b8540803b024c04b802d0cb20244729801d1ad2031c670802b02da050c3898dbf005e0b3a015c01d014e35a200ec7511d161084742801d0ea23a2c04d84190055024604b809901361afc6b4801d0ea23a2c21084191d0a00ae9598e88803b1d4474584f3003a00ac72180c31ad205cc6df809100660382048c02d09e600740158e43018635a40b98dbf01de024466a90d28187024401684f300563354721801d02da0324729816f1b7e03bc66c402b805a025c149802b1ad2031c0648712805700b400e816d05de39fc03082eb1d061df40488e8f035e030c67080cf1ca605d40158dbe81871d4474580911d1e10bc3b08506803b1d4474580911d1e00b43b080b1014e35a402e801d1ca6033c06a8ce11d0200e406180f91c0605c40908e4302aa01bc74186410dd105c638a86e30e590556175802c81f303d482340c381223a3c01681a9035a06bc7218e031d060afc8f4401d814e35a43a88e8b005a071400e8e830eea380c2108e85026e36fc243813f01f23a3200ec0911d1e1d4474581c5005a025c061801d06823a04068848701ea04ba061c0911d1e1d4474587611039029e3a88e8b01223a3c217802d0162031c06580c919c23a047298039014e1dd47418341049600743e68726814f0324063848681230244061402b80563d72048c091014e3a1207cc3f724fd024607c8ce1018e35a40488e8d07ee1c12048c0911ca600b432e8659012e309409f80091c0503e602480c38e920246016865d0cb2025c61280cf19c2024474280091c061c3c09c85791b7e125c1fa84e88123026c04c80970d7e0242016c0c319c200b4746870f028e36fc04b8fc681871d4474580c71ad2030c070c4211d09030e06187631d0d030e0638d69019e394c0168e8d01861d4474580a71d0a1064744837b069a03e42798e4302e20674070815501ba03948258e0281c31c6c3cb8518814f031c048c0911ad100b62078d69005a3a14048c75108423a2a016c543019e394c0688e81081e35a402e87511d16091c743842d007e030c058809b005a0fdc20c8e8906f60d3407c839f09e6390c24b819d1b7e029c07087171d2202443d888c48a87030c2078d690ea23a2c20c8e8908423a144438093013602642a18e530eae26548544543838a0e02207c0c3018e03241c043859b7e0fd428043819ca61d7c67042478186026c61283e9070a43ba061c7511d16026c6128e8f0186159c74682471d0e0fa407d83c10ae23d2a123c0970132026c3a88e8b1d1e15ac72986bf1ad2033c67080d51d021d841c08e89048e3a44126884e87031d44745856b1ca6025c04c809b0d7e1e02061c7511d163a3c1c08e870a8635a40618e530ede17fc123c0d51d02017401f87511d1610bc058809b012e10843d88e851cfe0dec123840f0ba247ac7fe904f0dea4aa40d48e031b06390a061c05d007e1d447458761018617fc3a88e8b0e8633840688e81048e39fc3b787511d161ec6210883906f63a123a1c049038a1d0a2ffce910bfe3a040688ce101aa394c3a1c0970e6d17fe02e803f0ea23a2c2178761016209342ff87910de620a4397c1ad0e5d150e1c08e871d1e031c3a88e8b0a861b466598ce08a871b9c3cb87610ea23a2c21780b108b90e062a186d11d120e043a18ce101a21ec474047438da23a243e18e8101aa394c3a181431b7d1f0e1c087b1849a091c74888391cfd1d0e02480970e851b463a88e8b0da23a040658781883235a23a1cfc7090d1b463a88e8b049a3a4404192668a87)) (q (ReplayFast.packedGroup 6 0x27bc4f289e90b1627ac2fd8288808b011449c851b110a028c270867d010a154c16684530672423a051c0450a3628bc49c8a1b0392028c51541c98a3617440e782c70391073e2fd85c714510726339851b0b8e28a40e4852b16aa010439e87db0f89072635a92711056106c3e89278808b138423a80450b9a0d82022d233008a11d427091d302ca26aa022d17905fe01120dfc6db23a506762e68040833725844f487771425065e33790b482eb06c40ba407f85fe01fa0cac6651ea1063e33684d0824303d4090406980d208aa0b1c6a30f59053607589ac829707940ed404380860772094c6651111030e18284dc817719ec0944041822e28040ca89df0cf6049c14780411416030c4ff810b0a4a11b468584bd10be1e6c384875d0f521b540a5814d1f2a0ac425880bb062616a436640c39416063c0b18197032a277c1478a0109c2030c4f883430b59065e0ca89df1402058c5028117141638d411089fe832b063c0f781950666282c1978331060e0a4c340816305fe280402090d70f9e280c0b290ff032e1e3c64689fe832f058c0b2818f0cc645042ef90e7123d06560c7868102c60bfc0e4819507f1058e0b1811714022204502819713e2255c02084c30f09058e08b8a0b032e27c44ab81630ea6277a0b1c16313fe063c270819b0d7647420cdc1171416065c4f88957020e072c1498a011406147429d871d02a2065c4f889570396010484683070335058e500816312ad066e96189ca832f272c454818e832b171c0c7ca0901e6063c5038a09022e282c3348ded03fa19948e289ca831f272c50481171416063c0ca901d10261dc414c89f0832b282408b8a0b0cd2063c4f8834316d22e3a0c7c003141105761a38200818713845728f8703ca0c0c3319159018605940ae907282e716441ee414f85aa089a03ec97525d101de8e884e10bb901be03e806f0c4e2d62037d2370a9a053c0b981e3030621bc289865700de0a7403b4173829e086c08a414f8bc215340a781730cc6484c2b79013045e0db20b9c07d031e06d4021814f01c648dc2a686a505b6086c48f87891cd605ca03ec14f0a9a01f41c7418f829e1534363807d8cae01f4287418b81e61e220bac185099905ce3e98d9082e3186c251416fa44e19120adc5251eca4c343e241578e7642e41b14155a0760b72090c2b50261047e83890730c69046e17088d68227084c90f8f4681f325444e981d1139103c6355865305ed03be5d88a33179903962fb8165074e19c44208653046218044c7883d066a38a4356863481c3407c917815a81930c0c11f82ed023d030e0ca83b11d4d030694e835681670bec10f831f05e9029e1458ac70f0d024631790d681172e846844081861a1ada03cc3e11f8501de35e806f8a9a0e3c13686c6809f11443608a84805b205c06087448057208c2ac4029847a4714014401d89e6105200cc02d1ca601dc670804f005635a403b8ce1016600e402e80191d1600b4729801d0afa01bc0f590b1033606d40d98e8f1d06380c03c83c507ca0fbc74384f71d0a12ac1b583b30ef21bdc12c824b1d2218ac7404079805a394c00e80191d1615f40378ac903d501be0b6802b1ad201dc67080b30072017400c8e8b005a394c31386331d223a04126806f0dd21bbc36b8279067e400c3b4819b17063a3a03bc0191d160ffc048403b822a044c0788498805700b4729802b031e00647458c2521bd00ae00c8e8b005a394c00e8fe119c200ac0f5857d1d1a1c3c0a380791b7d00ae7f08ce1005a394c0d98e03027200ea00cc0a7003200b472980c301c208f46708077003a029c0168e53018603840f480c90102022c19f8c25003208f40158e87122e08dc74082730da1038600c8fe100563a1c0168e530366380c0db8e8f0956029c22a8ce1111a1c3c09c8dbf022a137c50040c98186029c00c802d1ca6077c11e8ce1019201de7e680771b7e003409c812f1c050326612801d005a394c00c80a70186077c11e8ce1017e0cfc0158e87085a00fc48b8235046e0322061c0191fc200b4729801d014e07ac0d98e03036a07b400c8ce1027236fc0fb8fcc814f00ac743842d007e006422a802d1ca60074612818b030a36fc72180a719c2223409c8e030366030c0f880ef01c2039474780e50366062c099812f0a1a0b2c323849f021622c450c40e58366412c47f80f70a1a0392077c02d1ca600740d981f10352069c7478e83209623fc19480f701cb11bc2ac40e1867e338405f805f184a03840e9835b1d063a04125850681c300c400e913b23ca08d4064ce8111ba39fa061c0a719c215940158455111a3a1c05f842d039d029e7f08018805700647f0802a80f300bc820402b803200b4729802b007701e46df402b99c2051c746802b1d0a0fa47a18766805700640168e53184a01e46df8139028e380c74681b301f20f7c09982cb1e963f0a00cc76b1d0a00ac00c80ab00763384387914b0ed63a14015803b19c21c3c701802d1ca600640db8e8f08aa3a1c44684ab07ea280201dc76b1d0a0074797401980561dac742801d00321c3c7978ce080331dac74280c30056380c6b4802d1ca600746128fd319c204e46df8033002a00ec0f48019031a1064744837b0fe500ee612802d1ca61dac74280c30056380c7e98ce1027236fc00a8497006600ec102811a8077030c0168e530056) (q (ReplayFast.packedGroup 6 0xf0a034c003017601a4043810316fe202407080ff03aa295a07fc7b30c3e03cc00181d5014a041c57840e180d201fe08181d5142101a608184c9000602ec30f80f300fe01a47df407f800602ec5bf88070eb620243d981030c3e03cc0708a5d156a049c0cb830703e601fc1128405161203fc238897281c3201c3d380f3020602ec30f800300d20384520864514b5038607980030c3e01a440487b3100e040c05d810701c22aca083ca61020e3c42070c0f30d16000c17f861f05be0384112875b020602ec55885d101fe049c703828f032e0ac41838251043a07cc2da873f048a17e43b28e1b12f614d418b4103800602ec30f80f314b2040c0528afc82071a8c05d800315fe148455884db22cd03fe17f82f505ee0c1c1468f9480d30bfc6428068817702ec07982ff0cca3e7c30f40bb92ea187c07983ad02b20e5c50881210d4618dc321868f100e20443ad87c906ea03fc0818a45113a227c58b8a7714f202ec97081c511fa0d142ba8349061214c422d8fce820718dc0528103121504864ba90650981040e11285f505fe2e3c12081030a7a09c4065807505362bec0b883070989041e0a884050c2d01f630f80f326f2037c405839700fa2a0c05283b716b501a61cd840b02ca01a43fc82f68203370c705813919e503b600587be816b10ac22e4085804a17d42ce822300ef17ac3e385ee80db2fbc357404b87da12fa023c9d3039a2542021cdfb0fde4cf424d400789fe0bca000cfa503ee01b400084c70082172c10281d3000e0a3c021804b137601dc083923b0eaa1d3c3ea8047145228dc35184711315011e03681f70002131c02085cb1f4a08144dd828f0b16011c2398a2a80ef24e4147896112ba258c2c58471080e17542cc825f0bf248c44b3404b936e1d3c4ea858b13a2011e35182ae808701b40fb8001098e010426181d323a646f409083990e3203b410c89d32466079a003c06d03ee000426380410986074c7d289e70086001c03b81be808721d40f340079f4a07dc00084c313ce074c26380410b96010c042400183a60004025800706e61522003c0070002012c03681210a5203fc0fb8fa5008e279c0e6847f02f627ba023c28f084648ec513874f08e21d6c3d380471f2a0a942958307202628d2000c04b0602001c0e98157000e07dc0b1800700da07dc7d281071b36049408085ed1b7a3f840e680010b6602d4250410182da001c083833f06a60d746ec8dc504960c543b2874b04e9012e003806d03a607dc7d2804b0202041c1004163824e041c6cd4101a45e04c439d862124d21272025c00703a607dc7d280ff203e0a8c080867b024e1734020927f039e32fc2d2804b10da0a3c211923b06d2274c3a781c50eb60ac40b68041000e07dc6ff8997038e3d3433a83ab04062bd412a8e0d06a2387a080cfa5138d001e0e9895103a604044af81f71f4a254c00380ff02422574238852d008d04860e9806d0cc61c648e9838b11d904060e9806d02022574196807708ea14544a889bb03c1040600380ff03a621247d2895303ee11c4023852b0a761f744b3400782da074c7d28953051e07dc03691bd12ba0484080800712be249c2e984a10cbe11e41f985ed06a60d640ef816b05e5001e093867b108e210c322816302de1ebc1bb86dd1f2a0ac412a80071fb6162c7fc412192a6049c4938d9a80db3e940b681f703a6067410580a3022a2304685879b0eb601b44a98127051e3e5417d8d9b060e0482036c1f71f4a074c0ce820b1182342c3d287590e4a028c08a923b05f6055c0368549138d01b60368fe1030207142f641579f4a04c439d81570c41082e051811512b21e844f083691b36071409881330c4200347fb419d83ee131c0ce4121a3d2048417942058cee19ec4f441cf839e2752100cd9b024e271a0fbc1f7238e273a0fbc1f70b9a28020fbcfa513c6171c50f895b020e48ec3aa87d50f8907ae91f8e9a82af04c40ab800d16cd0776083810b12f1076e568927f0941074e18186631f3e471c86f8f870209073e09383af098e12cc716901f1bcd05b62e681cf02da1a7432b867f0082074c26984c7093228320e9cdd124fe0aac3948e38839f22a47d289c7051e073c2c5838d02da25120e7c67f115227520b6c10b02da28342e6869d01fe195c7d281d282db1a7407f86571f4a05b424e85cd039d05b60ed816d0145076e0ee81db02161a7407f86571e6225642e991bd12be156445384c31dd9076e085869d01fe195c7d2834b0936284429987a10986076a0eec10b0d3a03fc32b8f31093628620edc4891dd9074e24e81cf925a0c4411c41c983d6076c0e981dd0d4607240e7820a83e31a1417e8671066617f49b581bd11721b120f5c1db039212d45d3838d039e12820edc1d303920ba435190250cda135450641d383a61a2c13b806f0ab6072497441d3896a474c8de86db01da059438c41c98392074c0ed806f0ab6407440487e30cd21a2c0b382ad1bda106c5f985c911f107260ed84b5039203ca0edc51b0552076c0ee8ded0d1e20243e884b5100e11cc3f184c912220a4420d825283bb13245ba41db8a360ba20e9c975096a074c8de91d301fe0e3431e870c83a71484264851b16e1058e187816f09f6058a0e8c1830229061608588de82eb05d40c287ea839f03fc1ba403b807612820e4c165037d028e08586ec810b) (ReplayFast.packedGroup 6 0x1bf2047c0070de5021e0038fce810b001c7e8408188a21b0404f40758a5e14ec56740738d361bfa032c6272559018e1888b0080c30004847405f89c2000202ec00125c5016e517805b022e1734516405b8006274402d868b05c2123a02dc0e901c500de9538114804f27a451d8a1f1462049c21285330c9220c200bc443133d001e003802710121a3c33688a3006e005c1c88007004e202402e4037804e20240039019006e009c40480bb11b100de00b8007004e20249bc81fb1115009e02d8027002e001c01b839100bb407402e868e806f005c02d8241171e017c013800701e6029403a80c90d2212d40748017010e0cfc052808504e20bf411280370bf209840dd865d011e1fc44618081121d016e02d889f00bf1e2c059405b80b6018202ec66d1251016e013800726f20684445402780ba0194003805f101603cc01383b71149009e17f801700b646e40b2840b0222043c3fc894b004d01760328087000e017c405878b002e0cfc02d806300ba0e3407982ff01be0edc213888b114a14842ca81650816343c455893b0ff204a40ec806f12d1019600b805f05fa17d442e405f900e3c64405878b010e001c059805f01e601f4461806526421ac42fc889f006f005c043833f0bea08942da80a5006d017e3c580b3002e017c4878391113d017e003878b0166005c02f92e90a52215c052889e80bf202c02f4065921e01bc02fc3b71201005e032807310121e2c00b80b31209005e0328007010e0cfc071806300ba1f443c58017071a037c2d184271116162428d8687088a24c200bc7b300be1e2c3e880cb00ca001c043833f01c6018c02e924111e21f141c9888b13421a1c00b886280bf019402f806308d611d40508930819701940038087067e038c49e82290196241434988090e3e1ecc8b0891d10c611d40914065800e01948b540cb8392001a032c7e51016019205dc0070cd202ea064c0070cde19b446340bb8d1e001a043c08710f102ce031805d22e5021e001800680e7001c032c1c90d2501860798007800e21b201bc9230b35001e17e91cb006e219400388e700ca24fc8b087230a46018c0308fe71292206c34f894f05c618e2032c8b700ca0e1c484406580ca24d4037894f0d3e00dc05d886480cb001c473803710ca017c02e851d01661eec39281cb02f900de03288b700be01740648165006e2f5c8e2403780ca001c06480a5129245ac3f3882f010e01bc4a782fd11ce016c03a8073006e14ac2a5854f1c5602bc46a821f16c90326032808700b6018c02e89350192146c3db878d0fce45ac4a48225010a032c03a842707260e5c47a890909be0c2a065c05d00c22f648e240c980ca02ce02f8063124211c4050c51b0a05021e032893f010e24d428b86a31e4a017c8198920810f019445b80a51292021c3b687e322d5021e032808711aa169c183800711ce3e8449f408780ca24fc45b852100ca018c03080871fce2522043c065000e239c0528935010e03a44a74087861a017c0318e9920362d4a03fc68107f1019617f807e800f0194003830300fd001e0328007010e0c0403f408780be017442688a313121d32003c00700ca0004270805f00ba215c0f78087118501966948065129245ac3f488b7014206544844065916e0194432805d00c20c044dd85f51212089405986af01e22f640b48cd9021a2faa059c86500be018c02e893522a61eec392874c81430194432805f00ba1c8c3a64065916e028400381e506060c8418f84a90bee0a1432980c910a601cc2c180650c69028600381e50d7222da003c0a1000e02cc49a80cb121203840e6822110c9038600380a1016624d4031827b1241032e08584cf1c4902ce06580e11a52000407380ff09c602ca07fc001131a13a2073c05f0f6a1eec3d587250822039c445810301fe018c238852d02de10ec0f788be8207000403184e311f607bc08340e78206172c073410782de230a073c0e71401040e1e280e701ff23ec8bc885a81cf0004031816f09d207bc8bc885081c3018c02f8001096a039a065c91501962404694898c8197147c68587a50eb207bc47188ca8167017c03191531e2223ea050c007127e07bc495807f060602cc28e886080ff34a486b400780fe001c0f78663014212044ba8d291ed602cc065886910b638d442840cb80be01740e6810902f21c843cf8e270592231a059c05f00ba23340bf886081430bec05080b3142102860f782fb0cc60284059cd2910b9028602e88c31a520b247b58856800f001c0708865060601fc02f8063020a059405987b90952247c3298c1903b21124050400781c221942058d2902ca0c0c02d805f00c601740309159131e194c60a8c1917ae112400388390196033431a40e1916e01fc4a7869f0176054c48440bb80be01743a3407f80fe02ec17d83230a122484070886502ca104c420919502be0bd436280050296179414140e180be0174694885d121204349a7874c817734a46c9407f80b6017c02e893f00fe2184455814f119a021e294817e80ff198c181883680d303cc30f807d0cca1764079807d00d201fc536839301be068454c407f80fa01a4290807f0786290a03fc00300fe181c08b8a55190e29d203fc52b01e601fc043859f14e9021e29083c280ff14841e1811680fb01fc114808700d2187c08b8a6700fa0b04591408792ea)))) (q (q (ReplayFast.packedGroup 6 0x2f140208ca517860f1c0368bca811b0124046808f012a43ac63040958092000c3548c810aee039a047c39300810236020839300d30104332839d00d2012433180dd00db15dc273406983ae0f5c1e88c5c8093023c024806d00e219941ce81fd18c1012603686630cca157403684630cc6199413b8c73014a319c21c804918b206bc0018c410496023405e83c50165012632680a500da117c2318465078a025404680390006012431386c3017231cc6208c6718ea10f405e824d00d2303c25581ad014243da034c651057247a4288806881731994331870b106613fc16c404980da02e4231804881730fc463040a587ce01b204ac06d00e201b433186650aba313a047c06d0cc619942ae408d80da198c33280710aba2f32038c6630cca09dc231816680db000c0478ae7007202e4038806d1882313c6378c73181e401c2178c59035e092c043406d8006023c5738039014a0f1405c86630cca13ac2b2858300da300c6008c0d18260b84217835308ba301c3c8824b011901b6331866509d6000c2e483c50d5218d439d9045208e0a840108943012a028c0f282e100da006204ac00317da05745f4408f800602941e280b900e2198c3328bbd17962f3c5da8bcd012a10bc1f48bc5007e13ac7358bbf0aca2edc803845d03522f043c8824b011d029603880030d5218d4331866501f6029402086630cca13b458940dd98ba317c1e78bc281ab000c61f8417187902fe22790e0817301c405c811d0cc6199405f80d501fe285a06ac0030d5218d42fc811d017e199400a86230d1a203c3ef80d5142628642c58c89095616ba06ac665002a047405f8623097502fe00186a90c6a17e430486110c26172430a85bb0082198c33280bf142e225451e844712ea149c4498964817f193432986650c3e0b4c18387f51432063c51f40b980061aa431a86630cca02e430486110b9201045118a0d144228941ca88588173198c03886651446283400a8623042902560018ae7018a2ef2038c4b50afe0126331866504ed00de5e18bc5012a2eea001c629006e198c2e78003006e193c32686630cca08c402485c500e2276414080a589da2f32038c0370cc6034402980111e9a18ec1454049806e18cc2df8903000600dc020866517962f141e3894c800718cc01b80711e86198c332823100920e744ec8003023501c601b80410cca18cc038839d095901c63198037008219941e78bf4809300dc332804900e2291c0fe8c5e80e300dc020866518c9012601b80410cc619941e783d507b201242768c66809300dc3318665194d00de01b8049014a0d7403840a581aa207c0f44049809200da036c3c507d20fec1fa85790172311c6268c4518a612ac05f836b1806029406e90468093038c02483c50cc60b84654862918ae01b462783e907f6311c62680bf0346006412e82311f1101b635586a90282051c601904500d9038e331866506ba0392024c6630cca44f447783ff1fc201241ae84cb189d012633182e1166900de3558665009200dc7f08356806f198c0718663006e03a600182e0806f00dc07440498092199408a86630316198c3328bb101a24b2c804833717f101f633182dd00e101260248665022a1aac33186a900fa2f9c036813d05ba0aec5f0407d8cc619940c540498092199408a8663020601f427582771846050c5fc41038c9a194c3318b0102aa0b8203ec6330b06198c0e080e905c2198c118863a806f2efc60f86ab0cca1aa403e8143037201b4075803681d3307c35586a9177e01f40a18fc700d903960f284cb18e1038e11889d880d3198c034831881431dfc050407d80fa300a061c66313b101c635586630cca1aa408a807081730fec1fa83e9188e31341b78c4480fb2efc09e8c1e80e3062c036405b8d4e1d643e5875d24760c3453f8137211900b6292818480530724038401581e600a400a807c80532154014801500060c1407281f08053041400ac0f3002a016c016880900520ce419d801516d6030a02dcb6b00de187c305916d0be61b0c2cd855305da1b640f1824f05fe07fa014c06f0fa21ac44a387cb0d4618fc93a805a802b040c2f980150c9a45dc0794015820617cc32a860b0bd203a4037864d0212118c4ca802907ea0d3485280150b0900a608180e9021201bc35883c500b617cc30586830caa17a445d84050d0a007c78981070cfa28e4071802905ba042c25e801909fa16ac2958dd5203e1b4a014c10301d2042423189950be6182c1e286830caa17a445d8685003e3c4c33e85d101c6193401482dd02163b6c6e5920f084235ca014c5650d623a5477d8f010862095c30187830f22117405f80b91a2600a46be41098cfa1a0c0838a3901c6056c08b41078cfa288a081c1030cfa1a1430f89ed01d219348e2867d0d0a187c03786831472162c588859301c619e43a78d3112c9040e33e86850c3e2762071c67d142e1a1400180e30d06193407981030bb2045c1928a7c820703a403786670d620f1402d868f10160eda074c0e90d0a01f2074c67d142e288c074867d0d0603fe51c858b02c103a633e827681cf03ec31a40e184ce473427a40df951605cc55340cb86721a14057888f0ef60a2a064c3bb18fe107c05dc3d1008100b6016868f0cda4074512402d8d2621540e44007800e00b2046c007011902ce0038fd4814b001c36540a1800e) (ReplayFast.packedGroup 6 0xa203bc459008100a601489d880e711d400b406fa372005a014c02b00510196287801680bb335400b402981e60bfc03b802880974b8400b400b9daa3b3c27c8e448007000c27280410016017402580730006138403284e521d24cc42a9855121ea012c2bc847c8097000c272805d00ca15e4005804109c200ac34d804b24fe135c4b582ff0181019600184e509c20e7400192ad00161394020869b01f61bfc786858280bb000c27284e10739002e032800380ba002c19d80030b82427c097400386663e44798800b062201bc33e80af0bda0df400192d6815f0ccc7c8800b0b9a02bc04c81e31f22404c00585c70c1615541ce40af86762ff443f400b8b9a002c79880010cfa0b5c19d83390b8e2dac40a80b10c66119c2ed80ae8017002c2e68f0c801719f42c38f3301a6002c3138f91255a22bc36440b183ea100c02040658aee0192052c05b1a29000e00181768143000c165409f80060a5a04ac003063900d60018034811b000c1a7400980060022041c00307d5020600191c480fb000c278407780063e7a038c0030d3101b6001917680d7000c0fc406980060d6a033c00321bd016e001906880a3000c330404f80061aba026cfc7025e11e424f40498dfe010201dc3bf00f20e0a01cc69f00b500de26c804080630e54020402b80060e9a00bc003074e274200ac3a1007500162548003802a000c06983ff00ae0052001c00500061aa431a40058d52000c35580170486030c002866301d1005e7f08014800b001400b80150cc619942008277189d005e313801701f6311a00bcc4d008232941e38c44800b189c00a80050802005c62385b90c0a43bc00880510b05005e00a8005080201046268665078e11046224005989a00542c38883189e15fc0678005186600ac00b8c468057005404183ed188a007e1e98040802f000c61b8c4d018a159421683cd08ba04ac3ca40158c9a005c00a801f0c4e1b1200fc08d002d00560248069002e118c232844300061aac33286a90386027c39980150476030a00bc0170092000c35486510c6a00ac28a801f0d82070c838401f803e00ac00186630d560d8c6258ca905c200e46268c371886307c2158006803f194400b802b0a2a012400186a90c6a1144034801f00da198c33281b71e7242b42bc86190d82100c4c986bd0b7a00c2015c04900061aa431a845100d2005c00f806d078a198c332806b005600dc30c86c10aae01bc05780b1009a1afc13b84eb18de2f346178c4118ce31645ef8c1b049210b40d38504809b000c03480370d5218d4024806b08a200ac2ab8619015e01bc03686630cca036c60b84eb080500de00186a90c6a01a400b85c901c203c2018c07d213e1892015c06b0092000c354863508a201a400b864f0c9a007c2e486530d56199401590990ab241c407080a903820c9c2f382d300ee01f499889768057012400186a90c6a005c32986ab0d820bca00bc049002e142c22481bd00d2000c3548245023e118c4ca9000802f00ac0188017003e01c200bc069002e01240de864d0886119423186270e061b142e14031871a005c10b80690b92012400186650d520fc431a85f908a200dc00180690056007c03683c5006230ec4998c288063000c03483f1132a174402481bd002e1aa431a800500562b9c03483c5009200c41b88433009a1b843b9909909e61022018c01f00d20f140018c3d126630aa015c017009206f403380690c9e19943548bc9005617a415984651796106420b8baf178600c439583f5074a161c07781870f7900ae10b80690b92012400186650d5200ac1c683f10c6a17e42288037a12a005433187fd147900ae034806d003e2f241e28bc3006e2f4431384171795005e355865300d2193c2e480490d5217bc00b804f05e1005e02481bd00ce01a400f83c50006198c354863508ca005c137802b0b620cac65d82d9186e24cc00c402b80d2000c354863508c6170c024401f8cca01a4040846312ea119402484430006193c35586630d5200ac04a801511e63c4c51c801f047629445408aa7096e0a3c1cb86a101bd0256040808d80d2118c02484430ca61aac132402b80d2020423184650092000c327864d0d561aa404685c9243e17ac11d80fd012a02a40e186c50055025606585c2805701a404084630092110c328820f004a4dbc015408d8c4e020603480490a56000c35586a90c6a17242fc921f0476198c332808080db01a4024852b00061aac33186650d5217241f386350bf201b490f823b0103276400a808c80db01b403483e9179a0f9c5e580030d56198c33280951772161c2b6808106c62f6c9c3408180d20fa41f380950b0e000c35486350102012204ac09500da32a41a98bbe812b01240db80030d5201a41f386350b921934329809505a60b4465e409580da000c355866306be32ea036c06907ce01b2046c5a113b501c603483c5000601c461c8933184d01c603483c501aa24cc6158417185901b603483e107d2172403686630cca22ec038827700062b9c03483c5009a1b9c3cb80710aca023404a80b518bd025620b8141181902360a08c0a80e33184637841718d901b602480030d520704036863505a202fa036c3e700d301c40368041011a0f5c034407180da0104046807100061aa431a808315bd02360208ca507262f0a036c08d179a01243328663012a)) (q (ReplayFast.packedGroup 6 0x39468240cf819e33fc0708ecc819f037405d8cfc802b036401280cf001e048c110801481b3036404d8025015e0ef406780b30246408c05880cd0c4e057c17f812501e2046409482b702c10466811809b004a02bc1de80cf0162189c091815f05fe026406680d90232044c0b04119819e026c01280af077a408c05886270166048c0af82ff024a03c4010800f023202641738163258e084c15d85ec82c7057c17f809b004a02bc1de90230162033c31380b30246049406680d900d605862a2814e82bf026c01280af077a408c03380b0824b026c04b8109021e158409485450c95036604d8025015e0ef406c81248247119c2c340298246036c072802882bb276c0758951192a271a067c02501363d3406b80cf024b236c05840b599b6049473c4039815e00ea000c001007100a605a8028817b000405e4123824600a203fc07f0051056e000910282b300045834045808a00a20aac00102e9029e00080a6829312e40144147841a00a20a2c001124505060008434827f00043c9413b8df600a209cc001085104de0008cce825b00042af412b9e6200a2094c0011385049e000900282231394014410f8d2e00a2084c68100510406271802881ff000419e40fd800207a207cc00103d903de34d802881e31a7401440eb80022722073c4e1005103160009136817f01cc08880f28123024405c80e704c6043c05f8f430a02042205fc029017e398c05c80e70122098c08780eb09c215e40e880f9018903ae00080bf1cc602e4073809104c6043c27481ed2572124c09c818301e2030a073c001005202fc73181b30122340c7359045025e373c010801b001a008c07b81471dd2039c270887b03d9039e05f8e63017202442748579002e03e47a18f63021102fe05c80911a0605240a188211dd2373c06380eb0092412c7a18e6b1f8e03e4055805d26623d32048c0911cc602fc774813f028a385c7fa8dce817f1004048927f00aa015c6e7800d012e04bc07e4091805202fc78680e709ca0242073c00100523c3458388bd11a206d42e5820c817f40c40968f0d1b9e385c09d84011dd102460148ee90b1e02446e7901f1c2e04fc0a08d032062398a048c145028e04ec7318d03025a385a047c029096a1a6c05a86f101ce3972041c0290b9a00b450c838713b500b6047802c80df2b4493f806e80d300043f581b70195018600082d6808f00ac4e6400580c200a2000c02900021a6c01480050002011c0419256808f00a42e6802902b201a40238005022a02bc00084b500e232640428dcb01fe034c0cd408580f237e46e480e31b9d01a60028069141901c656888d300ae01546e48dcf0136004402083bd1b9501a60348047071101a60598047000a02fc0148001096a0014051936080bf047c062404d873a07f476a4047805202e41818005000213a4048883a804f32640728dca800b00a4000869b004e055400292690052001401381550602435c11b8730800b001401480470c5a364a023c0470052009c00084e315a2171c7e1858d0166125c248815500be0cfc34a812b00e21cec2f1801904c6013405b92eb026e04044e989db11c214dc1248084809b18bc03440478052171c01380010d02138c24b849102aa017c0958711006a011c32e892d1525011e3cc8028804f00a400084e3024e00a4023806f0b8e000434d815509c6017c059866b004e01247a183c1077e02ac0118bb30251009e014805f0002138c0aa88b30052009c000869b008e18cc3ce804d1601009e01480010d36171c6fc80b30c660d9485c86eb004d011e059802902aa017c00080471e9e138c2e382a3077e1a6c7f98048808f00a400084e30b8e055415183bf086e1a6c0248159203e0844013c02900021a6c00c85c702aa017c25a86330c4e4c641b28307004e15a402385ab016905660f7802882af10fc00e411f823e002a0aac02900be0882013ca1f1462130c013408b996a33fc04584a7143d054e67d8ec9017603847628fc31d85047e30e80e7023d054601485c7078100e64f48a3b007227e20a7c029000207b42f8414b9a0a3b4c0738edc827b02a47d341398926060c07c8064826f03943678dca8257018c73582bd12a104a607c800b01c61872093c0010d363c3447782fb06cd049605d8e7282471bc466d80e919ad048607c861d01ca047e76f8e4709f23b6208ec11d19fa0394766411d8082038c67f411b81fe372208bcec301ce3b12088cd150931043e70b8ee9028204fc6818fff1cc500de01b89d2821b036c67f41099da2340c0738eda820f16044cb80ca805300ac01440138e82004a07cc0f91dc5030606080c4820b32d470c80bb1c25040e6848ed701ce3b8207fcc9901ce372a041c005010603fc4b540838606019c0418f8681ff017c0028028810712d404140fd9c2e04dc73140f99dd613e472540f380e6126a078c1b7225d01061e3804081df115c02040e9879a0102073c3cb008103961e7804081c70f5402040e187ae010206fc4d3008103761e4804081b70f6402040d5898e0102069c3af0081032e2798562802f144400b40c58a26005a061c515002d03060b28016817f045413540b3805600a401580af000617340598040817b01040f68ad101f229ea05cc02b0b9a00a205ace5f0d3639d2031c50100c502ce4e789d307b62752057c02b0b8e00a2001c02b0006) (q (ReplayFast.packedGroup 6 0x2c002800100120064013801500260a4c00884950066016c43580288013006401380050002025c008849b0cb600242f64005803200e2000c027000a45e4000800d002e18b4003401780160a4c00880a4801b0bfc005829300320044250819900b61ce2000c00505fe002c05981c5015e000418380c50056020c022898701d5001600582930022001421b800d015e056c07e813903662462006c00500160a4c0138019001a005c00f814d1cd63d6417c92c3006600bc05380070c4e053c06a89ce801b009c00c801b004a00d4096800c806b006c0128005086e004c014865b092a1234489802f003b002c3198293004e0064057802b0c4e18b401b814f003a081c044402980320b0a012c0b3003204fc083804300e60094061401b800a10dc0058293002202a419882d3015e083a002c0270032001400d81b11cd617b200dc00b000a0cc405482930022006c05781b302260b4a00dc0190942002c149800506624b0c63d802701922542002c019093611e4013812f0009004e05980270032006c049809d002604bc076800581fa17b2001c0030032025c04d8547019601cc0028498804f00640ed402580e6006424c837b017d008e057803b24fe00140034021890a120c0f5829e800301fc000401f8576000200ec2b70001006607b8000802f0ae400040118212002a007c0f900d204ea002c001021e125468a837f00a20a4c002400d805202d2005c0610001001e00080f7016100060598007000200340888149015e009c00c801d0016046c0248115241a4cc42bb862d0c4e11840278081020606244ed805f009a1b7c359801700222a24007401d801a00040888007029200641ce8001001a001c08880af004e0524024857d011e07f40a18cfc8017002c0064019800e00340008111015e0424149808c801b02bc006400f8142001a006c0b9001a2b24006800f0002009c280812717c62c02007c001001a37e401384e9001e39ac380805d023e10fc00c812f1f8e103200cc027000200346fc800f0e0239ac274805d023e025c234400f801e001c084829300f9003e0078007001a18b40008df9004e13a432d847708f201cc050866b041e081c00c8268801f001c00686270c5a00046fc802709d204240078021004a0a54549806b243e082424880730bae019c3358019028e0b940ab811e803339ac097811f01560072006c007004e00042748109003200340108025052a0efc5498049092200d200cc00109d2001c0138109015202b40ac813d078201242808491003239ac04a801f0be6183c13f80bc803300040318048801b001c084820f2636001c107800d014200042748027021239ac00c802301ea027c1df85f3235245e405e8048803339ac097904b015601741e0804910ee0482006c0070212003400c4027800e042402b80550132003c006820f00330a4c54940078172001c0008019026e47a4059901f217204cc0988097001a03d4961868900f6057200cc007015e006400380010c1a02448f488ff245e0474063873b0052007c2c1812c803f024408e8191002e1c1c0904019877e0f0401180ab0269001e00c80070166020c34f8081044225d43e5882b13a6271c075897d139d00660038001004e040407c80af007e12fc94e927f1206015c7e9805511a601bc05b8099012e026c0068091176644bc0598213057a0694094801912be007c01e80ef1cb20954043403f815e0004013800701f2040401f82a3092e0efc096808e807f001c07c8b00804f02e400384e90001001e057800101ce001c051800101ce001c08a811100e200040738007022a009c6e380030252056c58040278002039c00381150222000c01f804119320214001800101ce001c01f81150222010401380910afa2c02020c071000100fe3e081dd061a050200fcec300823b12003c0010222000c00388d31e1a4a747e9927f0b0606441da88d6800f001c005c00101ce04441ce40078002044400f80910092001c7a1803f0af20304000811100923d0c048800b19fa105c680400b800215e4048811101c6002c0aa88d6807f0bfc00185830096064c22681bd0195007e316806c8023045c67d40078002039c0889331000e047405783be800f00040888500800302e40038053000215ec257801111fe06aa000c05301e2195c0578729002204ac00f805901a6402401f839d0b02019c24d818d104e000202cc02b139d007e01589cf00a602bc3948edf1dba03c432b8011003e129429d8e1323d2005a029c0b9000e00ac008801f01d615fc2c3852b038a18c44e3403f819e052a00fc12b0105004608480f0800f00440039009012200fc074801f01e204240958ecd02a2051406e403f86220046003812b015e03c403c865702120244313862d0e52033c0cf8597073a2b2446d892d003203fc3f785c3026a21dc0a98065020a022c15380bb010601d476f4007815e04ac05c80f10212004475880770c4e03ec0488edd085a01e401f80411da63cbc1d481291cca001c7644011817218cc048807901a201640298ed30022010429f4077817201dc03c80910e52052c31680f1021204ac0cf8597073a2b2441f85b701fe15cc4f440778172402404886350bee01dc4e9407981b6036403c810d1db9036e070801f01b633f2070ced301c6341206ec0e91d9a113c2268ed515c2159c51a40d981d2) (ReplayFast.packedGroup 2 0xb9015e000c01680011425000e00080470216001405c80311d361f5c3d180030c92122a002c0b901bd000e018848b004248b2000c0b9003202cc00280010006035c01180f3001e078c11040038032009c0028001002a025c00480030016001c24c8221019a196c489801c8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34129 : (runProg 6 (evenMask 217) (s34129,get4 s34129 0) p34129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h18 h26 h28 h30 h38 h50 h64 h76 h84 h90 h93 h102 h107 h110 h114 h116 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R u18 Z864 18)
  have u17 := (R u50 (R u26 (R u18 Z873 18) 26) 50)
  have u20 := (R u50 (R u26 (R u18 Z879 18) 26) 50)
  have u22 := (R u50 (R u26 (R u18 Z882 18) 26) 50)
  have u2 := (R u50 (R u26 (R u18 Z884 18) 26) 50)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u50 (R u38 Z2789 38) 50) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34129 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u116 Z1864 116),Z6190,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2848 u56 56),Z7199,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1217 120),(R Z5275 u22 22),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2136,Z6719,Z2136,Z2136⟩,⟨(R u121 Z3048 121),(R Z7578 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4559,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u126 Z1541 126),(R Z5620 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2319,(R Z6842 u28 28),Z2319,Z2319⟩,⟨Z3425,Z7802,Z3425,Z3425⟩⟩,⟨⟨(R Z678 u30 30),Z4979,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1698 65),(R Z5810 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7018,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1054 93),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u38 Z1937 38),Z6322,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7265,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4218 u22 22) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R Z5303 u22 22),Z1341,Z1341⟩,⟨(R Z2188 u110 110),Z6742,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7646 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4615 u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u93 Z1582 93),Z5665,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6864,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3454⟩,⟨⟨(R u7 Z713 7),Z5013,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1761 u102 102) u114 114),Z5865,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u50 (R u18 Z2570 18) 50),Z7055,(R u50 (R u18 Z2570 18) 50),(R u50 (R u18 Z2570 18) 50)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3971,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u82 82),(R Z5209 u22 22),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u71 Z2010 71),Z6518,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2943 57),Z7303,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4330,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,Z5452,Z1381,Z1381⟩,⟨Z2248,Z6761,Z2248,Z2248⟩,⟨Z3257,Z7729,Z3257,Z3257⟩⟩,⟨⟨(R u12 Z555 12),Z4668,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1614,Z5698,Z1614,Z1614⟩,⟨Z2418,Z6890,Z2418,Z2418⟩,Z3524⟩,⟨⟨(R u71 Z749 71),Z5047,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1816 u107 107),Z5994,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2651,Z7114,Z2651,Z2651⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4095,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5243 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2064 120),Z6614,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7447 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4450,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5499,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2280,(R Z6808 u28 28),Z2280,Z2280⟩,⟨Z3351,(R Z7753 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4916 u20 20) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1655 u128 128),Z5772,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2452 u107 107),(R Z6936 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3579⟩,⟨⟨Z798,(R (R Z5092 u20 20) u84 84),Z798,Z798⟩,⟨(R u116 Z1847 116),Z6102,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2757,Z7151,Z2757,Z2757⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,(R (R Z5136 u20 20) u84 84),Z954,Z954⟩,⟨Z1897,Z6206,Z1897,Z1897⟩,⟨(R u120 Z2852 120),Z7234,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4170 u20 20) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u120 Z1228 120),(R (R Z5281 u22 22) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2159 u58 58),Z6726,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3069 u107 107),(R Z7591 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u12 Z453 12),Z4583,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1558,Z5625,Z1558,Z1558⟩,⟨Z2334,(R Z6847 u28 28),Z2334,Z2334⟩,⟨Z3433,Z7823,Z3433,Z3433⟩⟩,⟨⟨Z684,Z4984,Z684,Z684⟩,⟨(R u65 Z1704 65),Z5818,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z7037,Z2507,Z2507⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1064 93),(R (R Z5167 u20 20) u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1977,Z6422,Z1977,Z1977⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7271,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4226 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1359,(R Z5309 u22 22),Z1359,Z1359⟩,⟨Z2204,Z6747,Z2204,Z2204⟩,⟨(R u126 Z3204 126),Z7674,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z512,(R Z4619 u107 107),Z512,Z512⟩,⟨Z1586,Z5671,Z1586,Z1586⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6869,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3470⟩,⟨⟨(R u7 Z720 7),Z5020,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z5915 u28 28),Z1765,Z1765⟩,⟨Z2629,Z7059,Z2629,Z2629⟩,Z3718⟩⟩,⟨⟨⟨Z141,(R (R Z4052 u20 20) u84 84),Z141,Z141⟩,⟨(R u7 Z1135 7),(R Z5214 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z6543 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),(R Z7356 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4338,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1388,Z5469,Z1388,Z1388⟩,⟨(R u12 Z2252 12),Z6771,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7737 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z564 12),Z4715,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5754 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2427,Z6894,Z2427,Z2427⟩,Z3547⟩,⟨⟨(R u12 Z765 12),(R (R (R Z5060 u20 20) u22 22) u84 84),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1820,Z6006,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7129 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4119,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5249 u22 22) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2078 u102 102),Z6639,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3019 57),(R Z7452 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4466,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1484 93),(R Z5589 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6814,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3372,(R Z7759 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z644 93),(R Z4925 u22 22),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1659,Z5782,Z1659,Z1659⟩,⟨Z2461,(R Z6961 u28 28),Z2461,Z2461⟩,Z3613⟩,⟨⟨(R Z805 u76 76),(R (R Z5097 u20 20) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u116 Z1852 116),Z6118,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2766 u125 125),Z7155,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R (R Z5150 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1921 u102 102),Z6219,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2856 120),(R Z7249 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4176 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5287 u22 22),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2164,Z6733,Z2164,Z2164⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7596 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z484,(R Z4589 u107 107),Z484,Z484⟩,⟨Z1563,Z5634,Z1563,Z1563⟩,⟨(R (R Z2344 u110 110) u125 125),Z6853,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3441⟩,⟨⟨(R Z700 u110 110),(R Z4993 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u50 (R u38 Z1718 38) 50),Z5828,(R u50 (R u38 Z1718 38) 50),(R u50 (R u38 Z1718 38) 50)⟩,⟨(R u57 Z2518 57),(R Z7043 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z5173 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z6435,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2920 120),Z7279,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z334,(R Z4239 u22 22),Z334,Z334⟩,⟨(R Z1365 u28 28),(R Z5434 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2213,Z6752,Z2213,Z2213⟩,⟨Z3211,(R Z7693 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4635,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u93 Z1591 93),(R Z5676 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2406,Z6877,Z2406,Z2406⟩,Z3500⟩,⟨⟨(R u71 Z733 71),(R Z5027 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1779,Z5958,Z1779,Z1779⟩,⟨(R u116 Z2640 116),Z7065,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3733⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4063,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1143 7),(R Z5220 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z6555 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),Z7392,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4354,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,(R Z5476 u107 107),Z1392,Z1392⟩,⟨Z2256,Z6776,Z2256,Z2256⟩,⟨Z3321,(R Z7743 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z599,(R (R (R Z4904 u20 20) u22 22) u84 84),Z599,Z599⟩,⟨Z1637,(R Z5760 u107 107),Z1637,Z1637⟩,⟨Z2435,Z6898,Z2435,Z2435⟩,Z3564⟩,⟨⟨Z774,(R (R (R Z5065 u20 20) u22 22) u84 84),Z774,Z774⟩,⟨Z1827,Z6026,Z1827,Z1827⟩,⟨Z2719,(R Z7133 u28 28),Z2719,Z2719⟩,Z3776⟩⟩,⟨⟨⟨Z284,(R (R Z4130 u20 20) u84 84),Z284,Z284⟩,⟨Z1182,(R Z5254 u22 22),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6686,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),Z7465,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4499,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5609,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2294 u76 76),Z6825,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3380,(R Z7767 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z654,(R Z4932 u22 22),Z654,Z654⟩,⟨(R u1 Z1672 1),(R Z5789 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2477 u64 64),(R Z6993 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3619⟩,⟨⟨(R Z809 u76 76),(R (R Z5115 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u116 Z1856 116),(R Z6131 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2771 u125 125),Z7167,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1044 u17 17) u22 22) u29 29),(R (R Z5156 u20 20) u84 84),(R (R (R Z1044 u17 17) u22 22) u29 29),(R (R (R Z1044 u17 17) u22 22) u29 29)⟩,⟨(R u38 Z1928 38),Z6270,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 Z2860 120),(R Z7253 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4196 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5293 u22 22),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2183 u110 110),(R Z6738 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3107,Z7614,Z3107,Z3107⟩⟩,⟨⟨(R Z491 u90 90),(R Z4596 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1578,Z5649,Z1578,Z1578⟩,⟨(R u62 Z2354 62),Z6859,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3447⟩,⟨⟨(R Z704 u110 110),Z4998,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1740,Z5843,Z1740,Z1740⟩,⟨(R u121 Z2548 121),Z7048,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1123 u82 82),(R (R Z5185 u20 20) u84 84),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R u7 Z1995 7),Z6502,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z7289,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4248 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,(R Z5445 u107 107),Z1373,Z1373⟩,⟨Z2244,Z6757,Z2244,Z2244⟩,⟨(R Z3234 u64 64),Z7713,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z548 12),Z4654,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1597,Z5683,Z1597,Z1597⟩,⟨Z2412,Z6885,Z2412,Z2412⟩,Z3506⟩,⟨⟨(R u71 Z742 71),Z5037,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,Z5970,Z1791,Z1791⟩,⟨(R u116 Z2645 116),Z7075,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4086 u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z5238 u22 22) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u38 Z2041 38),Z6586,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z2957 121),(R Z7434 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4367,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5486,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u12 Z2260 12),Z6787,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3333,(R Z7748 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4911 u20 20) u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1644,Z5766,Z1644,Z1644⟩,⟨(R Z2448 u107 107),(R Z6922 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3570⟩,⟨⟨Z782,(R (R (R Z5071 u20 20) u22 22) u84 84),Z782,Z782⟩,⟨Z1836,Z6054,Z1836,Z1836⟩,⟨(R Z2744 u54 54),Z7141,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3783⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z4139 u20 20) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1206 u22 22) u56 56),(R Z5269 u22 22),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨(R u121 Z2119 121),Z6713,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z7479,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4554 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5615,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2310,Z6835,Z2310,Z2310⟩,⟨Z3386,Z7797,Z3386,Z3386⟩⟩,⟨⟨Z674,Z4956,Z674,Z674⟩,⟨(R u65 Z1689 65),(R Z5795 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,(R Z6997 u28 28),Z2487,Z2487⟩,Z3645⟩,⟨⟨(R u65 Z853 65),(R (R Z5122 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1860 116),Z6154,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2825,(R Z7192 u28 28),Z2825,Z2825⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3841,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5130 u20 20) u84 84),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1866,(R Z6194 u28 28),Z1866,Z1866⟩,⟨(R Z2849 u56 56),(R Z7217 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4158 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1222,(R Z5276 u22 22),Z1222,Z1222⟩,⟨Z2141,(R Z6721 u28 28),Z2141,Z2141⟩,⟨(R u121 Z3055 121),(R Z7588 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u26 Z446 26),Z4564,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u126 Z1542 126),(R Z5621 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2320,(R Z6843 u28 28),Z2320,Z2320⟩,⟨Z3427,Z7808,Z3427,Z3427⟩⟩,⟨⟨Z679,Z4981,Z679,Z679⟩,⟨(R u65 Z1700 65),(R Z5812 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z7023,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1056,Z1056⟩,⟨(R (R u38 Z1945 38) u54 54),Z6334,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u120 Z2907 120),Z7267,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4219 u22 22) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1352,(R Z5305 u22 22),Z1352,Z1352⟩,⟨Z2194,Z6743,Z2194,Z2194⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7648 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4616 u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u93 Z1583 93),Z5667,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u62 Z2364 62),Z6865,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3456⟩,⟨⟨(R u7 Z714 7),Z5014,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1762 u114 114),Z5868,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z7056,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4049 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u82 82),(R Z5210 u22 22),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R u71 Z2012 71),(R Z6534 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2944 57),(R Z7322 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4331,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,(R Z5464 u107 107),Z1384,Z1384⟩,⟨(R u12 Z2249 12),Z6763,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7733 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),Z4670,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5703,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2423,(R Z6891 u28 28),Z2423,Z2423⟩,Z3525⟩,⟨⟨(R u71 Z751 71),Z5052,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1817 u107 107),Z5998,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2656,(R Z7118 u28 28),Z2656,Z2656⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4107,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5245 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2073 120),Z6615,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7448 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4454,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u93 Z1475 93),Z5504,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2282,Z6810,Z2282,Z2282⟩,⟨Z3353,(R Z7754 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z632,(R (R Z4917 u20 20) u84 84),Z632,Z632⟩,⟨(R Z1656 u128 128),Z5773,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2453 u107 107),Z6937,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3608⟩,⟨⟨Z799,(R (R (R Z5093 u20 20) u84 84) u107 107),Z799,Z799⟩,⟨Z1848,Z6103,Z1848,Z1848⟩,⟨Z2758,Z7152,Z2758,Z2758⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R (R Z5137 u20 20) u84 84),Z958,Z958⟩,⟨Z1914,Z6210,Z1914,Z1914⟩,⟨(R u120 Z2853 120),(R Z7238 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4171 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1229 u84 84),(R (R Z5283 u22 22) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2160 u58 58),Z6727,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3071,(R Z7592 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4584,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1559,Z5627,Z1559,Z1559⟩,⟨Z2336,Z6849,Z2336,Z2336⟩,⟨Z3434,Z7824,Z3434,Z3434⟩⟩,⟨⟨Z689,Z4986,Z689,Z689⟩,⟨Z1706,Z5819,Z1706,Z1706⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7038,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1067 93),(R (R Z5168 u20 20) u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1981 7),Z6426,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2914 120),Z7273,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4227 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1361,(R Z5312 u22 22),Z1361,Z1361⟩,⟨Z2207,Z6748,Z2207,Z2207⟩,⟨(R u126 Z3206 126),Z7684,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z519,Z4623,Z519,Z519⟩,⟨Z1588,(R Z5672 u107 107),Z1588,Z1588⟩,⟨Z2401,Z6870,Z2401,Z2401⟩,Z3471⟩,⟨⟨(R u7 Z722 7),(R Z5022 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1770,Z5923,Z1770,Z1770⟩,⟨Z2632,Z7061,Z2632,Z2632⟩,Z3719⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4053 u22 22),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1137 7),(R Z5215 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z6546 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7357 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),Z4339,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,Z5471,Z1389,Z1389⟩,⟨Z2253,Z6772,Z2253,Z2253⟩,⟨Z3317,(R Z7740 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4716,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1633,(R Z5756 u107 107),Z1633,Z1633⟩,⟨Z2429,Z6895,Z2429,Z2429⟩,Z3548⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5061 u20 20) u22 22) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1822,Z6010,Z1822,Z1822⟩,⟨(R u116 Z2700 116),(R Z7130 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4122 u20 20) u22 22) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5250 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6642,Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z7461,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4474,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1485 93),Z5594,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6815,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3373,(R Z7760 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z647,(R Z4927 u22 22),Z647,Z647⟩,⟨(R u1 Z1663 1),Z5784,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2463,(R Z6982 u28 28),Z2463,Z2463⟩,Z3614⟩,⟨⟨(R Z806 u76 76),(R (R Z5098 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1853,Z6122,Z1853,Z1853⟩,⟨(R Z2767 u125 125),Z7158,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u84 84),(R (R Z5152 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1922 u102 102),Z6222,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2857 120),(R Z7250 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4182 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5288 u22 22),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2166,Z6735,Z2166,Z2166⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7602,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4590 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1571,Z5636,Z1571,Z1571⟩,⟨(R (R Z2345 u110 110) u125 125),Z6856,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3443⟩,⟨⟨(R Z701 u110 110),Z4994,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u50 (R u38 Z1724 38) 50),Z5833,(R u50 (R u38 Z1724 38) 50),(R u50 (R u38 Z1724 38) 50)⟩,⟨(R u57 Z2524 57),Z7045,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1106,(R (R Z5176 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u7 Z1990 7),(R Z6454 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7283,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4240 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,Z5435,Z1369,Z1369⟩,⟨Z2214,Z6753,Z2214,Z2214⟩,⟨Z3231,(R Z7694 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4642,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u93 Z1592 93),(R Z5678 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2407,Z6878,Z2407,Z2407⟩,Z3501⟩,⟨⟨(R u71 Z736 71),(R Z5028 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1787,Z5959,Z1787,Z1787⟩,⟨(R u116 Z2642 116),(R Z7072 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3735⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4073,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5221 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,(R Z6558 u28 28),Z2024,Z2024⟩,⟨(R u121 Z2953 121),(R Z7413 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4362,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1393,(R Z5477 u107 107),Z1393,Z1393⟩,⟨(R u12 Z2257 12),(R Z6783 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3323,(R Z7744 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4906 u20 20) u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1638,Z5761,Z1638,Z1638⟩,⟨Z2437,Z6900,Z2437,Z2437⟩,Z3566⟩,⟨⟨(R u12 Z776 12),(R (R (R Z5066 u20 20) u22 22) u84 84),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1829,Z6030,Z1829,Z1829⟩,⟨Z2735,(R Z7134 u28 28),Z2735,Z2735⟩,Z3778⟩⟩,⟨⟨⟨Z287,(R (R Z4131 u20 20) u84 84),Z287,Z287⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5256 u22 22),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2105,Z6690,Z2105,Z2105⟩,⟨(R u57 Z3030 57),Z7469,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4506,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5610,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2295,(R Z6829 u28 28),Z2295,Z2295⟩,⟨Z3382,Z7778,Z3382,Z3382⟩⟩,⟨⟨Z657,(R Z4933 u22 22),Z657,Z657⟩,⟨(R u1 Z1674 1),(R Z5791 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2479 u64 64),(R Z6994 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3620⟩,⟨⟨(R Z810 u76 76),(R (R Z5117 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1857,Z6134,Z1857,Z1857⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7169,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z5157 u20 20) u84 84) u107 107),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u38 Z1929 38),Z6278,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2865,(R Z7254 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z322 71),(R Z4208 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5294 u22 22),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2185 u110 110),Z6739,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u116 Z3117 116),Z7623,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4602 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1579 u29 29),Z5652,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6860,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3449⟩,⟨⟨Z705,Z5000,Z705,Z705⟩,⟨Z1753,Z5848,Z1753,Z1753⟩,⟨(R u121 Z2550 121),Z7049,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3935,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u82 82),(R (R Z5186 u20 20) u84 84),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R u7 Z1996 7),Z6506,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),(R Z7297 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4318,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1375,Z5446,Z1375,Z1375⟩,⟨Z2245,Z6758,Z2245,Z2245⟩,⟨Z3254,Z7714,Z3254,Z3254⟩⟩,⟨⟨(R u12 Z550 12),Z4658,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1598,Z5685,Z1598,Z1598⟩,⟨Z2413,Z6886,Z2413,Z2413⟩,Z3519⟩,⟨⟨(R u71 Z745 71),Z5038,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1813 u107 107),Z5978,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 Z2646 116),Z7077,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3741⟩⟩,⟨⟨⟨Z194,(R Z4087 u107 107),Z194,Z194⟩,⟨(R u71 Z1158 71),(R Z5239 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u38 Z2045 38),Z6587,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u121 Z2961 121),Z7440,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z386,Z4422,Z386,Z386⟩,⟨(R (R Z1443 u76 76) u90 90),Z5489,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u12 Z2261 12),Z6788,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3337,(R Z7749 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z626,(R (R (R Z4912 u20 20) u84 84) u107 107),Z626,Z626⟩,⟨Z1646,Z5767,Z1646,Z1646⟩,⟨(R Z2449 u107 107),Z6923,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3572⟩,⟨⟨Z787,(R (R (R Z5072 u20 20) u22 22) u84 84),Z787,Z787⟩,⟨(R Z1839 u52 52),(R Z6062 u28 28),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2745,Z7145,Z2745,Z2745⟩,Z3784⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z4142 u20 20) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5270 u22 22),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2126 121),Z6714,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z7483,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4555 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5616,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2313,(R Z6839 u28 28),Z2313,Z2313⟩,⟨Z3388,Z7798,Z3388,Z3388⟩⟩,⟨⟨(R Z675 u30 30),(R Z4957 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1692 65),(R Z5798 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,(R Z7000 u28 28),Z2489,Z2489⟩,Z3647⟩,⟨⟨(R u65 Z854 65),(R (R Z5123 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1861 116),Z6155,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2836,Z7194,Z2836,Z2836⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),(R (R Z5131 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1871,(R Z6195 u28 28),Z1871,Z1871⟩,⟨(R Z2850 u56 56),Z7219,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4160 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1223 120),(R (R Z5277 u22 22) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2143,Z6723,Z2143,Z2143⟩,⟨(R u121 Z3057 121),(R Z7589 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u26 Z450 26),Z4575,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u126 Z1546 126),(R Z5623 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2321,(R Z6844 u28 28),Z2321,Z2321⟩,⟨Z3428,Z7809,Z3428,Z3428⟩⟩,⟨⟨Z680,(R Z4982 u107 107),Z680,Z680⟩,⟨(R u65 Z1701 65),(R Z5813 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u128 128),Z7027,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1058 93),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R u38 Z1948 38) u54 54),(R Z6410 u28 28),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u120 Z2908 120),Z7268,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4223 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1355,(R Z5306 u22 22),Z1355,Z1355⟩,⟨Z2196,Z6744,Z2196,Z2196⟩,⟨(R u62 Z3182 62),Z7660,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4617 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1584,Z5668,Z1584,Z1584⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6866,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3458⟩,⟨⟨(R u7 Z716 7),Z5017,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5871,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2613,Z7057,Z2613,Z2613⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4050 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R Z5212 u22 22),Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R Z6538 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),(R Z7354 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4334 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,Z5466,Z1386,Z1386⟩,⟨Z2250,Z6764,Z2250,Z2250⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7734 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z559 12),Z4706,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5704,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2425,Z6892,Z2425,Z2425⟩,Z3545⟩,⟨⟨Z758,Z5053,Z758,Z758⟩,⟨Z1818,Z6002,Z1818,Z1818⟩,⟨Z2665,Z7124,Z2665,Z2665⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4115,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5246 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2075 120),Z6634,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7449 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4462,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1476 93),Z5505,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2285,Z6811,Z2285,Z2285⟩,⟨Z3357,(R Z7755 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4919 u20 20) u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1657 u128 128),Z5779,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2454,Z6939,Z2454,Z2454⟩,Z3610⟩,⟨⟨Z800,(R (R Z5094 u20 20) u84 84),Z800,Z800⟩,⟨Z1849,Z6107,Z1849,Z1849⟩,⟨Z2761,Z7153,Z2761,Z2761⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5148 u20 20) u84 84) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1919 u102 102),Z6214,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2854 120),Z7244,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4172 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R (R Z5284 u22 22) u107 107),Z1235,Z1235⟩,⟨(R Z2161 u58 58),Z6731,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7593 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),Z4586,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1560,Z5628,Z1560,Z1560⟩,⟨Z2339,Z6851,Z2339,Z2339⟩,⟨Z3437,Z7826,Z3437,Z3437⟩⟩,⟨⟨Z690,Z4987,Z690,Z690⟩,⟨Z1712,Z5821,Z1712,Z1712⟩,⟨(R u57 (R u50 Z2512 50) 57),Z7041,(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,(R (R Z5170 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u7 Z1984 7),Z6430,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7274,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4228 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),Z5431,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2210,Z6749,Z2210,Z2210⟩,⟨(R u126 Z3208 126),(R Z7691 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4630,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1589,(R Z5673 u107 107),Z1589,Z1589⟩,⟨Z2402,Z6874,Z2402,Z2402⟩,Z3475⟩,⟨⟨(R u7 Z723 7),(R Z5024 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1771,Z5939,Z1771,Z1771⟩,⟨Z2633,Z7063,Z2633,Z2633⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),(R Z4055 u22 22),(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,⟨(R u7 Z1139 7),(R Z5217 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z6550 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),(R Z7358 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4343,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,(R Z5473 u107 107),Z1390,Z1390⟩,⟨Z2254,Z6774,Z2254,Z2254⟩,⟨Z3318,(R Z7741 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4730,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1634,(R Z5757 u107 107),Z1634,Z1634⟩,⟨Z2430,Z6896,Z2430,Z2430⟩,Z3550⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5063 u20 20) u22 22) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1823,Z6014,Z1823,Z1823⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7131 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3764⟩⟩,⟨⟨⟨Z247,(R (R (R Z4123 u20 20) u22 22) u84 84),Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z5251 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z6658,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z7463,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4478 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1487 93),Z5596,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6821,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3375,(R Z7763 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z652,(R Z4929 u22 22),Z652,Z652⟩,⟨(R u1 Z1666 1),Z5785,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,Z6983,Z2472,Z2472⟩,Z3615⟩,⟨⟨(R Z807 u76 76),(R (R Z5100 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u116 Z1854 116),Z6126,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2769 u125 125),Z7159,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R Z5153 u20 20) u84 84),Z969,Z969⟩,⟨Z1923,Z6246,Z1923,Z1923⟩,⟨(R u120 Z2858 120),(R Z7251 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4184 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z5290 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z6736,Z2171,Z2171⟩,⟨(R u116 Z3105 116),Z7605,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4591 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1574 u29 29),Z5643,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6857,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3445⟩,⟨⟨(R Z702 u110 110),Z4995,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u50 Z1726 50),Z5834,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u121 Z2544 121),Z7046,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3694⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3899,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1112,(R (R Z5177 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u7 Z1992 7),Z6479,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7284,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4246 u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,Z5436,Z1370,Z1370⟩,⟨Z2242,(R Z6754 u28 28),Z2242,Z2242⟩,⟨(R Z3232 u64 64),(R Z7696 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4643,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1594 93),Z5680,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2408,Z6880,Z2408,Z2408⟩,Z3503⟩,⟨⟨(R u71 Z739 71),Z5032,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,Z5962,Z1788,Z1788⟩,⟨(R u116 Z2643 116),Z7073,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4082,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5235 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z6559 u28 28),Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z7419,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4363,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1427,(R Z5479 u107 107),Z1427,Z1427⟩,⟨(R u12 Z2258 12),Z6785,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3325,(R Z7745 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z621,(R (R Z4908 u20 20) u84 84),Z621,Z621⟩,⟨Z1640,Z5763,Z1640,Z1640⟩,⟨Z2441,(R Z6907 u28 28),Z2441,Z2441⟩,Z3568⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5068 u20 20) u22 22) u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1831,Z6031,Z1831,Z1831⟩,⟨(R Z2740 u54 54),(R Z7136 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3780⟩⟩,⟨⟨⟨Z290,(R (R Z4132 u20 20) u84 84),Z290,Z290⟩,⟨(R (R (R Z1204 u20 20) u22 22) u56 56),(R Z5257 u22 22),(R (R (R Z1204 u20 20) u22 22) u56 56),(R (R (R Z1204 u20 20) u22 22) u56 56)⟩,⟨(R u121 Z2115 121),Z6698,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),Z7470,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4507,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5612,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2300,Z6832,Z2300,Z2300⟩,⟨Z3384,Z7779,Z3384,Z3384⟩⟩,⟨⟨Z663,(R Z4935 u22 22),Z663,Z663⟩,⟨(R u1 Z1675 1),(R Z5792 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2480 u64 64),(R Z6995 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3642⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1858 116),Z6138,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u126 Z2807 126),(R Z7178 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1049 u17 17) u29 29),(R (R (R Z5158 u20 20) u84 84) u107 107),(R (R Z1049 u17 17) u29 29),(R (R Z1049 u17 17) u29 29)⟩,⟨(R u38 Z1931 38),Z6279,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2866,(R Z7256 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z324 71),(R Z4213 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5296 u22 22),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2186,Z6740,Z2186,Z2186⟩,⟨(R Z3120 u128 128),Z7627,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z493,(R Z4607 u107 107),Z493,Z493⟩,⟨(R u93 Z1580 93),(R Z5663 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 Z2358 62),Z6862,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3451⟩,⟨⟨(R u7 Z707 7),Z5001,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1759 u102 102) u114 114),Z5849,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u121 Z2551 121),Z7050,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3939 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1125 u82 82),(R (R Z5188 u20 20) u84 84),(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R u7 Z1997 7),Z6510,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z7298,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4322,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1376,Z5447,Z1376,Z1376⟩,⟨(R u12 Z2246 12),Z6759,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3255,Z7719,Z3255,Z3255⟩⟩,⟨⟨(R u12 Z551 12),Z4659,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1604,Z5689,Z1604,Z1604⟩,⟨Z2415,Z6888,Z2415,Z2415⟩,Z3521⟩,⟨⟨(R u71 Z746 71),Z5040,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1814,Z5986,Z1814,Z1814⟩,⟨(R u116 Z2647 116),Z7078,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4088 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5240 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2055 u56 56),Z6602,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2962 121),(R Z7445 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4434 u107 107),Z387,Z387⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5490,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2262 12),Z6789,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3339,(R Z7750 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4913 u20 20) u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1649,Z5769,Z1649,Z1649⟩,⟨(R Z2450 u107 107),Z6925,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3574⟩,⟨⟨Z788,(R (R Z5089 u20 20) u84 84),Z788,Z788⟩,⟨(R Z1844 u52 52),Z6082,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2749,Z7147,Z2749,Z2749⟩,Z3787⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z4143 u20 20) u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),(R Z5272 u22 22),(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨(R u121 Z2128 121),Z6715,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),Z7485,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z436,(R Z4556 u107 107),Z436,Z436⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5617 u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2316,(R Z6840 u28 28),Z2316,Z2316⟩,⟨Z3390,Z7799,Z3390,Z3390⟩⟩,⟨⟨(R Z676 u30 30),Z4961,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1694 65),(R Z5800 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,Z7009,Z2498,Z2498⟩,Z3649⟩,⟨⟨(R u65 Z856 65),(R (R Z5126 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1862,Z6158,Z1862,Z1862⟩,⟨Z2839,Z7195,Z2839,Z2839⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u17 17),Z3858,(R (R (R u1 Z18 1) u2 2) u17 17),(R (R (R u1 Z18 1) u2 2) u17 17)⟩,⟨(R Z943 u17 17),(R (R Z5134 u20 20) u84 84),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u38 Z1879 38),Z6198,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2851,(R Z7228 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4162 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u120 Z1224 120),(R (R Z5278 u22 22) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2157 u58 58),Z6724,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3059 121),(R Z7590 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4582,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1553,(R Z5624 u107 107),Z1553,Z1553⟩,⟨Z2332,(R Z6845 u28 28),Z2332,Z2332⟩,⟨Z3430,Z7818,Z3430,Z3430⟩⟩,⟨⟨Z683,Z4983,Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z5816 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7033,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1060 93),(R (R Z5165 u20 20) u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R u38 Z1949 38) u54 54),Z6418,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7269,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4225 u22 22),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R Z5308 u22 22),Z1358,Z1358⟩,⟨Z2198,Z6745,Z2198,Z2198⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),Z7668,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4618 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1585,Z5670,Z1585,Z1585⟩,⟨(R u62 Z2367 62),Z6868,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3469⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1764 u102 102) u114 114),Z5883,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2626,(R Z7058 u28 28),Z2626,Z2626⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4051 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5213 u22 22) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z6542 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),(R Z7355 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4335 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1387,Z5468,Z1387,Z1387⟩,⟨(R u12 Z2251 12),(R Z6769 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7735 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z561 12),Z4714,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5753 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2426,Z6893,Z2426,Z2426⟩,Z3546⟩,⟨⟨(R u12 Z759 12),(R (R (R Z5058 u20 20) u22 22) u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1819,Z6003,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7128 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4118,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5248 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2076 120),Z6638,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3018,(R Z7450 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z401 1),Z4463,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u93 Z1481 93),Z5588,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2289 u107 107),Z6813,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3359,(R Z7758 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4920 u20 20) u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1658 u128 128),Z5781,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2459,Z6942,Z2459,Z2459⟩,Z3611⟩,⟨⟨Z804,(R (R Z5095 u20 20) u84 84),Z804,Z804⟩,⟨(R u116 Z1850 116),Z6110,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2764,Z7154,Z2764,Z2764⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R (R Z5149 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1920 u102 102),Z6218,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2855 120),(R Z7248 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4174 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5285 u22 22),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2162 u58 58),Z6732,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7594 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z473,Z4587,Z473,Z473⟩,⟨Z1562,Z5631,Z1562,Z1562⟩,⟨(R (R Z2342 u110 110) u125 125),Z6852,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3439,Z7827,Z3439,Z3439⟩⟩,⟨⟨Z692,Z4992,Z692,Z692⟩,⟨(R u50 Z1715 50),Z5822,(R u50 Z1715 50),(R u50 Z1715 50)⟩,⟨(R u57 (R u50 Z2515 50) 57),Z7042,(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1104,(R (R Z5171 u20 20) u84 84),Z1104,Z1104⟩,⟨(R u7 Z1986 7),Z6434,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7275,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4237 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),Z5433,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2212,Z6751,Z2212,Z2212⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7692 u28 28),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4634,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1590 93),(R Z5675 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2404,Z6875,Z2404,Z2404⟩,Z3498⟩,⟨⟨(R u7 Z725 7),(R Z5025 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,Z5954,Z1773,Z1773⟩,⟨(R Z2634 u52 52),Z7064,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4062,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5218 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z6554 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),(R Z7359 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4350,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1391,(R Z5474 u107 107),Z1391,Z1391⟩,⟨(R u12 Z2255 12),Z6775,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3319,(R Z7742 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4731,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1635,(R Z5759 u107 107),Z1635,Z1635⟩,⟨Z2431,Z6897,Z2431,Z2431⟩,Z3563⟩,⟨⟨Z773,(R (R (R (R Z5064 u20 20) u22 22) u84 84) u107 107),Z773,Z773⟩,⟨Z1825,Z6018,Z1825,Z1825⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R Z7132 u28 28),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u22 22),(R (R (R Z4124 u20 20) u22 22) u84 84),(R (R Z268 u2 2) u22 22),(R (R Z268 u2 2) u22 22)⟩,⟨Z1177,(R Z5253 u22 22),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z6674,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z7464,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4486,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1490 93),(R Z5608 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6822,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3378,(R Z7765 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z653,(R Z4930 u22 22),Z653,Z653⟩,⟨(R u1 Z1668 1),Z5788,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2475 u64 64),(R Z6992 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3616⟩,⟨⟨Z808,(R (R Z5101 u20 20) u84 84),Z808,Z808⟩,⟨Z1855,(R Z6130 u28 28),Z1855,Z1855⟩,⟨(R Z2770 u125 125),Z7163,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z5155 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u38 Z1925 38),(R Z6254 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 Z2859 120),(R Z7252 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4186 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5291 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z6737,Z2177,Z2177⟩,⟨(R u116 Z3106 116),Z7613,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4594 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1577 u29 29),Z5648,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u62 Z2351 62),Z6858,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3446⟩,⟨⟨(R Z703 u110 110),Z4997,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u50 (R u38 Z1729 38) 50),Z5837,(R u50 (R u38 Z1729 38) 50),(R u50 (R u38 Z1729 38) 50)⟩,⟨(R u121 Z2547 121),Z7047,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩⟩,⟨⟨⟨Z88,(R (R Z3903 u20 20) u84 84),Z88,Z88⟩,⟨Z1118,(R (R Z5183 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R Z6494 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),Z7287,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4247 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,Z5439,Z1372,Z1372⟩,⟨Z2243,Z6756,Z2243,Z2243⟩,⟨(R Z3233 u64 64),Z7705,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4646,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u93 Z1595 93),Z5682,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2411,Z6884,Z2411,Z2411⟩,Z3505⟩,⟨⟨(R u71 Z740 71),Z5034,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1790,Z5966,Z1790,Z1790⟩,⟨(R u116 Z2644 116),Z7074,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4083,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5237 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2035,(R Z6566 u28 28),Z2035,Z2035⟩,⟨(R u121 Z2956 121),Z7420,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4366,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5481,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2259,Z6786,Z2259,Z2259⟩,⟨Z3326,(R Z7747 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z623 u29 29),(R (R Z4909 u20 20) u84 84),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1643,Z5764,Z1643,Z1643⟩,⟨Z2443,Z6909,Z2443,Z2443⟩,Z3569⟩,⟨⟨Z778,(R (R (R Z5069 u20 20) u22 22) u84 84),Z778,Z778⟩,⟨Z1833,Z6038,Z1833,Z1833⟩,⟨(R Z2741 u54 54),Z7137,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3782⟩⟩,⟨⟨⟨Z294,(R (R Z4138 u20 20) u84 84),Z294,Z294⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R Z5268 u22 22) u107 107),(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R u121 Z2117 121),Z6699,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z7471,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4510,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5613,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2304,Z6834,Z2304,Z2304⟩,⟨Z3385,Z7795,Z3385,Z3385⟩⟩,⟨⟨Z667,(R Z4936 u22 22),Z667,Z667⟩,⟨(R u1 Z1678 1),(R Z5794 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2485,(R Z6996 u28 28),Z2485,Z2485⟩,Z3644⟩,⟨⟨(R u65 Z851 65),(R (R Z5120 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1859,Z6142,Z1859,Z1859⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7184,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1051 93),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u38 Z1933 38),(R Z6310 u28 28),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2877,Z7261,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z325 71),(R Z4215 u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5297 u22 22),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2187 u110 110),Z6741,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7639,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4614 u107 107),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u93 Z1581 93),Z5664,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 Z2360 62),Z6863,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3452⟩,⟨⟨(R u7 Z710 7),(R Z5012 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u102 102),Z5852,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2556 u114 114),Z7052,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,(R (R Z5189 u20 20) u84 84),Z1126,Z1126⟩,⟨(R u71 Z2007 71),Z6514,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2942 57),Z7300,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4323,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,Z5450,Z1379,Z1379⟩,⟨Z2247,Z6760,Z2247,Z2247⟩,⟨Z3256,Z7723,Z3256,Z3256⟩⟩,⟨⟨(R u12 Z553 12),Z4667,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1606,Z5691,Z1606,Z1606⟩,⟨Z2417,Z6889,Z2417,Z2417⟩,Z3522⟩,⟨⟨(R u71 Z748 71),Z5041,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1815 u107 107),(R Z5990 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 Z2649 116),(R Z7097 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4090,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5242 u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2062 120),Z6610,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2963 121),(R Z7446 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4438,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5492,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2279,Z6790,Z2279,Z2279⟩,⟨Z3341,(R Z7751 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z629,(R (R Z4914 u20 20) u84 84),Z629,Z629⟩,⟨(R Z1654 u128 128),Z5770,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2451,Z6928,Z2451,Z2451⟩,Z3575⟩,⟨⟨Z794,(R (R Z5090 u20 20) u84 84),Z794,Z794⟩,⟨Z1846,Z6086,Z1846,Z1846⟩,⟨Z2755,Z7149,Z2755,Z2755⟩,Z3789⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z4150 u20 20) u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u120 Z1212 120),(R Z5273 u22 22),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2131 u107 107),Z6716,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3046 121),(R Z7568 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,Z4558,Z440,Z440⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5618 u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2318,(R Z6841 u28 28),Z2318,Z2318⟩,⟨Z3424,Z7800,Z3424,Z3424⟩⟩,⟨⟨(R Z677 u30 30),Z4962,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1695 65),(R Z5807 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7017,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3651⟩,⟨⟨(R Z859 u82 82),(R (R Z5128 u20 20) u84 84),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u116 Z1863 116),Z6174,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2840,Z7198,Z2840,Z2840⟩,Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34129 ok34129)
