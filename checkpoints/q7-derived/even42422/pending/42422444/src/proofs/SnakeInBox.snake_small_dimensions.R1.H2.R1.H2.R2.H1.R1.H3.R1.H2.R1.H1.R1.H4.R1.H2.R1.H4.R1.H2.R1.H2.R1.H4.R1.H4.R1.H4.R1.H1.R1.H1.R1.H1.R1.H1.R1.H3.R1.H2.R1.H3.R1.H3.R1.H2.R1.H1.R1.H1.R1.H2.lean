import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s25350 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109957203165224) (lf 90117) (lf 90117)) (node (lf 59926672416811) (lf 1117018059967332438) (lf 59926672416811) (lf 59926672416811)) (node (lf 53332287348821) (lf 101166076723208) (lf 53332287348821) (lf 53332287348821)) (lf 3211569)) (node (node (lf 774704907479523466) (lf 94566456573996) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 34638307680295) (lf 1130522262853320712) (lf 34638307680295) (lf 34638307680295)) (node (lf 15504007335) (lf 999903580813508628) (lf 15504007335) (lf 15504007335)) (lf 3457383)) (node (node (lf 10256777031044682629126) (lf 105559156588602) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115624272048) (lf 1103500666028621846) (lf 106115624272048) (lf 106115624272048)) (node (lf 13651140118577370775602) (lf 909831590682116158) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 105557411708939)) (node (node (lf 12819095703) (lf 9150620994035402981440) (lf 12819095703) (lf 12819095703)) (node (lf 113263322349706) (lf 1103500667102363686) (lf 113263322349706) (lf 113263322349706)) (lf 3187075) (lf 85767947239452))) (node (node (node (lf 1597579) (lf 7114244136) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 126452293746778) (lf 1433647) (lf 1433647)) (node (lf 16711950553) (lf 6124985642184786214924) (lf 16711950553) (lf 16711950553)) (lf 3473723)) (node (node (lf 1433739) (lf 8412580088802280210486) (lf 1433739) (lf 1433739)) (node (lf 135802102669463) (lf 1130496974353940492) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354878750920) (lf 972867689800990746) (lf 136354878750920) (lf 136354878750920)) (lf 3252619)) (node (node (lf 118757323341960) (lf 7114244154) (lf 118757323341960) (lf 118757323341960)) (node (lf 55531042054213) (lf 138003608715290) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224480056518695862450) (lf 999917878491414608) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 105562445267008)) (node (node (lf 12013838499) (lf 109958277054536) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 1130517867491098672) (lf 7449731147) (lf 7449731147)) (lf 3293449) (lf 1008892084881113116))) (node (node (node (lf 11074117765) (lf 8486322023603420708908) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 1117019159479009382) (lf 12819226795) (lf 12819226795)) (node (lf 14966964382) (lf 7231817308207136849932) (lf 14966964382) (lf 14966964382)) (lf 3211601)) (node (node (lf 5436219409) (lf 8486457137089800208438) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909034) (lf 1130488178797658132) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7315742765) (lf 882798996459388970) (lf 7315742765) (lf 7315742765)) (lf 3539325)) (node (node (lf 86871888846986) (lf 1117019159478976570) (lf 86871888846986) (lf 86871888846986)) (node (lf 1646665) (lf 138003205521440) (lf 1646665) (lf 1646665)) (lf 16712130743) (lf 126450683035659)) (node (node (lf 56628540153895) (lf 116555346788436) (lf 56628540153895) (lf 56628540153895)) (node (lf 15101206735) (lf 1130517868430622782) (lf 15101206735) (lf 15101206735)) (lf 3227927) (lf 1035913684658733084))) (node (node (node (lf 1138699) (lf 954857686116761644) (lf 1138699) (lf 1138699)) (node (lf 12953460909) (lf 137999716253704) (lf 12953460909) (lf 12953460909)) (node (lf 15369789635) (lf 7674755338759085572108) (lf 15369789635) (lf 15369789635)) (lf 3490139)) (node (node (lf 10403111059) (lf 8412724203990356328502) (lf 10403111059) (lf 10403111059)) (node (lf 106115691372703) (lf 1130534358286712852) (lf 106115691372703) (lf 106115691372703)) (node (lf 1958097) (lf 972878685722574886) (lf 1958097) (lf 1958097)) (lf 5771689995)) (node (node (lf 846763051944411276) (lf 1026926274868330560) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14564270277) (lf 134703731736650) (lf 14564270277) (lf 14564270277)) (lf 25502367852) (lf 900805692213231644)) (node (node (lf 1400875) (lf 1035944470984310868) (lf 1400875) (lf 1400875)) (node (lf 1531272257522515988) (lf 1130534361910591562) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227943) (lf 100064014286888)))) (node (node (node (node (lf 155659) (lf 109958276907048) (lf 155659) (lf 155659)) (node (lf 1351139265060642828) (lf 126452293746774) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 66526963769431) (lf 7969741112153366380552) (lf 66526963769431) (lf 66526963769431)) (lf 3375413)) (node (node (lf 647185) (lf 100061329965110) (lf 647185) (lf 647185)) (node (lf 65425170161703) (lf 1130534357481406472) (lf 65425170161703) (lf 65425170161703)) (node (lf 1892519) (lf 693636808134836246) (lf 1892519) (lf 1892519)) (lf 3441003)) (node (node (lf 12282224791) (lf 105560230330426) (lf 12282224791) (lf 12282224791)) (node (lf 1614019) (lf 137999044313114) (lf 1614019) (lf 1614019)) (node (lf 2007251) (lf 972885284000301124) (lf 2007251) (lf 2007251)) (lf 6040272907)) (node (node (lf 53330676293661) (lf 1116998269160849472) (lf 53330676293661) (lf 53330676293661)) (node (lf 7315480645) (lf 1130534359494672422) (lf 7315480645) (lf 7315480645)) (lf 3252619) (lf 864776896402423836))) (node (node (node (lf 873787397950750852) (lf 7114276904) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449485359) (lf 8486529217773582450784) (lf 7449485359) (lf 7449485359)) (node (lf 1558312547387064394) (lf 7010429357724455305228) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3277119)) (node (node (lf 1695919) (lf 864791192469504054) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 1130507969470382092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61030076801099) (lf 7010528444612839030810) (lf 61030076801099) (lf 61030076801099)) (lf 3449251)) (node (node (lf 1269787) (lf 126450683035706) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 137999849668640) (lf 125908377182341) (lf 125908377182341)) (lf 2023543) (lf 116554004594699)) (node (node (lf 15235080355) (lf 9150593976835685220424) (lf 15235080355) (lf 15235080355)) (node (lf 16040730831) (lf 1130534360165761072) (lf 16040730831) (lf 16040730831)) (lf 3244301) (lf 1116978477548617756))) (node (node (node (lf 13221798021) (lf 94565114003500) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 16442679328) (lf 16040583343) (lf 16040583343)) (node (lf 193520556769312) (lf 747674506507845644) (lf 193520556769312) (lf 193520556769312)) (lf 3391829)) (node (node (lf 11879456905) (lf 1008906378532274230) (lf 11879456905) (lf 11879456905)) (node (lf 12953559213) (lf 1103473178103300116) (lf 12953559213) (lf 12953559213)) (node (lf 1941733) (lf 114361558663248) (lf 1941733) (lf 1941733)) (lf 3441023)) (node (node (lf 18143888236565) (lf 136347898544186) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852041) (lf 134701315817510) (lf 48933703852041) (lf 48933703852041)) (lf 25233924214) (lf 8456454155)) (node (node (lf 88859811120682653817520134) (lf 1035944469373599828) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15101206673) (lf 1103492972534120516) (lf 15101206673) (lf 15101206673)) (lf 3195163) (lf 900814488306286632))) (node (node (node (lf 614411) (lf 94566456410156) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 1130496974085505032) (lf 1466419) (lf 1466419)) (node (lf 195720318328930) (lf 6125012668180596998164) (lf 195720318328930) (lf 195720318328930)) (lf 3440993)) (node (node (lf 14161240211) (lf 8486529194683838267446) (lf 14161240211) (lf 14161240211)) (node (lf 105565935485086) (lf 137999716368406) (lf 105565935485086) (lf 105565935485086)) (node (lf 1712305) (lf 7969876236634862157862) (lf 1712305) (lf 1712305)) (lf 94567328596012)) (node (node (lf 8117414155484147122316) (lf 1008911876090445888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14027399305) (lf 134704671260760) (lf 14027399305) (lf 14027399305)) (lf 2007277) (lf 774704904928591900)) (node (node (lf 90067113590792198824411146) (lf 123151745499222) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117112149942421) (lf 138003609223256) (lf 117112149942421) (lf 117112149942421)) (lf 3408169) (lf 6040272936)))) (node (node (node (node (lf 548899) (lf 116554273030184) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 1026943867054456922) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426865737) (lf 122058139828232) (lf 66526426865737) (lf 66526426865737)) (lf 3506485)) (node (node (lf 647199) (lf 1035927976698921014) (lf 647199) (lf 647199)) (node (lf 11437512784544503578646) (lf 1130485979237498892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023753) (lf 7453367393773962166294) (lf 15504023753) (lf 15504023753)) (lf 3285391)) (node (node (lf 12416376969) (lf 1008916274136809530) (lf 12416376969) (lf 12416376969)) (node (lf 1663171) (lf 1130496975293464602) (lf 1663171) (lf 1663171)) (node (lf 2023635) (lf 122059750834256) (lf 2023635) (lf 2023635)) (lf 7114014731)) (node (node (lf 87046201075363972919820304) (lf 9150539933640156676168) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436383245) (lf 1130507971483648042) (lf 5436383245) (lf 5436383245)) (lf 3416479) (lf 864776898818342940))) (node (node (node (lf 4630585349) (lf 123153758814248) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 9150621011627589025888) (lf 4228243495) (lf 4228243495)) (node (lf 15101305045) (lf 7969660049559096819724) (lf 15101305045) (lf 15101305045)) (lf 3440961)) (node (node (lf 2214731789) (lf 8412616117599299239990) (lf 2214731789) (lf 2214731789)) (node (lf 12953526455) (lf 1103496267310956556) (lf 12953526455) (lf 12953526455)) (node (lf 109412288176133265261609034) (lf 999917874867535898) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3187075)) (node (node (lf 50031738707987) (lf 1026943867054456890) (lf 50031738707987) (lf 50031738707987)) (node (lf 8412670170696942895236) (lf 16845832224) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8121147447) (lf 116556688949259)) (node (node (lf 125905692565637) (lf 1026930674659786824) (lf 125905692565637) (lf 125905692565637)) (node (lf 1827023) (lf 138002266783818) (lf 1827023) (lf 1827023)) (lf 3211535) (lf 1035913683048022044))) (node (node (node (lf 1122313) (lf 8486367059599694495788) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 1130484879457419272) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709958062288) (lf 101166076755980) (lf 123709958062288) (lf 123709958062288)) (lf 3539285)) (node (node (lf 1204243) (lf 1116992771199778870) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 134702523645972) (lf 35738356244535) (lf 35738356244535)) (node (lf 69826438324327) (lf 972888581193007178) (lf 69826438324327) (lf 69826438324327)) (lf 774704907143184412)) (node (node (lf 1279039888305635340) (lf 9150485886046581620800) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1646789) (lf 134701986906160) (lf 1646789) (lf 1646789)) (lf 16711884985) (lf 1117018059967332363)) (node (node (lf 100067236438178) (lf 8486511196778003169364) (lf 100067236438178) (lf 100067236438178)) (node (lf 6107603027) (lf 134705074176068) (lf 6107603027) (lf 6107603027)) (lf 3440925) (lf 94565113888808))) (node (node (node (lf 1663115) (lf 9150593961442522431532) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 1130507969201946632) (lf 12282388643) (lf 12282388643)) (node (lf 15369789637) (lf 999883789603913748) (lf 15369789637) (lf 15369789637)) (lf 3391845)) (node (node (lf 5704491029) (lf 9150620988537844842550) (lf 5704491029) (lf 5704491029)) (node (lf 35738356162593) (lf 1130500273559961622) (lf 35738356162593) (lf 35738356162593)) (node (lf 974931) (lf 909828291207708714) (lf 974931) (lf 974931)) (lf 94564040146955)) (node (node (lf 2214846487) (lf 1116998268757950528) (lf 2214846487) (lf 2214846487)) (node (lf 6107521091) (lf 138004682539118) (lf 6107521091) (lf 6107521091)) (lf 1941693) (lf 7822239228152575868956)) (node (node (lf 96218878664867) (lf 136347495645270) (lf 96218878664867) (lf 96218878664867)) (node (lf 9003002018649834406036) (lf 5460866824533992112136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260715) (lf 900825483422728232)))) (node (node (node (node (lf 1335429) (lf 1117009263874179112) (lf 1335429) (lf 1335429)) (node (lf 8707655931444491223180) (lf 1035953265466703962) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101272277) (lf 5534689831825006821388) (lf 15101272277) (lf 15101272277)) (lf 3424567)) (node (node (lf 1302673) (lf 7822284278442500816950) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 134701181403148) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040037) (lf 747682203089240090) (lf 2040037) (lf 2040037)) (lf 3359091)) (node (node (lf 14563844233) (lf 116555346772026) (lf 14563844233) (lf 14563844233)) (node (lf 15235375299) (lf 1130511268944838682) (lf 15235375299) (lf 15235375299)) (node (lf 2056371) (lf 999917877283455038) (lf 2056371) (lf 2056371)) (lf 8456192011)) (node (node (lf 3422904355) (lf 1035937872303800392) (lf 3422904355) (lf 3422904355)) (node (lf 1495254455284170764) (lf 138003608846378) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 3178761) (lf 8265096193911231774748))) (node (node (node (lf 10000343173) (lf 136347495776296) (lf 10000343173) (lf 10000343173)) (node (lf 11879702695) (lf 1035953265735155812) (lf 11879702695) (lf 11879702695)) (node (lf 123160269275294) (lf 7453160222693544607756) (lf 123160269275294) (lf 123160269275294)) (lf 3195211)) (node (node (lf 3288473609) (lf 900819989488533558) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 138003608600588) (lf 136352328261814) (lf 136352328261814)) (node (lf 109412288176132714901618730) (lf 122058541875232) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3416479)) (node (node (lf 85232590957989897410068490) (lf 123153758814266) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 126457663258818) (lf 138002265882656) (lf 126457663258818) (lf 126457663258818)) (lf 7986798679) (lf 8456421383)) (node (node (lf 125355399856260) (lf 116554273046612) (lf 125355399856260) (lf 125355399856260)) (node (lf 6510223433) (lf 16846143672) (lf 6510223433) (lf 6510223433)) (lf 3326223) (lf 9150593952646429409308))) (node (node (node (lf 9740205152083120300038) (lf 900814490588217388) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11215908654132681342992) (lf 1130488177992351752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7181475939) (lf 909828289194442764) (lf 7181475939) (lf 7181475939)) (lf 3359067)) (node (node (lf 3422773267) (lf 1035927976699183158) (lf 3422773267) (lf 3422773267)) (node (lf 69823216705591) (lf 1103496267847827476) (lf 69823216705591) (lf 69823216705591)) (node (lf 69826438291503) (lf 855785095410728998) (lf 69826438291503) (lf 69826438291503)) (lf 85769020735499)) (node (node (lf 103914386186381) (lf 954868681233039424) (lf 103914386186381) (lf 103914386186381)) (node (lf 14027399305) (lf 16845832356) (lf 14027399305) (lf 14027399305)) (lf 1007723) (lf 136347495776267)) (node (node (lf 1035927981531652258) (lf 8486529211176512684116) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 116562394103954) (lf 1130517869235929162) (lf 116562394103954) (lf 116562394103954)) (lf 3244321) (lf 900819985864507432))) (node (node (node (lf 95118293082253) (lf 1026915281496997932) (lf 95118293082253) (lf 95118293082253)) (node (lf 20669939732) (lf 1130514566271811592) (lf 20669939732) (lf 20669939732)) (node (lf 1612353545167495266) (lf 936830091722489876) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3539301)) (node (node (lf 14295474325) (lf 1116992771602710582) (lf 14295474325) (lf 14295474325)) (node (lf 106115691389105) (lf 1130511268676403222) (lf 106115691389105) (lf 106115691389105)) (node (lf 1007667) (lf 882806693846089776) (lf 1007667) (lf 1007667)) (lf 100059450884107)) (node (node (lf 4228112407) (lf 9150593972437638709312) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385788735498) (lf 138001058676774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1720444884832141422) (lf 819740901202378780)) (node (node (lf 94569476931722) (lf 1117015860944044118) (lf 94569476931722) (lf 94569476931722)) (node (lf 48934106587159) (lf 5682263782215928414216) (lf 48934106587159) (lf 48934106587159)) (lf 3391789) (lf 1116998268757737512))))) (node (node (node (node (node (lf 155653) (lf 1008916274136809512) (lf 155653) (lf 155653)) (node (lf 59926672416781) (lf 125352782102614) (lf 59926672416781) (lf 59926672416781)) (node (lf 48934106603593) (lf 828753600028393480) (lf 48934106603593) (lf 48934106603593)) (lf 3244337)) (node (node (lf 774704907278172292) (lf 1116987274044571692) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 34638307680279) (lf 134705073684488) (lf 34638307680279) (lf 34638307680279)) (node (lf 1958119) (lf 7453367392674450538516) (lf 1958119) (lf 1958119)) (lf 3539303)) (node (node (lf 84023517546408279781031942) (lf 1008911876090232890) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115490054320) (lf 134705073799190) (lf 106115490054320) (lf 106115490054320)) (node (lf 2023669) (lf 936853188446388286) (lf 2023669) (lf 2023669)) (lf 109955995090955)) (node (node (lf 14966579351) (lf 1035933475868033088) (lf 14966579351) (lf 14966579351)) (node (lf 5436432453) (lf 1130522264866586662) (lf 5436432453) (lf 5436432453)) (lf 3195139) (lf 85769020981276))) (node (node (node (lf 1335443) (lf 136347495612456) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 136347495776346) (lf 3288719403) (lf 3288719403)) (node (lf 16711885001) (lf 6272559594774731063308) (lf 16711885001) (lf 16711885001)) (lf 3506491)) (node (node (lf 1695883) (lf 8486367065097252634678) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 1130500272888872972) (lf 105015642742935) (lf 105015642742935)) (node (lf 61030211084363) (lf 6272640667264605274138) (lf 61030211084363) (lf 61030211084363)) (lf 3375481)) (node (node (lf 118759605059732) (lf 136347495612474) (lf 118759605059732) (lf 118759605059732)) (node (lf 6778691653) (lf 1130534358689366042) (lf 6778691653) (lf 6778691653)) (lf 2040053) (lf 1116998270033264704)) (node (node (lf 15235063971) (lf 1117002666804461640) (lf 15235063971) (lf 15235063971)) (node (lf 14027448523) (lf 1103500667773452336) (lf 14027448523) (lf 14027448523)) (lf 3326217) (lf 1026906483659030556))) (node (node (node (lf 13221601413) (lf 819749698637578284) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 126452293779558) (lf 16040452267) (lf 16040452267)) (node (lf 1843297) (lf 7453178237092054122508) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 9731940489) (lf 954863183674900534) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909018) (lf 137998641659924) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 893029) (lf 972870989006962730) (lf 893029) (lf 893029)) (lf 3359103)) (node (node (lf 85772310036618) (lf 126452293746746) (lf 85772310036618) (lf 85772310036618)) (node (lf 48933703852101) (lf 16443490336) (lf 48933703852101) (lf 48933703852101)) (lf 16577781943) (lf 7114276875)) (node (node (lf 56628540203047) (lf 1117009263874195540) (lf 56628540203047) (lf 56628540203047)) (node (lf 15101206729) (lf 1130522266477199422) (lf 15101206729) (lf 15101206729)) (lf 3277079) (lf 1116978477548781596))) (node (node (node (lf 106507) (lf 9150539918246993887276) (lf 106507) (lf 106507)) (node (lf 11879686289) (lf 1103473177297993736) (lf 11879686289) (lf 11879686289)) (node (lf 15369789603) (lf 999910177346502668) (lf 15369789603) (lf 15369789603)) (lf 3539291)) (node (node (lf 12013723795) (lf 1008906379203444790) (lf 12013723795) (lf 12013723795)) (node (lf 864796144030826654) (lf 1130488178931875862) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1958065) (lf 122058140074022) (lf 1958065) (lf 1958065)) (lf 8456044555)) (node (node (lf 990878240020267148) (lf 105560230510656) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 119310502109321) (lf 138002266619978) (lf 119310502109321) (lf 119310502109321)) (lf 2056429) (lf 85767678656540)) (node (node (lf 58827026571307) (lf 1117009263874359380) (lf 58827026571307) (lf 58827026571307)) (node (lf 1531270608053633044) (lf 138003609157712) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260711) (lf 105557411708968)))) (node (node (node (node (lf 286731) (lf 1117002666804314152) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 136347495776342) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426882121) (lf 855785093397463048) (lf 66526426882121) (lf 66526426882121)) (lf 3391797)) (node (node (lf 253963) (lf 100061598400566) (lf 253963) (lf 253963)) (node (lf 65425170161687) (lf 1103463281961631756) (lf 65425170161687) (lf 65425170161687)) (node (lf 16040911015) (lf 6272586621870053474326) (lf 16040911015) (lf 16040911015)) (lf 3457387)) (node (node (lf 100066162565266) (lf 1116998268757737530) (lf 100066162565266) (lf 100066162565266)) (node (lf 13624713411) (lf 134701181517850) (lf 13624713411) (lf 13624713411)) (node (lf 2007219) (lf 122058945527876) (lf 2007219) (lf 2007219)) (lf 9328869434)) (node (node (lf 10625612834976808796176) (lf 954873077937373256) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033730061) (lf 1130500274902138922) (lf 5033730061) (lf 5033730061)) (lf 3260675) (lf 8412580074508629049372))) (node (node (node (lf 1089541) (lf 8456454184) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 1026943867457142880) (lf 3154468903) (lf 3154468903)) (node (lf 1558312547387064346) (lf 7231790286609372577804) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3350935)) (node (node (lf 927837191354318986) (lf 7822320307239519846454) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9076626847213796245654) (lf 1103489670241091596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61030076801067) (lf 999892586099720218) (lf 61030076801067) (lf 61030076801067)) (lf 3473785)) (node (node (lf 50029725442067) (lf 7114276922) (lf 50029725442067) (lf 50029725442067)) (node (lf 1026937276696404162) (lf 138000118136864) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 8523817079) (lf 116554273030155)) (node (node (lf 12013887651) (lf 1008916276150272072) (lf 12013887651) (lf 12013887651)) (node (lf 1695947) (lf 138001461477438) (lf 1695947) (lf 1695947)) (lf 3260685) (lf 85770363387932))) (node (node (node (lf 73735) (lf 1116987273641410604) (lf 73735) (lf 73735)) (node (lf 8781505959783715651750) (lf 1103458883646619656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123710025179345) (lf 855760899175350284) (lf 123710025179345) (lf 123710025179345)) (lf 3424597)) (node (node (lf 14026940553) (lf 1026920777310191670) (lf 14026940553) (lf 14026940553)) (node (lf 12953559197) (lf 1130494775867523092) (lf 12953559197) (lf 12953559197)) (node (lf 1941677) (lf 118759605174360) (lf 1941677) (lf 1941677)) (lf 3473791)) (node (node (lf 18143888236557) (lf 7822320312737077985344) (lf 18143888236557) (lf 18143888236557)) (node (lf 1477229061658452036) (lf 137999850700838) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 206716307161176) (lf 9329164378)) (node (node (lf 88859811120685952419553286) (lf 116555346821204) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1008921229322158224) (lf 1130514570298343492) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3244315) (lf 954857684640038952))) (node (node (node (lf 1155211) (lf 94565114265644) (lf 1155211) (lf 1155211)) (node (lf 450611) (lf 1130500272620437512) (lf 450611) (lf 450611)) (node (lf 195719848542276) (lf 7010456383720266088468) (lf 195719848542276) (lf 195719848542276)) (lf 3490145)) (node (node (lf 7748434236364146507923) (lf 1026920777712959542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864796144030826654) (lf 1103473178237517846) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 130857723101360) (lf 7969930279830390702118) (lf 130857723101360) (lf 130857723101360)) (lf 864785690750451723)) (node (node (lf 990895282651824268) (lf 1026926274868363328) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1663051) (lf 16443490468) (lf 1663051) (lf 1663051)) (lf 2007261) (lf 9150359765465805717532)) (node (node (lf 90068884478223274941366282) (lf 125351037190230) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307415701) (lf 1130534362850115672) (lf 119311307415701) (lf 119311307415701)) (lf 3457321) (lf 7114014760)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008922871206674472) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 123152416637018) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769417) (lf 999906878543134728) (lf 66526963769417) (lf 66526963769417)) (lf 3522869)) (node (node (lf 647215) (lf 100062672142390) (lf 647215) (lf 647215)) (node (lf 11437512780695877238806) (lf 1130488178260787212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2040039) (lf 7674728322658879438870) (lf 2040039) (lf 2040039)) (lf 3309935)) (node (node (lf 14563860617) (lf 1026930672914726970) (lf 14563860617) (lf 14563860617)) (node (lf 1728707) (lf 1130500273828397082) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 122060287705176) (lf 2023603) (lf 2023603)) (lf 9329000506)) (node (node (lf 10625756967207516225552) (lf 954873080621727816) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7315431437) (lf 1130511270018580522) (lf 7315431437) (lf 7315431437)) (lf 3449251) (lf 8486403079600620503068))) (node (node (node (lf 1409392645) (lf 125351439925288) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 1035951068054077536) (lf 7449468967) (lf 7449468967)) (node (lf 15101304989) (lf 999880490532110348) (lf 15101304989) (lf 15101304989)) (lf 3522881)) (node (node (lf 3288473613) (lf 8486403093894271664182) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 1130517865075179532) (lf 136902151184567) (lf 136902151184567)) (node (lf 109412288176133265261609002) (lf 101166210138144) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3219847)) (node (node (lf 85231410240267290920763402) (lf 1035951066443415610) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026937276495052932) (lf 138001460477984) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8523800679) (lf 6040502283)) (node (node (lf 94569074278532) (lf 1117002666804592712) (lf 94569074278532) (lf 94569074278532)) (node (lf 1958095) (lf 134704134553680) (lf 1958095) (lf 1958095)) (lf 3244303) (lf 85769021243420))) (node (node (node (lf 9740061023700435124228) (lf 864785693569187884) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416572945) (lf 1103464381204840456) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709823844560) (lf 828753600296828940) (lf 123709823844560) (lf 123709823844560)) (lf 3359063)) (node (node (lf 1543675923) (lf 100064014549046) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244527) (lf 1130507970007253012) (lf 35738356244527) (lf 35738356244527)) (node (lf 61030076833871) (lf 122060287541336) (lf 61030076833871) (lf 61030076833871)) (lf 85771235573788)) (node (node (lf 1279038238836817932) (lf 8265096213702441074752) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13490495625) (lf 138000521789488) (lf 13490495625) (lf 13490495625)) (lf 1121531563521802424) (lf 125352782102535)) (node (node (lf 126455515504802) (lf 1008922871877861460) (lf 126455515504802) (lf 126455515504802)) (node (lf 6107619411) (lf 138003609059396) (lf 6107619411) (lf 6107619411)) (lf 3522845) (lf 94566456066088))) (node (node (node (lf 1155085) (lf 8486529189186280128556) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 1103489669972656136) (lf 12282388627) (lf 12282388627)) (node (lf 15369543845) (lf 747678904554356756) (lf 15369543845) (lf 15369543845)) (lf 3424613)) (node (node (lf 5704425477) (lf 1035927978309894198) (lf 5704425477) (lf 5704425477)) (node (lf 175926223028272) (lf 134702523662358) (lf 175926223028272) (lf 175926223028272)) (node (lf 974899) (lf 122058140106794) (lf 974899) (lf 974899)) (lf 1026915279751708683)) (node (node (lf 4228128799) (lf 105561572720704) (lf 4228128799) (lf 4228128799)) (node (lf 7181393995) (lf 1130496976098770982) (lf 7181393995) (lf 7181393995)) (lf 1810621) (lf 819740899860201500)) (node (node (lf 783720904639398026) (lf 8456454230) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9002984002601856041108) (lf 5682227753418909384712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3309867) (lf 105559156588584)))) (node (node (node (node (lf 1597573) (lf 116556688949288) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486540) (lf 125351439925338) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564368585) (lf 5682263784414951669772) (lf 14564368585) (lf 14564368585)) (lf 3522871)) (node (node (lf 1433745) (lf 864791189785149494) (lf 1433745) (lf 1433745)) (node (lf 105015777091735) (lf 137999716286476) (lf 105015777091735) (lf 105015777091735)) (node (lf 1876169) (lf 855768595756744730) (lf 1876169) (lf 1876169)) (lf 3391859)) (node (node (lf 14564139157) (lf 1117009263874179130) (lf 14564139157) (lf 14564139157)) (node (lf 1613893) (lf 1130514567479771162) (lf 1613893) (lf 1613893)) (node (lf 1859795) (lf 999913479639531588) (lf 1859795) (lf 1859795)) (lf 105559156588555)) (node (node (lf 6644129827) (lf 109958277021768) (lf 6644129827) (lf 6644129827)) (node (lf 1695823) (lf 1130534359763107882) (lf 1695823) (lf 1695823)) (lf 3211529) (lf 8412670146501176623132))) (node (node (node (lf 11074084997) (lf 8456585256) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 1035953267077333092) (lf 12819243183) (lf 12819243183)) (node (lf 15034212510) (lf 7674521151578461880332) (lf 15034212510) (lf 15034212510)) (lf 3457357)) (node (node (lf 5435957257) (lf 954863182332723254) (lf 5435957257) (lf 5435957257)) (node (lf 34638576115755) (lf 1130534357749841932) (lf 34638576115755) (lf 34638576115755)) (node (lf 1941613) (lf 122060286918688) (lf 1941613) (lf 1941613)) (lf 3441021)) (node (node (lf 87421711769747) (lf 125351439925306) (lf 87421711769747) (lf 87421711769747)) (node (lf 15436677314) (lf 134704133701664) (lf 15436677314) (lf 15436677314)) (lf 7986798647) (lf 8456421387)) (node (node (lf 125355869642884) (lf 1008922871206690900) (lf 125355869642884) (lf 125355869642884)) (node (lf 12396644407632502259728) (lf 138004682702958) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3195157) (lf 1026906484061798428))) (node (node (node (lf 13490004101) (lf 9150485875051465343020) (lf 13490004101) (lf 13490004101)) (node (lf 11215908654132681310224) (lf 134699301470216) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7181492323) (lf 936849886958714892) (lf 7181492323) (lf 7181492323)) (lf 3391835)) (node (node (lf 5570256915) (lf 100062672404534) (lf 5570256915) (lf 5570256915)) (node (lf 96111964126363120197550110) (lf 1130517865612050452) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13503516619794991923246) (lf 882806693175001126) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 85771235967004)) (node (node (lf 121506572230797) (lf 9150539929242110165056) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564270217) (lf 134702926430270) (lf 14564270217) (lf 14564270217)) (lf 1007707) (lf 136348770959466)) (node (node (lf 26940786663433) (lf 1026937270387376212) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 1130522267282505802) (lf 1744981) (lf 1744981)) (lf 3277089) (lf 1026920777309929512))) (node (node (node (lf 6346382602072256233604) (lf 9150620983040286703660) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 20669939732) (lf 1103496267042521096) (lf 20669939732) (lf 20669939732)) (node (lf 13208400242012121219110) (lf 122055723057172) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359079)) (node (node (lf 954848892909928580) (lf 900825483422728250) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 869299194305118384) (lf 1130514567211335702) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 811091) (lf 909828291610361904) (lf 811091) (lf 811091)) (lf 864791188308672523)) (node (node (lf 10671579287) (lf 8486529200181396406336) (lf 10671579287) (lf 10671579287)) (node (lf 113263322349706) (lf 1130507971215212582) (lf 113263322349706) (lf 113263322349706)) (lf 14093884496544902529086) (lf 9150404801462079504412)) (node (node (lf 95668988559498) (lf 123153758814294) (lf 95668988559498) (lf 95668988559498)) (node (lf 1540295949653041234) (lf 666607513789169672) (lf 1540295949653041234) (lf 1540295949653041234)) (lf 3457325) (lf 105561572507688))))) (node (node (node (node (node (lf 286725) (lf 1026930672914726952) (lf 286725) (lf 286725)) (node (lf 1351139265060642858) (lf 126450951569494) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 66526426882133) (lf 7231871349203642138632) (lf 66526426882133) (lf 66526426882133)) (lf 3260721)) (node (node (lf 139271) (lf 864791188308705334) (lf 139271) (lf 139271)) (node (lf 30239992635415) (lf 138003608567816) (lf 30239992635415) (lf 30239992635415)) (node (lf 16040911015) (lf 7674728321559367811092) (lf 16040911015) (lf 16040911015)) (lf 3359083)) (node (node (lf 10671546515) (lf 1026926274868150330) (lf 10671546515) (lf 10671546515)) (node (lf 1597507) (lf 138003608682518) (lf 1597507) (lf 1597507)) (node (lf 2056437) (lf 909834889216999492) (lf 2056437) (lf 2056437)) (lf 116553870163979)) (node (node (lf 14966841503) (lf 1116998268758081600) (lf 14966841503) (lf 14966841503)) (node (lf 7315529803) (lf 134705073930278) (lf 7315529803) (lf 7315529803)) (lf 3219847) (lf 1116978477548388380))) (node (node (node (lf 1597587) (lf 8456421416) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 8456585306) (lf 3288719399) (lf 3288719399)) (node (lf 1117015867454554312) (lf 6493920523659648335884) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3522875)) (node (node (lf 1433759) (lf 864791191127326774) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 134702523580428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 61030211084331) (lf 828753601236353050) (lf 61030211084331) (lf 61030211084331)) (lf 3408249)) (node (node (lf 118759605059720) (lf 8456421434) (lf 118759605059720) (lf 118759605059720)) (node (lf 125908377182403) (lf 16443015200) (lf 125908377182403) (lf 125908377182403)) (lf 2007269) (lf 105561572507659)) (node (node (lf 11476983971) (lf 109959619231816) (lf 11476983971) (lf 11476983971)) (node (lf 1712335) (lf 134705074012208) (lf 1712335) (lf 1712335)) (lf 3178765) (lf 1035913683047989276))) (node (node (node (lf 11074183301) (lf 864785690750566444) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 1117019159881777254) (lf 12819226791) (lf 12819226791)) (node (lf 53332287299617) (lf 7674539165976971395084) (lf 53332287299617) (lf 53332287299617)) (lf 3342673)) (node (node (lf 11879456909) (lf 9150539923744552026166) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957843482) (lf 134701181468692) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693613) (lf 101166882258992) (lf 7315693613) (lf 7315693613)) (lf 3383707)) (node (node (lf 86871821664394) (lf 136347495776314) (lf 86871821664394) (lf 86871821664394)) (node (lf 44535120437257) (lf 16846143520) (lf 44535120437257) (lf 44535120437257)) (lf 2039929) (lf 9329000538)) (node (node (lf 88858040197222780681601030) (lf 116556688965716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 123709085524113) (lf 138003609010238) (lf 123709085524113) (lf 123709085524113)) (lf 3293463) (lf 85770363551772))) (node (node (node (lf 221195) (lf 954857687458938924) (lf 221195) (lf 221195)) (node (lf 12953460881) (lf 1130494775062216712) (lf 12953460881) (lf 12953460881)) (node (lf 1876069) (lf 999917873928011788) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 14161207443) (lf 9150593966940080570422) (lf 14161207443) (lf 14161207443)) (node (lf 105565935550638) (lf 137998775877654) (lf 105565935550638) (lf 105565935550638)) (node (lf 16040730801) (lf 1071957877524906022) (lf 16040730801) (lf 16040730801)) (lf 819749693805658123)) (node (node (lf 990895282651873428) (lf 1116998268757917760) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13490495625) (lf 134704134389840) (lf 13490495625) (lf 13490495625)) (lf 2056413) (lf 1116978477548240924)) (node (node (lf 58827831877675) (lf 116556689129556) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522401300) (lf 1130534362313244752) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3309863) (lf 109955995090984)))) (node (node (node (node (lf 286739) (lf 109959619084328) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 8456585302) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287332425) (lf 882806691161735176) (lf 53332287332425) (lf 53332287332425)) (lf 3424565)) (node (node (lf 385035) (lf 1008906378532044854) (lf 385035) (lf 385035)) (node (lf 65424633159703) (lf 1130484879725854732) (lf 65424633159703) (lf 65424633159703)) (node (lf 1892581) (lf 7010456384819777716246) (lf 1892581) (lf 1892581)) (lf 3506539)) (node (node (lf 10134659209) (lf 105561572507706) (lf 10134659209) (lf 10134659209)) (node (lf 14161584323) (lf 137999716401178) (lf 14161584323) (lf 14161584323)) (node (lf 2056439) (lf 936859785516154954) (lf 2056439) (lf 2056439)) (lf 125351036928011)) (node (node (lf 10625756950164884652048) (lf 8265096218100487585864) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7315480589) (lf 134702523826218) (lf 7315480589) (lf 7315480589)) (lf 3285391) (lf 864776897476165660))) (node (node (node (lf 872488965) (lf 1026943867054456872) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 9150612004428334268512) (lf 4228243499) (lf 4228243499)) (node (lf 1558312547386998810) (lf 7453151215494289850380) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3375425)) (node (node (lf 1187857) (lf 900819986804178998) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 1103492968776024076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 61030076604459) (lf 909828290133966874) (lf 61030076604459) (lf 61030076604459)) (lf 3506553)) (node (node (lf 50031738724379) (lf 136347495645242) (lf 50031738724379) (lf 50031738724379)) (node (lf 954873085387358340) (lf 138000520839200) (lf 954873085387358340) (lf 954873085387358340)) (lf 8121147495) (lf 1026937269984591883)) (node (node (lf 15235113123) (lf 1026930673317609544) (lf 15235113123) (lf 15235113123)) (node (lf 14966972619) (lf 134703329247300) (lf 14966972619) (lf 14966972619)) (lf 3293453) (lf 1008892084881145884))) (node (node (node (lf 188423) (lf 94566456180780) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 1130480481410842632) (lf 1450033) (lf 1450033)) (node (lf 123709958095064) (lf 882782497342226444) (lf 123709958095064) (lf 123709958095064)) (lf 3473749)) (node (node (lf 14027202705) (lf 1035927976699150390) (lf 14027202705) (lf 14027202705)) (node (lf 12684992669) (lf 1130496974890811412) (lf 12684992669) (lf 12684992669)) (node (lf 15906676909) (lf 14899675300) (lf 15906676909) (lf 15906676909)) (lf 3506559)) (node (node (lf 15944730714125) (lf 8265042170506912530496) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399365) (lf 134701584252970) (lf 14027399365) (lf 14027399365)) (lf 25233924184) (lf 123153758814219)) (node (node (lf 88859811120685952352403462) (lf 1117009263874228308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728595) (lf 1103496271069052996) (lf 1728595) (lf 1728595)) (lf 3277083) (lf 94563771711528))) (node (node (node (lf 1269899) (lf 1116987273641672748) (lf 1269899) (lf 1269899)) (node (lf 483379) (lf 134702523547656) (lf 483379) (lf 483379)) (node (lf 1603340847750594628) (lf 7231817312605183361044) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3514795)) (node (node (lf 1220629) (lf 1026920779055136822) (lf 1220629) (lf 1220629)) (node (lf 105015575691422) (lf 1130494776001740822) (lf 105015575691422) (lf 105015575691422)) (node (lf 1007735) (lf 999917875672842278) (lf 1007735) (lf 1007735)) (lf 954857684640038923)) (node (node (lf 1302559) (lf 1035933474257322048) (lf 1302559) (lf 1302559)) (node (lf 6107553867) (lf 16846143652) (lf 6107553867) (lf 6107553867)) (lf 2007229) (lf 819740897981153308)) (node (node (lf 90068884532267570048622602) (lf 126450683035734) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510330671253) (lf 134706148130926) (lf 121510330671253) (lf 121510330671253)) (lf 3195179) (lf 136347495383080)))) (node (node (node (node (lf 1138821) (lf 1026937269984591912) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 1117015860944044122) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709622493385) (lf 999913475612999688) (lf 123709622493385) (lf 123709622493385)) (lf 3359031)) (node (node (lf 81605370723245044590002182) (lf 1116992771199549494) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 134699569905676) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892553) (lf 7674755344256643710998) (lf 1892553) (lf 1892553)) (lf 3342703)) (node (node (lf 14564139159) (lf 109958276907066) (lf 14564139159) (lf 14564139159)) (node (lf 1859779) (lf 138001058578458) (lf 1859779) (lf 1859779)) (node (lf 2056419) (lf 7674728344649111994430) (lf 2056419) (lf 2056419)) (lf 136347495383051)) (node (node (lf 1335331) (lf 1008916274136924232) (lf 1335331) (lf 1335331)) (node (lf 1495254455284219972) (lf 1130514568553513002) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 3547567) (lf 900805694495195164))) (node (node (node (lf 4630683653) (lf 125352782102568) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 1117015860944126048) (lf 7449600047) (lf 7449600047)) (node (lf 14832803997) (lf 8781316788803793485836) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 5435957261) (lf 900819988146356278) (lf 5435957261) (lf 5435957261)) (node (lf 16711622839) (lf 1103500665357533196) (lf 16711622839) (lf 16711622839)) (node (lf 109412288176133265261412394) (lf 107764488110112) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375485)) (node (node (lf 85232590831888008332066826) (lf 123152416636986) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026937276696404100) (lf 134703328296992) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 8523800663) (lf 123151745466379)) (node (node (lf 125355869642914) (lf 109959619362888) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040845519) (lf 134704671424600) (lf 16040845519) (lf 16040845519)) (lf 3260687) (lf 8412724189696705167388))) (node (node (node (lf 9740205138888510980100) (lf 9150449846254446313516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 91880723694654925561987088) (lf 1130485978969063432) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1859683) (lf 999892585160196108) (lf 1859683) (lf 1859683)) (lf 3424599)) (node (node (lf 1812111379) (lf 1008906378532306998) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 1103489670777962516) (lf 69823350956091) (lf 69823350956091)) (node (lf 69826438324303) (lf 1071975469576732760) (lf 69826438324303) (lf 69826438324303)) (lf 85767946993675)) (node (node (lf 1279039888305586188) (lf 8412670166292385923136) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14564335817) (lf 16443179172) (lf 14564335817) (lf 14564335817)) (lf 2056315) (lf 125352782102539)) (node (node (lf 126456052375714) (lf 9150593983432754987092) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295916739) (lf 1130534361507938372) (lf 14295916739) (lf 14295916739)) (lf 3178785) (lf 100059450884136))) (node (node (node (lf 3020136461) (lf 1026915280154820652) (lf 3020136461) (lf 3020136461)) (node (lf 100067571941522) (lf 1130511267736879112) (lf 100067571941522) (lf 100067571941522)) (node (lf 9003074083391570215076) (lf 855765297221861396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457381)) (node (node (lf 10182981046450943836164) (lf 1116992771199942710) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 175926223028256) (lf 138001058545686) (lf 175926223028256) (lf 175926223028256)) (node (lf 1007715) (lf 999903582289903658) (lf 1007715) (lf 1007715)) (lf 94565113888779)) (node (node (lf 2080595991) (lf 8412724209487914467392) (lf 2080595991) (lf 2080595991)) (node (lf 58829979639883) (lf 1130500274633703462) (lf 58829979639883) (lf 58829979639883)) (lf 1126034063100707004) (lf 819740900128636956)) (node (node (lf 783720904639398026) (lf 1026943867054456918) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002017000365523092) (lf 630578716770140168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326251) (lf 1026926274868150312)))) (node (node (node (node (lf 1204363) (lf 123151745466408) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 1117018059967332442) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16711885013) (lf 666609712812425228) (lf 16711885013) (lf 16711885013)) (lf 3359035)) (node (node (lf 1695889) (lf 864791190053584950) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 1103473177566429196) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711983305) (lf 882790193923620890) (lf 16711983305) (lf 16711983305)) (lf 3424627)) (node (node (lf 14564139145) (lf 116556688949306) (lf 14564139145) (lf 14564139145)) (node (lf 5704851525) (lf 1130517866014703642) (lf 5704851525) (lf 5704851525)) (node (lf 1859763) (lf 999917877686108228) (lf 1859763) (lf 1859763)) (lf 105560230330375)) (node (node (lf 11208532131) (lf 1117002666804428872) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 1130507971886301232) (lf 5436465227) (lf 5436465227)) (lf 3227913) (lf 9150539909450900865052))) (node (node (node (lf 13221568645) (lf 136347898544168) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 1117018059967381604) (lf 16040468655) (lf 16040468655)) (node (lf 123160269275294) (lf 6125012663782550487052) (lf 123160269275294) (lf 123160269275294)) (lf 3490125)) (node (node (lf 3288604689) (lf 954863182601158710) (lf 3288604689) (lf 3288604689)) (node (lf 34638576115739) (lf 1103464382010146836) (lf 34638576115739) (lf 34638576115739)) (node (lf 7315742821) (lf 101166211170342) (lf 7315742821) (lf 7315742821)) (lf 3473789)) (node (node (lf 711654513434574986) (lf 125352782102586) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15436726472) (lf 138002668584992) (lf 15436726472) (lf 15436726472)) (lf 7986667575) (lf 123151745499147)) (node (node (lf 1368103) (lf 1026937269984608340) (lf 1368103) (lf 1368103)) (node (lf 123709085573321) (lf 1130511271360757822) (lf 123709085573321) (lf 123709085573321)) (lf 3162391) (lf 9150611967044938924060))) (node (node (node (lf 13490069641) (lf 900814491930394668) (lf 13490069641) (lf 13490069641)) (node (lf 11879702701) (lf 137997836353544) (lf 11879702701) (lf 11879702701)) (node (lf 6913024067) (lf 122058139861004) (lf 6913024067) (lf 6913024067)) (lf 3440987)) (node (node (lf 10134659219) (lf 1116992771199811638) (lf 10134659219) (lf 10134659219)) (node (lf 96114251527134608856825886) (lf 1103500665894404116) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 13503584176538181550126) (lf 909828290939273254) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 85770362912779)) (node (node (lf 103914386137229) (lf 954868682575216704) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646729) (lf 138001461313598) (lf 1646729) (lf 1646729)) (lf 1007675) (lf 8456585227)) (node (node (lf 162730942472230) (lf 9150611997831264501844) (lf 162730942472230) (lf 162730942472230)) (node (lf 48933972254741) (lf 134705074225226) (lf 48933972254741) (lf 48933972254741)) (lf 3326241) (lf 100062672109608))) (node (node (node (lf 702640716170477700) (lf 1035922480751755308) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2523156) (lf 1130517864806744072) (lf 2523156) (lf 2523156)) (node (lf 1612353544697692198) (lf 972867689398337556) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3408231)) (node (node (lf 1237015) (lf 954868679756480570) (lf 1237015) (lf 1237015)) (node (lf 106115624304824) (lf 1103496267982045206) (lf 106115624304824) (lf 106115624304824)) (node (lf 811059) (lf 999917876343930928) (lf 811059) (lf 811059)) (lf 100062672109575)) (node (node (lf 12819095707) (lf 1026926275271098432) (lf 12819095707) (lf 12819095707)) (node (lf 13826089098) (lf 1130514568285077542) (lf 13826089098) (lf 13826089098)) (lf 1720444884832141374) (lf 819740902544556060)) (node (node (lf 1417261) (lf 1035953265466703958) (lf 1417261) (lf 1417261)) (node (lf 12618104419557713788950) (lf 999880490263674888) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3522861) (lf 954873077803057192))))) (node (node (node (node (node (lf 548869) (lf 1035937872303685672) (lf 548869) (lf 548869)) (node (lf 1351139264859291660) (lf 1117019159478976598) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 53332287348809) (lf 7674593206973476683784) (lf 53332287348809) (lf 53332287348809)) (lf 3309873)) (node (node (lf 253969) (lf 900819985864540214) (lf 253969) (lf 253969)) (node (lf 34638307581975) (lf 1103512759717183496) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023655) (lf 7674755343157132083220) (lf 2023655) (lf 2023655)) (lf 3391851)) (node (node (lf 12282159251) (lf 1035933474257109050) (lf 12282159251) (lf 12282159251)) (node (lf 5033730115) (lf 1130534358420930582) (lf 5033730115) (lf 5033730115)) (node (lf 2007267) (lf 936856486981271620) (lf 2007267) (lf 2007267)) (lf 5771837451)) (node (node (lf 999903581552459926) (lf 105561572851776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5436432397) (lf 138003608813606) (lf 5436432397) (lf 5436432397)) (lf 3227907) (lf 85770363158556))) (node (node (node (lf 1597603) (lf 125351037190184) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 136347898544218) (lf 4228259887) (lf 4228259887)) (node (lf 50033349713947) (lf 828743704692031500) (lf 50033349713947) (lf 50033349713947)) (lf 3244351)) (node (node (lf 1695903) (lf 9150449851752004452406) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 138001058463756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 59930564976683) (lf 828755800259641370) (lf 59930564976683) (lf 59930564976683)) (lf 3424633)) (node (node (lf 118759605043336) (lf 125351037190202) (lf 118759605043336) (lf 118759605043336)) (node (lf 125908377215173) (lf 16845668384) (lf 125908377215173) (lf 125908377215173)) (lf 2007253) (lf 109957203165195)) (node (node (lf 12013854883) (lf 1008916274808094792) (lf 12013854883) (lf 12013854883)) (node (lf 14966989007) (lf 138003608895536) (lf 14966989007) (lf 14966989007)) (lf 3195149) (lf 85769021210652))) (node (node (node (lf 13221666949) (lf 1035922479140782124) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 136347898544234) (lf 16040452263) (lf 16040452263)) (node (lf 193520556769360) (lf 999883789067042828) (lf 193520556769360) (lf 193520556769360)) (lf 3375445)) (node (node (lf 14026940557) (lf 954863185017077814) (lf 14026940557) (lf 14026940557)) (node (lf 11585104749883086422042) (lf 137999716352020) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 892973) (lf 107764488896580) (lf 892973) (lf 892973)) (lf 3408255)) (node (node (lf 1286173) (lf 8456585274) (lf 1286173) (lf 1286173)) (node (lf 48933166948361) (lf 138004682096672) (lf 48933166948361) (lf 48933166948361)) (lf 206716307161176) (lf 136347495645195)) (node (node (lf 88859811084653856798556166) (lf 1026937269984641108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399313) (lf 1130534361105285182) (lf 14027399313) (lf 14027399313)) (lf 3162395) (lf 1116978477951549468))) (node (node (node (lf 352267) (lf 1116987273641639980) (lf 352267) (lf 352267)) (node (lf 864788446912544912) (lf 1103475376321282056) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1603340847750594628) (lf 999881590580625428) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3408225)) (node (node (lf 12013756563) (lf 1008906380545622070) (lf 12013756563) (lf 12013756563)) (node (lf 105565935550622) (lf 134701181485078) (lf 105565935550622) (lf 105565935550622)) (node (lf 1941681) (lf 7674728331454972461094) (lf 1941681) (lf 1941681)) (lf 94561892663307)) (node (node (lf 990895282651873420) (lf 105561572687936) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14564335817) (lf 138002669273168) (lf 14564335817) (lf 14564335817)) (lf 2056381) (lf 85770363011100)) (node (node (lf 58827831894059) (lf 1117009264277127252) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311307530437) (lf 134705074339928) (lf 119311307530437) (lf 119311307530437)) (lf 3326247) (lf 116553870164008)))) (node (node (node (node (lf 548883) (lf 116554004594728) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 136347898544214) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769429) (lf 972878683709308936) (lf 66526963769429) (lf 66526963769429)) (lf 3473717)) (node (node (lf 385055) (lf 1026920777309962294) (lf 385055) (lf 385055)) (node (lf 11437512784544503578662) (lf 1103464381473275916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711999717) (lf 855766396733489174) (lf 16711999717) (lf 16711999717)) (lf 3539307)) (node (node (lf 12416376981) (lf 109956934729786) (lf 12416376981) (lf 12416376981)) (node (lf 15235326147) (lf 1130494776270176282) (lf 15235326147) (lf 15235326147)) (node (lf 2023651) (lf 122059348181066) (lf 2023651) (lf 2023651)) (lf 7114014727)) (node (node (lf 10625756967207516225564) (lf 954873079279550536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7315529797) (lf 138001058709546) (lf 7315529797) (lf 7315529797)) (lf 3318163) (lf 9150449837458353291292))) (node (node (node (lf 1409359877) (lf 1117015860944044072) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 1026943868799320160) (lf 7449468971) (lf 7449468971)) (node (lf 12765696388194831515674) (lf 7674512144379207122956) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3408193)) (node (node (lf 1140957193) (lf 8265042165009354391606) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 1130514566540247052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 58830516477995) (lf 7453340374375221149722) (lf 58830516477995) (lf 58830516477995)) (lf 3539321)) (node (node (lf 50031738740763) (lf 8456454202) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026930679425286276) (lf 16443179040) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8121147479) (lf 116555346771979)) (node (node (lf 125905692565667) (lf 9150611991234194735176) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714443) (lf 134703731900490) (lf 16040714443) (lf 16040714443)) (lf 3162383) (lf 1026906483659063324))) (node (node (node (lf 319495) (lf 8412580083304722071596) (lf 319495) (lf 319495)) (node (lf 35737416622121) (lf 1103463281693196296) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709958095056) (lf 936825693675978764) (lf 123709958095056) (lf 123709958095056)) (lf 3490133)) (node (node (lf 936845489248239752) (lf 100062672371766) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1564735) (lf 1130500273425743892) (lf 1564735) (lf 1564735)) (node (lf 1957999) (lf 972881984123240510) (lf 1957999) (lf 1957999)) (lf 3539327)) (node (node (lf 18143888187405) (lf 900825485704495168) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564270277) (lf 138000119136298) (lf 14564270277) (lf 14564270277)) (lf 16712130745) (lf 125351439925259)) (node (node (lf 127005875298467) (lf 8412724220483030745172) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839167571) (lf 1103500669115629636) (lf 5839167571) (lf 5839167571)) (lf 3375389) (lf 1026915279751708712))) (node (node (node (lf 1400971) (lf 1008900881645305900) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 138001058430984) (lf 3959873587) (lf 3959873587)) (node (lf 195720318328900) (lf 7674539170375017906196) (lf 195720318328900) (lf 195720318328900)) (lf 3375461)) (node (node (lf 5704425491) (lf 1035927976967716918) (lf 5704425491) (lf 5704425491)) (node (lf 1581121) (lf 1130496975025029142) (lf 1581121) (lf 1581121)) (node (lf 974947) (lf 7453277332776530870314) (lf 974947) (lf 974947)) (lf 94563771711499)) (node (node (lf 2214846491) (lf 105560230543424) (lf 2214846491) (lf 2214846491)) (node (lf 7181295691) (lf 134706147655790) (lf 7181295691) (lf 7181295691)) (lf 1941725) (lf 7379517370382741323804)) (node (node (lf 90068884532267569981440010) (lf 7114276950) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002018649834406084) (lf 138004683014254) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244331) (lf 8456192040)))) (node (node (node (node (lf 1204357) (lf 116555346772008) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 123153758814298) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136904298930389) (lf 999917873659576328) (lf 136904298930389) (lf 136904298930389)) (lf 3408183)) (node (node (lf 1187979) (lf 100064014319670) (lf 1187979) (lf 1187979)) (node (lf 101717107957911) (lf 137998104789004) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711999689) (lf 999917874599100438) (lf 16711999689) (lf 16711999689)) (lf 3482023)) (node (node (lf 12416360585) (lf 1117002666804314170) (lf 12416360585) (lf 12416360585)) (node (lf 14161633475) (lf 1130507970409906202) (lf 14161633475) (lf 14161633475)) (node (lf 2056403) (lf 999913479236878398) (lf 2056403) (lf 2056403)) (lf 136348770959418)) (node (node (lf 2886000675) (lf 1026930672914841672) (lf 2886000675) (lf 2886000675)) (node (lf 1495254454881517580) (lf 1130517867088445482) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 3383707) (lf 9150485866255372320796))) (node (node (node (lf 9463472261) (lf 126452293746728) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 1117015861346893920) (lf 11879702699) (lf 11879702699)) (node (lf 15034212558) (lf 7231799293808627335180) (lf 15034212558) (lf 15034212558)) (lf 3490121)) (node (node (lf 2214731785) (lf 9150485880549023481910) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 134705073717260) (lf 16711688377) (lf 16711688377)) (node (lf 109412288167125515646877738) (lf 111063023042592) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391869)) (node (node (lf 85232590957989897477251082) (lf 1117015860944044090) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13826064578) (lf 138001863180320) (lf 13826064578) (lf 13826064578)) (lf 8523800631) (lf 7114244107)) (node (node (lf 1026915284114751620) (lf 1117002667207360584) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712209) (lf 16443490488) (lf 1712209) (lf 1712209)) (lf 3293455) (lf 8486511165991677591580))) (node (node (node (lf 79791760605864921497911300) (lf 864785694911365164) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215841098488869093392) (lf 1103466580228128776) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6913040483) (lf 882806691430170636) (lf 6913040483) (lf 6913040483)) (lf 3490135)) (node (node (lf 1812127763) (lf 1026920777310224438) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956087) (lf 1130514567077117972) (lf 69823350956087) (lf 69823350956087)) (node (lf 69826438291535) (lf 828759099599880230) (lf 69826438291535) (lf 69826438291535)) (lf 85771235835932)) (node (node (lf 86322065875085) (lf 8486457142587358347328) (lf 86322065875085) (lf 86322065875085)) (node (lf 1712329) (lf 12349374587) (lf 1712329) (lf 1712329)) (lf 1040507) (lf 126450951569419)) (node (node (lf 126456052433063) (lf 1008922873220038740) (lf 126456052433063) (lf 126456052433063)) (node (lf 14295916691) (lf 1103496271471706186) (lf 14295916691) (lf 14295916691)) (lf 3211553) (lf 864791188308672552))) (node (node (node (lf 80999653353768227677749252) (lf 9150611975841031946284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2523186) (lf 1103492968507588616) (lf 2523186) (lf 2523186)) (node (lf 1892455) (lf 882786895388737556) (lf 1892455) (lf 1892455)) (lf 3506533)) (node (node (lf 10537312403) (lf 100064014712886) (lf 10537312403) (lf 10537312403)) (node (lf 175926222913568) (lf 1130507970141470742) (lf 175926222913568) (lf 175926222913568)) (node (lf 1007699) (lf 999917875941277738) (lf 1007699) (lf 1007699)) (lf 94566456066059)) (node (node (lf 4228112411) (lf 8486511185782886891584) (lf 4228112411) (lf 4228112411)) (node (lf 58829979607107) (lf 134702523793446) (lf 58829979607107) (lf 58829979607107)) (lf 69826975227967) (lf 8412535038512355262492)) (node (node (lf 95669055742090) (lf 123152416637014) (lf 95669055742090) (lf 95669055742090)) (node (lf 9003002018649834291348) (lf 7231754255613330292744) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3375405) (lf 105560230330408)))) (node (node (node (node (lf 1335435) (lf 125351037157416) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 125352782102618) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101272265) (lf 738671712144621580) (lf 15101272265) (lf 15101272265)) (lf 3391803)) (node (node (lf 1302667) (lf 8265006136212335362102) (lf 1302667) (lf 1302667)) (node (lf 135802102669479) (lf 1130494775330652172) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040009) (lf 936833390257373210) (lf 2040009) (lf 2040009)) (lf 3506547)) (node (node (lf 101165137297544) (lf 123151745466426) (lf 101165137297544) (lf 101165137297544)) (node (lf 6778593349) (lf 1130522264061280282) (lf 6778593349) (lf 6778593349)) (node (lf 1728691) (lf 999917878088761418) (lf 1728691) (lf 1728691)) (lf 105560230330379)) (node (node (lf 11476967587) (lf 109959619199048) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 1130514568956166192) (lf 7449747535) (lf 7449747535)) (lf 3260681) (lf 85767947468828))) (node (node (node (lf 10000375941) (lf 819749696221659180) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 125352782151780) (lf 11745452199) (lf 11745452199)) (node (lf 123160269275294) (lf 7010456379322219577356) (lf 123160269275294) (lf 123160269275294)) (lf 3178833)) (node (node (lf 5436088337) (lf 8412670160794827784246) (lf 5436088337) (lf 5436088337)) (node (lf 34638576050203) (lf 1130485979774369812) (lf 34638576050203) (lf 34638576050203)) (node (lf 893035) (lf 972868789983707174) (lf 893035) (lf 893035)) (lf 3506557)) (node (node (lf 711654513434574986) (lf 126450951569466) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15436726466) (lf 134704670638112) (lf 15436726466) (lf 15436726466)) (lf 16712130791) (lf 125351037190155)) (node (node (lf 56628003282983) (lf 1035944469373567060) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027448521) (lf 1130514569895690302) (lf 14027448521) (lf 14027448521)) (lf 3211543) (lf 1026906485403975708))) (node (node (node (lf 109960827576452) (lf 954857685043019820) (lf 109960827576452) (lf 109960827576452)) (node (lf 12953460911) (lf 134701181370376) (lf 12953460911) (lf 12953460911)) (node (lf 6913024035) (lf 7453340366678639755276) (lf 6913024035) (lf 6913024035)) (lf 3473755)) (node (node (lf 10403094675) (lf 100064014581814) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372719) (lf 138003608666132) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407076245678) (lf 936849888703545382) (lf 131407076245678) (lf 131407076245678)) (lf 3892641803)) (node (node (lf 121506572181645) (lf 105559156768832) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912455598217) (lf 134703329083460) (lf 114912455598217) (lf 114912455598217)) (lf 1007725) (lf 136348771008632)) (node (node (lf 162730942472200) (lf 1026937271729553492) (lf 162730942472200) (lf 162730942472200)) (node (lf 1531272257522516036) (lf 138003609108554) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162407) (lf 1116992771199516712))) (node (node (node (lf 774698310208405636) (lf 1116987273641803820) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499191) (lf 1103500665089097736) (lf 1499191) (lf 1499191)) (node (lf 1892579) (lf 828753600833699860) (lf 1892579) (lf 1892579)) (lf 3424615)) (node (node (lf 10256632915856606773254) (lf 105558888153146) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115624304816) (lf 1130517865746268182) (lf 106115624304816) (lf 106115624304816)) (node (lf 679987) (lf 882809992917844030) (lf 679987) (lf 679987)) (lf 100064014286859)) (node (node (lf 14966579355) (lf 1026926276613275712) (lf 14966579355) (lf 14966579355)) (node (lf 13624688778) (lf 1130517866820010022) (lf 13624688778) (lf 13624688778)) (lf 1720444884832075838) (lf 864776894657544220)) (node (node (lf 26941055131661) (lf 125351439925334) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777753) (lf 693629111553441800) (lf 1777753) (lf 1777753)) (lf 3178801) (lf 109956934729768))))))
set_option maxRecDepth 524288 in
private def p25350 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38c61d18e309c6f16cc04a4e35832a07ea719c197038d38c6035837c9c5f01940338b13171638b65f582411c57008c0fd4e29848207ea6e0c16f02e22c4c6e08af09c070e84700cd63173d36be2488e011c0636ba713c053000603fa703c03b1a8d3816060839f0c0d380e6f681bb048a0a6417681d1013e029c0b68185004e06540ce83811c062e9c0268b9917be38140ff8a9a9c030914700819d1c0e36be6d78185177116362c680949c4b1a842e04e238b82388635085b28b1b16342da4daf848a159c6d74607812a16dc12c858f8b1e181a70fcb211c3b05d45824e1b895a2bea70cc06500ce2c4270bc0410365380612285671c020ba4176829906053856588817515dd384e35885bc9c2300dc707c49500bd2b1e0358147029201ec01f8ac69c1b00dc03f4e0b80a636ee04a8dbb0b3138061228e01030a381c5dc4e09848a381e14c81d09c0b08bc03383a1095a07ac2f685850b62025405e8b449c0706140c08b049c03159c2b1824500d6380410b801900d6158c27580c700fd38060d281fa9bff0be414c82e4892312445b84dfd84fe0bbc6fa458d8b1a170c07f4db3844a013c04a8dbf0b660bbc2c482e50bc209fc0e244919b6612426fdc2ef04fe0b926fcc06b00f937566ea85de9bef05d407f4491892202a46e14df584aa357c0e24dcf8d62177a248cdcf092208446f9c56705da0ba46f8c2b1060537be35985c89b9f12446f6823b1b9e36cc1744dcf8922373c6f6c5670ac6086c10f806f048237a26f5c21f1bd3067c0fd4de78b922eee35985b0892312445dd46db8b0217540c646d38ace1594035806d02ce1b6c0f286d29bcb0ba405582ef073637860c58ddf812a36ec2ea4ddb80da05026dccdb9029601ac55d4dc98ace0b94176823b060512466ed849117520be4174809904cd12460dd8b9b09222dc40ff8abb008201ac1118ddb168e37246f28a891bc2051c03d80991b62050413f829b05322c8c5838b8901ae065c6ef4de19b66088c17682e905320bbc6f08b889bcb010403585670aca030c0d9807b0046045c0b28de382fa2faa6edc49103762e6c2b38565013602840528221048a08ec5c48ba903fe2dc455d804100f6051c6ed82e505de2d1c6f08a890366045c0118beb02c937860ed80bd1b92062c2ed858d0c0a096a6edc09b014206ec5cd849104762ea45b881ff1576010403d82451712065c11080a504fe0a6c58380410366008c5f58b2302ea035c6ed8ddf022e2a226efc04f03b603fc0e28ddd8b861a442f14ddb8ace15940b24dd981fe014c6ebc5bd1bab1ac42cc4dd38bae16ee35985ba892312440da8b709ba31b1434c4dcf85f22eea0ddc06f0375352e0388d4a9b9b163c2f246878d8e1ae43434dcb8bca02542c785b6837709040fb41b5836a00640dd4dc982da05bc0b88b23160e371e0368dc09b8b065c0e24dc388822fba6e0c0e1028936fe12a8dbd812a17fc6ddc6b10b5d36e60a3814902962b8455d8db7807e01ea6dacd6317c136ce0c28bee9b63026404d82ec9b4f09142c9c19d03a112462c984910aa22eea2cbc19d03a5164e2cb88830b2621fa2cbc49107fe15541678da70b2e14bc4344daf86060ba22cbc2cf0aaa12441ff8da71102151c35185970cf6123443e845b08f1369e2958d970af5124624884991b4e21fa6d6c309067536ae00d80270365369e24888830b27123443d853308b6369c36485930cfe11e26d4c03d1a81369e4418555059e15ea695c6c30b2e1ad635a856097d701b40a24491859e124242ec3b1088112462aa82e711022fac42e849110fa116c29685490d46165c33d847897d72fac205886885cf14ac69542e585ce02941724da58492137c30dc0a705d116562ca861a9af735ec30e41a7834e06a42904da3883a368629182b70aa5365e6cb86c29b3f14ac6c04d9d8d4a366e35c860a9b331a942a54d978b2e1a8c2a54d958a720fea6c9c523056a154a6c8c5410a460acc2a9462d8b2e18b26c7c449079e19a46c6c64b07c1362e29b857c9b1318b46c3c6c50c29361622386490d72199a6c1c0f902c936062ab857c9aff183417a85930c6135f63618d7b8d8a18226bcc2791a9f15846a7860c9aef0ee4223469d8d3a1402325c6a90c95196632c86c50b9d35d636286589ae70fec32386538d8a194a6b8c6a90c190996132825f015535be165857483e709040f94d6d8a8e111c6b5c6a70d5219a26b4c53705ae0a3a6b3c4031acb0f3c1ef4d6380e20eac18883809ac3095c6afc5df0d6217fa6aec099013a10e26adc1830871356616485749aaf1a442e14487867211fe23f84870a41355605180289aa711bc6a8c5610ce6353e35486ba834706840d185209a9b0eac19b4d4b875a0e026a4c3b50155351e1b4805e9a8b032402f4d4386ca017a1bdc07106160dea21dc3a5069a0c2419c44378876029c21b4d41819634fe1af805e9a7b0e941ac833886f70e8c1bd4d278ac20bcc35b86b90c5d164635d85930c1a1adc2c886a51a4d34ee2ad8373097e10a469cc5610cb234de36286b49a6b090c0fb4d33834a07ca698c54908d21a94338c6b90ce134be2ad84c7040a34b62b085fb0d2e1af2695c5490af61a8c694c6c50d8504fe074813e87af0f541eb80289a4f152c27982769a4b156c1e984288697101c1dc834a9a47348c45684131191348e204840b115d) (q (ReplayFast.packedGroup 6 0x10455fc21100fd04ee04c8dc7157e01b400b813b15d21f140a78a91042201ea777cdc71dce159c75a8ebd059e0bfc7678ae89ddb08e40e84eeb8a923ba62b086a50d721ada773c28704de159c75a8ebd059e0bfc1268ee384ee3b7e3078b418d2e17ac0ee435f9a7e3ad475e82cf0ace0d7c17f8b091b8e2b941438b291b922c9a1afcddf1a7e3ad475e82cf0ace0bf45848dc71db60d7c52e4b37802e00dc47ac16b02850d7e56185650a0a145c15b811d11ea0fc45a088c307ba103c2088b3711c60d7c45a4edb8ace34fc75a8ebd059e0bf420b88f71bbe014415b812111ea0ffc136852b1dbd377e69f84171db601b406f814317d605fc77141919bbe0642771c5671d6a3af416782fd01f20adc08d8ee505b227945238ee314193b9646188f5119e3b8e2028be89db734fc1678eb51d7a3b8457180ed162a0adc20b8ee311ee23d41368edb04f13b8e20b8d3f04de0b641458a471d4b367413c4e6b8ace045c17e44179a7e3ad475e82cf1cd6105c5718ea51dc3159c08782fc9d4b105c5608b21086e159428285171d4a246420c83f09d4b159c2b2816501e21e0a20bcdc71cd6105c06f8beb0c2b05fc58244179cd6371c44989470a6e159428285170c2a0fc420b8ee31289105e20b8437160918566e38e6b157e224c4a385371a7e3ad475e8565123218541408ea5056e251476f83ff081e10441ee8121126a245457c835f86be114a76fc54b1dab1a9472bc6b91cad185648c8e6b1126251c29b8d3f1d6a3af413582931d4a185415b86c5128a1a8c76a854a9cd7224c4a38537125634fc75a8ebd059e15547358edf056e2514771891907a23b54770854a9dc724ac2b285050aaa145c1f883ff1242152c1e98ee18d4a196c2154edf8ace0bf2735cd3f1d6a3af416785671cd6251476ec2b705f939ae69f88930506251c7358edb8c2618d43578e9e9dab10144904e6b81da09e26e4c2390b2534fe7358dc90fba2c5c38980fd1db62b4c76b8145002e05042b385650a0a145c76a8bc307e224641ee8bbd1dba24d40b5812108a6030c69f4edd8802248276acbab1daa10dc5e24ed588423b5415c4edb81be3b665f58ed782fe2f126e4cdc91cd60b9476ac947056e3a8c4a24ed385f20b92751ce9f1d461a8a768c185164139ae735855504da0b0c31286350d9e23dc2aa8eb3119d3a7e29585489b9337240be8b149c5f158c59681db1d3e29726e0ce2f1b822e2c7018a6b03d602dc5dd4ecf80da05140a085670aca008c00b80df036608440b5406180c22dd2766c48903ad3b2e363865b8d72196a735c55504de39aa764ce250bdd3b1e30482769d8b0ac415446a78d521a9a3fbc5b701291f7658b8dc715ed15f63f5883b0ace15f416782d505b21fdc3ee82b105f93b0e1e184529d4b2bd4410cdc7162915f63f5883b0aaa208429a857d0d8e1ae430f8ea48c931ae43244ec184da09e275bc1fb17213ad61778eb71d6a251a75fc84911020b544294ebd9d6e242275dcb0f162e14642868ae3055e0a1c75b88929d730be458a4eb79d6e0b4416c89869d6f23dc16a88a48c5b0b0c179862d0c393ad616b88929d6714d42be4eb184da09da757cbbf07422f1a755c06d1d553ab60be82ec9d5707e40fb8023014a2faa2c8c5910ac1371e0bd8dc69d5301b406f815702853a9e13782d905853a9613682c29d471b143618d9e9d432c442568b1a9d3f381c275412f825e2c8274ec223044a2dca74dc18105360bb274cc0df1bc53a5e24284de9b6f026404f8db69d2b3a5474b8a8d02922a4a74bc14f02962b0274acac31612053454b4e93856e0ad41724e9185da0ac41744e8f874613aa746cb3902e22bea745c2cf0aaa3a261368e6a9cb7396c571816f15c93a1e0b68b2b02de05c45888dc715dd3a166b18d609d0703fc06b80d315813a0602785b50bc6025426b81cc9cff358c73ec4ad167139ce0f58bbb812a2eec2f64e679cce2a6a2c4cd63172916060278229012a16cc2c485e10b5e16042ff8e729b6701bc12081f703f607f40ca8db29ce739cc6e24e7b8d42178273cc0ff15dd39de0ed8a609ccf07fc5a74e598d421672716c04f03b63962030c491045236bc7388e7700c238b40c08dc705362c3c1728b2905de05bc088810f14ca2b2c02581491bc138b66d780611cee2bb4733817116510186030806500ce2c3c5b9817d1c5939de05e8b289ccf36bc576804d092239c411480950b5e16cc2c085890baa17045948e67009a03fc13f82e505de064c2218437170d39d62568b7c9ce709fc17282ef04b539c61d08d6316f939be02680951c46040a733c0d101ae399a736c0c1012939ae13b8d7b058539a6362861c9ccf378c5874e65814e0bb2731c07106f9398605e80b914b9397e13b8d9d9b3a152272ec06b00fd396e0b881751611396601780529caf182c13b45a78d66169a6decdbd04ad395613f8dc49ca7358c58d4d378a02158469b86989ca334ac2be4e4f9a56367a726c85d17c5374623485011ba219ba725c04100f539260c08e4790ba2e62722ce3b1c7916160fe8069009e16c42d985850b1217242f081cb038e09fc0068db105da04d4050814700ea02045504e438d6617b2710ce210bc139060278e329ac32df453c8e330172358271fc04300fd38f6035803700f538ee2b385651c7304340b241698ace159401b803902d1) (ReplayFast.packedGroup 6 0x2e6405b8067045a3c4404a85af0b661ac435085a50baa170476480ff05de0bc4068800301a62e9c0a18adf04ce051c75481fd00ee2ae2788c17f1e1f3c2c786cd6317bd3c2e05380a507423a5c5f74f0982fe09fc30a8b870c3a2e640948141014e029404f81d1004e3bdc1c08f0797de3c162568bde9e0700b40178a9f1d522b2a780c23517353bfe178825a8b2702942c94efd9b8e1854576861d15de04a40a080a7013e3bdc58384ad06fa2bea77bc0a7014a3a5a30ac17f1b8e18545824e35814a027c6e281c51c6a2bba30ac0511dee185405b8e611659185677b817f0c2a3b160ed8ba68c2b18540b68ec504623762713c0a5013e37140e28e35165537660258e270cca17940e2800d000a3762713c04b0b4217147134e219c42072a77bcef702fe138c5f74efb91be0b544454ef782520504053817f1dee027c256837d17bd3be66b18b389def2db42f58b989deb2cac2f58b269dcb02dc05d84e916793b260b6809f009603fc0c580d11d91185677286149de702542d786b10bfe096a778caff09ca2c1a773c1fd04cd18566e386149dcb0a1c7624ec9828e050a762c17d1dad3a465ce828715e13a2e115819700ce16d42f18095039a11dc26984df17dd3a0e11d8eac9c5f035c0ba8067057e0a1c09982e71c4a172a6f4ceb512112d4e5a98b8b00de37a2704c29b1da517ae0cf85ea9bcf067c10d4dc180d608340fb4d9f9ce2138c5c44b418082083c0cf81b291eb0afc04a8de702651b0e74180ff00da03440a146ab97160afc5ce461d80de0d7a306c0c504cd182e0a3814b082e2a9a2f5c06f041607e22bec19d1c11152e02580af00ee015472c85a885cf035c07f42bb857e07a20eec3d3085506f60be823b05d10506316854b11ea04ec74581b91b8e14642868141014a05f4157848d03a50506316854b027615f4028860d05762c7c30e81fd1b8e01b402585670aca1464286855502822fac76780df02d6083c03c81bd055e0b3c74882e70442092403081db1c5e2e2c0cb8dc0837b0aec2a5857d027618b4306856700da05042b28beb01be05ac10780d100a22c7c158861d1d3e1a9435c860b16821aac34b85eb03fa371c13f804b037a0a640ee824f0d862b945958b3300ce05e416a80ff1d9207b2361ce9f0d461b1436182f11b3d2d0675889088a9718b46e382bb0c1a01b409d857d00a2159c28c850d0ac6187458f852b1d8a0abc0de835f043a085c754824d02420ffc2a58b410d553b162b3856302fa3a44120823b042d0aee306862d027615f40288ec50c3a2c7c15882bb053205f47488b4b0476076c5a942bb9d562d3c6e385190a1a0abc5ae8ebf1dc62d4c1288e9f12121a9415d8e569dc701b42b385650472099c04c80c502823b865f580df02d53b16316813b11ea06cc745cdc70a321434011819d1bc60aba47ac06d0ace159400b8045008223d2725c2d505e5261e11b81fa8c3b183409d862d00a22c7c15a82b10aaa26144a282d51d1118364a3826d04ee392c2aa857d027618b40288b1f128e0ac44c382b5148e3a241368dc70ace158c30986090c1a18d436286a90d5e187431882c705ee078412682510a9a3afc1ff821b1d520482725c5550afa04ec3168051163e251c15889871d12371c28c850d1d160abc0de826d05e23b8a58fcdc70a32143408f8e9905512b06363861f8d72187a4f2c04b016e05c40c580ff1c4a1762321c6910be118b63168ac10c862c7c52c46438afa18b456086431626076c58a8b0f0236279258fc1171629190e3168ac10276146428686430072032402f8117023204341548e4b05c22c841dec565086e11041de84528c8729643218eb90c8604ec28c850d163e3b1276dc26103652c7e321862d1dc22b02321c6430c5a2b0408d8b148c872c7c725864306820d241a38b1d16323b461d28ebb86120cda725c23b1da20ba2321cb1f0c5a2b0409d85190a1a190c153810f1d751bf62f986650b59190e02582391c961bf402a859d0d42190c27484e3163a2c8c1cf83bb088a2c22725c02d1526377e5868d3f818a084413349e58aca2c8421b83b10912114c1ab833c8dfb02ec2748b1c8c5b1bf458985670aca03b40b28b1502760ac43168e95082e2c32316c5550f1a1f143c1826d05aa18b237ec5670aca03b40b28b0902762c5415885550dfa1e343c182f11d111bf658485670aca03b40b2813b162a0ac428285171d2a01ac4f283f10dfa0bc458b829b024200dc061807c93cb03b474a8b09017a04ec58a827f0afa045408e8ae31cb629640268e8303b616f45868b0f0d62010414c819d0bfe2c5c0d9822705e207f412c46fd81e2256220bc06b018a0844725435f834a08fc0fd413b8ace15946ef813b02ca105c69f835f05b21f1456085050a2e03c44f283f1083210dc590435f8ace15946ef813b02ca2b0469f8eb51d7a0b3c17e85050a2e1de407888c307e2045408e8edb14b104ee772817f17d603440368141028e15f469f84171bbe0d7c773813b0dfa3ad40b980ff0b7a1ac42ea818f1ddf110c21b4ee58afa34fc20b8ddf06be04ec6e385671d6a3af416782fd0aca141428b8edb150a0adc08e83f11dc93b9e6e38ee70c2a159c75a8ebd059e3b3c17f4ee79b8e2ba209dcdc71dce3bbc04c82d900da159c75a8ebd059e0bfc2b2813b028605ac574806d0ace3ad475e82cf05fe))) (q (ReplayFast.packedGroup 6 0xe841ce8ef081fb05b4052804b0a32143407e81c912e61f5476982cf04620a1c1578e811dca3c4405785e31c4e2a5c2f08dc10d422cac3138abe9e2305b414382311d02376277cc3a11df1178e77282cf0ace0bfc2f14ef583fa07da772c61516113a0630a8b0903b60a1c118816d014e02940258065165a3b9477a8197057e225c16d86270c521a8434885e11d0207347888b469e2712b45c84ef38466012c05c8ef29df7089405380a509be11dc0e38d5f9abe096a769c1c91da62d12762c26103751f560e487d51d8a3b4e0c28b329d8b07245a24b538d721a6e34d8500969713941c38b3c8fab0bbc4b981c90c2a178c58445f185aa1f522f1c065050e08c40b68099014a012c17385c30d22178c2f88e2703b62cb477a8267032e0afc0fe81e8954f1a842e082e692e7072459446059df6167616882d7125d093e44e897305b224020e4c59d030a093c5c3818503922a9c2ed86910c0a3b145d380b7044a096a553c16d016e062c0a381850c2a026404f8b2102962ae45b6804100f907260e4827f0f0f06147698bb88393061405b861502da029c052804b1bbe1e1c0a08b13161a17ac5888e8b0d22176c58a818b05f2051c0e4478782da377c05b804b00ca035c17389e50b86051c0a58691039216d42f18b5305f22a9c20b8b588b3b093c30a816d0b3a1e1c6ef8b4b162e2e7406b89e5028e052c554841716b92d2e0b6859d0f0e377c12780a5013e012c2b38231169607dc78980d705ce27942e0814702961a840e4862705fe0b6c15f8aa1082e2d3a789c615014a027c0fb814116262c442718b23095a394a5a5c78702da16746ef824f0c2a159c2b28b4b16262c34108816704c207225a5c56701ae27940a381c91597098417f47878b3a03f430a8187049e05b40258b0f16f6035c173878713ca170454f814702921a8456586271b6e3c245b9822d157f0afc16d459d81fa18540c385190a1a0abc12780b70b3a2c3c5bd8787153e2afc0a38149159636dc7848f13082e2d2a789c615161e2dec5b9822d03fa2de4032816d0096159c5ba82ff05723c4c5c48e710c0d3c4e05380a50926137a784c20f169538be72c8602957f185458780b702da029404f85d9057e2dcc0fd819f16951e1e30a8b0f00ca093c05b816d014a027c0a5818b0bb2176c15f869116e616ac0fb81fd005a01da2ecc0d700ca3c24099459d8c2a159c2b282870b3a05940b38e2f007e0bfc04c809f157e2d722cec2870b39093e177824f04fe0b943c382871c5e1676777861501fa061c2ec8437088616722ecc099013e00ac016807d1551167630a8b17016e05b402580550b3a1a842ec8f1303193ade052809f032a065c75b4eef81fa18540c383411e2a2f047778bbd068e2f0c78bc44b086d3c4e04c809f05a705240a58ad305a62aa2777c0a71d7538be30a827f05ca0a1c07e8187016e05b405381471dde06342ec86a10b3a38bc1a084371e2a2f042258bc3068e3c4a78ac341014e0d14789cebb17793bbe30a827f05ca03f477781869c5f159c2b2861502ce051c13f82e5050e2c5c07e80b7009601640ed8e2f1d213c262e486b30bae2e0e777818c8f0f0bbc127827f05ca02dc30a816d0096159c2b28b0f16f6019406b82d105ae2de43c3814702ca04cc07c811b0b96172448e8b830d421acc2e085d7020210040c647878c2a2c3c04c809f0f0e05240a58acb153e0b4e01f807c849f0bbc05b861502da012c16981c9161e019417385bd0b861ac434885a50b3216d46cf8095169602dc04c809f0096093c029802b005a2a7c20b807b16ea083c74e424f8c2a2c3c03282ef016e0264052824f16ea105c1338a9f03fa3bf60168f089b3f2e1c0c28b7b05e2367c5ba41c98c2a05b4053809f1bbe07245898141161a17ac2718b2306fa3a820e4c16d1bbe02dc025806505ce170c34885b50bc607245a94ddf816e076c1128dd88393012c0b682e70b861a442de86b10b4a07246ef8efc9e2311dc26f4efd816e0264052804b04ce07f47888efd0466138c7544f1180ca029404f8195000a07ec5508f09829601da77ec5b500ca05b404a85e3014e02940e6847709be3aa42698e81144a251c09687c49d532e6c2f58b709bbf012c0b682e70b861a442f885e30b6a019405b80a7013202940cb822b012a073423b826709be07f40f581e91d16134c15f8185178d072605b816d013202940258ddf00ca0b9c2de85c30d621a442cc85b50bc617c40e481db16a637041338d3f03fa2d3c0cb822b09c607ac04a81cd09a62dc25a9c16d014e02945a98197045602540e68e0308ee137c5d442d385de18542b3856502ce0b4c6ef80650ace159430a8167009605b46ef82e70b7a1ac42cc85c30d22178c0e481db0b821a842e580d7028e02940998e2f16a62e9c0f081850d5538be0528dc11a7e2db45a781851c5e2d720e4c0b702da029c052804b1bb2014c112822b046600145a981c91b8211dc26f8b9a9bbf02dc30a816d014a377c6ec822504562c4c6e08b109bbf185405281db1bbe2c4a169c615028e02dc07e816d014e027c0258b0f00ca035c17385c30b821a4435085b50b9604cc09a82d306fa2df2169c06502da14642868b87030a0abc5bd8eb505a60dd404a461582fe18547548b869d9308b41118b9c9d5318747848efd02fe05f40b68099014a027c0258bc5168a) (q (ReplayFast.packedGroup 6 0xd541e542d382da026404f814717322b3c3ea82d316651f5615f87d512552b3e5a38bc71b720afc0fe8139001a07a22dcc5b90129105e15f81998aaa12b4213894703da07bc2bb8198830f03f40b680a7014a061c0c28183082e2e0c5678e1b1ac63a5c75782bf1d9a17646fd4ecd960e0e8457d4e1b8c3a3a5c6db4b83970608b41178e97178d2e0e30e8b911d2e215a567c417030e060c30a80fd0c3a38640b680a7014a012c04a85b10d6617242f68d631d2e12ac5678133001a035c0f78e1b160d2b3e0c38417095616bc35885d5030a05b415f8b83166512ae2d986a10b8216bc35885d5030a03f430e8b91159e2caa20bc4ab0bbe105c6fdcef9168d105e0a3819b014e052c6fd83a11cc62abc20b8b629bf70db46da4db78b120e845cd44ab830e061407e861d0bbe12ac574c8571ded12ae0c381830bbe04b40a3861501fa187470c816d0132027c02580950b5e16c42d986b10d661a842cc85d50bda170456f8d6309562d1c59c84ad03da01d40fe8081152d12ae095812d028e060c0c2819b02da012c2aa814b15d23bc417383d304fe10dc22181931b6e37ec25284ab095a0a0c5df4dfb8c2a03f430e8e19009607bc75a80051dde01526dbc27f0aaa2f1c6da8eb5095e129c1414ae99522105c5744adf8c2a03f430e8e1902da012c04a85b30d4217040528aef05ce09fc76641878c2a03f430e8e1902da012c5cc8f0f1b6e061c2ef8491045e02542d785b30d621a842ea85c115be2c146fd8b4495bf185407e861d1c323c3c0b6804b173236dc0c385df092208bc04a85b10d6617b40a3812d15bd36de07e8f0f0c3a2e6430a8e1902da012c0c08bc5057e08b404a8db70b621acc2e485ed0bbe04cc00681ef0faa2fba6dbc14701fa18745cc8181178a08b415f86151c3205b402580950b621acc2f685df17de2b7e5a28d630292052c5ef8adf157212b46db81fd03d93bde5c8822f178d37ee0c58dfb05cd3bce06b8b049de3012c0804ee58132027c03e8ab89da7075c133827f05de0b6a75fc2ef04cd3a0607e861d0c2a39fe0a08e359d422c8a1bcc4ad06f1372e04c809f00f92d3e15e8d36959f185407e861d162205b4025818315de0b9c2ec8aa385a2062a42bc22d1e01164e13f81d0851737fc5dc419b81fa0a2c0cd8b9d1dee36ba0cdc0fd0516029c05285931c063a5c5d44199833606642638d3686ef08b415f800f002204e41bb81ee8b27185407e861d1c320a2c5c5822d02da012c04a85b30d42170430a828b162603f430e8b8b057e05b402585670ac62cb45d3818315e2035c07f85d904fe051c0a4814b159e2a8c2c982171b6d0a2e07e8ef710ae03f46d78b33051603f430e8daf10ae18542b38b4716122cac17f82bf1cfe2422145c857168e012c30a80fd10ae36bc30e81c916662d3c73f8b2a85070a2c1418d36969f38643168b2b02da0afc5a785ed0d6616c477c8094969f07b412887ea90af03f430e80a50ace158c2ef8daf05fe072442b8217158f067454dc48903a5215e30a80fd0c3a38640b6804b1c6a2a6c0c1802d158e07fc42b8b1715ee3bbc0a5854a90af0bc44228ebf0c0e215c26a8b22958f159c2b2861500e6059c0c180fd0c3a05b45888b9115de052c17880d70bb2279416c8790953703f430e861502da026471a81831b962ba45ae8b0d15362b1c5a782bf0bb1372e07e80a51b9538d60528dcb16d9389e2d78094908b0bc415f88449b9706740e9848d0369177e77b80fc83933b241138b9081fb07245c380a50bbe072404f804b01fa2d1405b8e2709c62e9c1788efb032a065c6e54e278bbe07240ed84e3174d372e0fd8b9892e7138c58940fd81fa06040e48bc48bbf03f40c085df0c4f189c119823516f5189e5c48231178d177e0e48bef0bbe03f40c081c90c2a2e1c5e28b210c4e2e6415f897315c70e8478649738c4e2e640cb8615164201940b6804b012a16c435985ed03de1f562568f0c8c4f029404f85e383f60a260cf8b6c85030a241408d368bbf07242d6c0b7168903f60e480fd16090b766e581c6839303f40c18aed0392076c57884e30c2a2b8c0c28af715d217ac57782bf05ba01941188ae5016e05b402585ad160e07bc2f686b31ac616c457d83a1012916b60c180fd15da07240ed8af109c62c1c57485eb15de12b46b18afa839303f40c18aed030a2bdc57285190a1a0abc0e48eb50c0a0b7430a8ae300ca08c405b816d014e012c2d685e50cca16dc04a83751cc62bea2d6c231038a0b4416b87ee839303f40c18aed05ba18545718065030a2bdc1188ae5016e146428682af02da029c052804b0392071c23b85ad09be2bc45838d6315f60e8404a85af0b621ac435985a50bda178c57782bf095a07ba2d6c2dd0c2a2b8c0328ae5016e2bdc0b6804b0ace093417f8ebd1df62c1c2698ef285bb029404f8195032e07ec57741c9809603f40c1818515ee18545718aed15ca02dc0e482310bbe1ac42ff82dd04b63a4216ec18301fa2b9405b861515c60194576818515ee08c40b6804b0bca19942db80950bc21a8431385ef0b5a178c5778197057e0b740f784d509c62c1a2f1c61503062b8c0328ae5016e029404f81f71b8207f477e8a9083930194118816d014e029404f8e350bca177c2f086650d621a842db85ff0c4e025416d82bf15de07ec0fb802703fa0e0412a8afb15e2) (ReplayFast.packedGroup 6 0x2e3e2f18bbe95eb187409580fd08821f565cc87d517dd182e00382390c3a03f430582cf05da37fc77c827f05460ecc248806500962e3c11780950b661a842e082e715e92cc6130807e8c17182c1d883708c17182c1d88bc48c17001c30e84e315d20194025809502562f5430582bf125624bc26884891251182e1d88b9886e305dc5e2400781fa001c1b8860b09c608ec24883a11c9a357c42e8bde8c170e6c220830486e3182c00380fd08820dc2144c28917312b8e07e823b05d20be4598460b800e03f411d82e905f2182c0b78b308c172b8c0038491047603f417482f916f203f4003823b05d20be41778065009608cc04a85af0d622cc45ac85d50c16062a6e2ce2101292b8e1da8371000d18fe1158dc48bc701bc7898744800f001c2f184e91781178e07e85e3073611042718ae317dd178e57b8b87000e178c27186270256358c31f8ea9057e3c144954ea981fa2f8c5cc80cd09b918fe0bb8065009602542d886b30bda17240958be51d52033415f81970e1604dc0f48075028e07f40408aba8bc7001c1d28be286ef18fc1dd4007800e03f41bb844089bb01bc11b80aa86ef0ec4003c305000e2f12182c39d1e19001e00384e30c4e358c0328177009602542d886b30c7204ac1bb830509ba178c5f7430586820c1419b43778b621acc2e485af0d6216640bb812b00ca012c78c82bf06ee04e278ccd6309b93c5613180aa800f001c5e24f11870e2aa2003c39b0256019402581770766189c04a85b10d6618e46b18bd5000e13742f1c37917bd13765ef8b99025e12aa003c04b02560ecc1cd806502ee189c04a8bd50b621acc2e48b87000e0d042db86650d2616cc35085e1060a003c0088139067611dc0e682d909b9001e6b185b10d6618e400385e317ab16c435985c902ee0274051812b00ca36d475482bf07060e1c09b8bd51576051c021807c8bc70e6c05480a3025601942f18bdf06f22e62003c5af0d6216640034f0f804a0dfa780c387153d3bf61d380aa9be72f1c12480fd1be52b3e1248ace9df304a40b78e5b16660a8c1764ef780e20e02778c22904662dd2777c2871d3712b44494e81956604bc5cb41998bda0662098c17700ca04c2003c04b000d066615f822d00ca0662737c5771a6d38fe1da8e1d848e3a5a70dc3a7076a2f921bec071075a0df270bc0fd088137061d38440825704ac57bc0fd10b91fae1438dd88b5b089c1188b748b03090c567441781fa0a2e1da84408263035c1438e6e8257358c2d6812a825f08dc6e0412b82622fbc5ef83a102562f141448b99095a04bc5c3828b1b5d04be0988bef05122e64032812906e22e9c0ed8581025e1faa1b8c0fd04762bdc174428980de09042f1412b82622fbc1d08065009605dc11a80950b621acc2f6812b0c3a105c5cc412b82622fbc1d0806502ee012c11a80950b621acc2f68b8702562e6425682bf032e07ba095cb8702622fbc1d0806502ee012c11a809502562e9c0ed806f046a36f40fe828903f104ae03785b10d66160c2d786b10b4a019402582371b8207dc0fd8ab903fa0654016807706e204ac009406180c22de26afc0711abd37ee1d18e629abf0e8c06680aa978f12445e34bd380e202a41be45d98ac613aa140c0b7167108060ed858082630b4c2708bdf084e04c4032804b0aaa2f8c05d839d0bb2088411e82470492090c5d38b87178a2e640ed819702ee02542d885b30d661a842f685e11b7a07bc6e28201095e0a022ecc5d9159d2e0e0b78b4495bf076c5c14acf8906137a2eccbdf17c6028c04e8adf178a178c5cc8acf0bb238725c1cd5f1b892b3e07e82e917be02ec098806500962b3c1118ba715ef0be45dc4acf873a2b3a56fc09d01460e7405d813100ca012c0bb85e3173208b4567c0950b621acc2f6837307060e1c0f68bd3157207f471f419b83360252422caaf0436177e0ff884486df159c2b1806f03ee07ec055819f06dd0dde0018054826304b409885df159e09241bb8bc4959f2c1407e8377178a0bb4174827f05de18564f28b448bbf0ddc5e282490bb33a6c5dc44ab870e2ae21bbc2bf173201bc12185e286df031c10f42d380e20ebc1be419b8b66396402b418789120cf207ec187016e02bc54b80fd01722cb4593819d0422385a0c3c0fd014e02940c38d631d2e3a020c3c1870c2a03f430e8e1902da029c052804b033606140c18b830bbe0b4c6b1836f06ee172435985b1012a3b3475782bf125e24ac2ec84d5168d0dde09a813701ae0afc57b436f814a029c07e81851706185430e8e1902da012c6db84ab01290b4e2ef819b030a061c16983771ac63abc15f892f125613541b78db486ef0b4c2ef80a5014e03f40cd81851706060c0c386150c3a38640b68099009602542d785b10d621acc2cc85c90bda18e45678d6306ee035c09c82bf177e3bbc1bc8007800e01521bbcaf715f60ddc1bc42d38bbe029405380fd033606145c181830c3a36dc56f419b81fa187416985df014a029c5c18491045e066c6ff8b8e85a7177c07e819b1e1e061c30a861d1c3205b4025809505a637fc2488dfb1ac6185407e861d1c3205b402580950b621acc31c85af0d6216640c38e1b06f22ec270dc0a700960c140038337068201526fdc0fd0c3a2e3a169c5b10d6618e42f685c91c3205b41698137026a003c5cc82bf178e358c1bc8bbe9b73)))) (q (q (ReplayFast.packedGroup 6 0xec400784e30c4e02ec05480a301fa105c6e38145004603440fd8d6302570e6c0038141009604ac03380950b661a842e08581095a2df41af8afa8b03012c583835f171104ae1cd80a90146012c0958b7315de01a414380951c4639e220bc00702822c8c6b18ea1163604bc1c38a9286f305e45838afb06df12b4577435f850e03fa182c5eb16190a260038b2084ab08c45b9413780da376c0a280df026e02aa09cc0b701762cf203fc3b5075e01fc5ef4137818a05aa049c00701fa2c5c5c8806d012504ae00380fd16362e54049ce2b028901fe00383730281003e0bc8b051b8e2c82003c007016e02e4596800f000e02dc571400f800e02e405b8b2d0256001c05c80af0176003c2748ba117822f9474082bf12562f8c2568bd9075a2bd2007c00f09ca001c030c0b9016e2cb2007c007017602bc05c80ad01fa2e84559823d00d63aa40554007825603f4003800f0736024c030807f092236bc03d81391ce20c146db81db026d018600780070256159c030807f00f6095415f892b125e135417f8b4705e2240212ac00f00fe358c757407f89c201fa127c441178901fe03f80fd1c99089e302824e80c3003c003812b01fa018403d81870742217478641878ace2f1c5cd806f06be2e2417f8b4703b60bc43f94139801e01fc5f283a11ac62f6203dce03175101860078011082e2e62008c39b0b01003e003812b044e003c03d84911b5e1d2c0088061026f012c02887e9105620a426881e5095a3a12008c007001e01ec6d7874b0922089c03f812b00ca04a407e804b002204dc1828b7303b620ac41484d10b12392470a80950b0a36f209bc07f044e003c00883a7051100465cb8241002101ee03f807b09c22dfc7548e1c80f7089c03d822301fa003c041c24905da09fc17482ef00962b7a03dc00f0492089c03f84e1002303f4176827f05d20bbc0258b9700de0d7c0dd81fb16fe07f40ca81db044a37d2007c22700fe001c095806501fa012c1b780830c3a072404a85b10d6617242f6863900f604dc5c78bc1178e358c5df85e3095a0de40078011026a07ac0a381fd03fe2aa40638080826f01fc041861d02562e5c78c80db86ae061a06cc60505fe093a03dc07f06de01940258227000e020c30e81c9012a16c435985ed0b92091c06d807b01b22f0203dc07f0256019415f870b027204dc00680d5028e07a40fe81ff09c22b6c5598b671c3a011404e807a81b7091c30e8b9701b30ea474b408380fe0dbc113812b00ca012c06d8627012a16bc2d885b30d621acc35085990b9218e42f0808301b22f045bd8bc71ac6076c5df8e3306f211dc183843b17790366095807f03c23c6415f892b1cc6036473a8b8881b30dbc032812b057e04e4001804b03b6014a041c07f06de019402580db0c4e02542d786b10b32089c0418bc11e262dec5c881db01b210ec5de80310d35036603784770b39020e0418af7170d020e1b780650096036c31380950b5e1ac42ff82270256076c305806f01b209540548477010620ac268892b05aa096a041c22703b6019402580950b5e1ac42cc80830d37015c1a0833c8c17036c6ff425580de02542d786b10bfe371416e827f032a18140fc81fd04a9036603780d9044d167616e819503f207f46de40d983f603640fb436f82ee05bc59940db86de1384113807f02562dfc06d8bc086df1384113807f16fe2e5c5e0823100de090c0fd81f702ee03660ca81fd01b10c16120836e844f001c03f8ba1174e0e9c70b407f80fe0e7c1ce8305082e36d206dc1db0c1501fe1db80070ac601fc275406183b60182041c065009602542d886b30b9204ac0158003000a00b409a80d91576051c0fe808281b3019402580950b661a842f0812b03b636fc2ce81c480ff01fc1d98ace80ff01fc050c3b31c3901fe07e83b317aa1a6c1d98065009603645bd858103b608945c8848309be028404d8dbd03fa07fc5548b5d008201fa06cc69b099e04ac032804b0aaa089c04a85b10d6617245c982bf125624bc09c80db01b2120c494845b0a6611e45a9867c97271a6c11383b30b023a742418341068a0ce41848b928d37133c003812b00ca012c2aa8b9d02ee358c1d98581173e38745c586ab0b5a24ac4978483012a12bc49485b10a661acc23c85c90cfa04e435c80db01b21a6a74ec065009602542d986a10bc216c435985c90b5e1ac42ff859902562dcc5c881db00ae000c0028139038a0b4412d474b8c4e3bc424847459d3a08ac5ba460b857e1fa2003c12b01fa001c30e82390c160e6c36b8e971bfe2f1c1d08af5019a02ac3a584d50e8937fe09580fd171f21743ea4af59cc62f6236bc39b073e0e7470e8db48c17001c11c80fd1bfe182c00382390c3a04ac032812901fa012c2b3856515ea0ba417682ef04fe0a8c78d8e9709223c7411780950b661a842e08b8f019a357c055806b0e8a059c25686d71672052c5574f1d81fa2e5c5958aef019a035c05589e500d6052c5504f1b80ca012c77c8f05045e02542d986a10b820e945c7c04b05ce2bfa57ac60b000e08e430e812b01fa3c6474b8af517822f1c0668d5f171e02aa78cc3b107661f54789c3a517813c161d983a517c93be61d28b969d530ed41d48be29c4312a42518d369bff05dc77c4bd588820dc2305cbd5000e182c6ff8e1717712f56305800701fa387457a885d1789) (q (ReplayFast.packedGroup 6 0x1fe72384e310ba03f40308bc510ba04dc70c81391e1a0afc42e83a1095a1c3c4958199168a1acc2d88095016202fc55c8e4d06b201fa09cc85d17dd04de71a862c825704445d840fd800e217454240a382222ee2049cbd9017e2ce2047cbc1017e2cca043c00714ba02fc53e40839c7201f203fc0371a890186030822d04562dea030c2551721003e1b98226800f03f400780610106091417482ed05de09fc151800700fe396c04383ad026d01fe03f8007801e020c07e824505da0a6417485670606023c007808301fa091417682a304fe0ba4177861d026e001c04383b50921023e007808301fa091417682a30c3a018470f8e3f082d020e6b1800f01fa020c0368145004638a40418dc7001e023c248800780c2001c0a08e87095a3a32047c00f01fa092417482ed05de09fc145808780da03f40a280d11bb6051c6e386151609020e0498061010e023c007800701fa012c5878b1303b6020c03781bb048207ec0fe82e905da06546fe4083800e0184043808f001e03f420b8083162101866b1800f000e050407e80a30c3a091417482ed05de09fc151812b02720a04100806d1bb60514030814701a213942c084ad092104ae00780a301fa091417682990c3a04ac0f180fd001e0bb40288b1e83c7003c07e82e9000e050420b8b110446079c0f18b13060a099413086e88257003c05180fd048a0bb414c82e90ace0a24181806d01fa051406880231bb6051c007824505da0a8c13f82e905de187402581370b0202741cd80671bca02540958ae48513003c05180fd048a0bb414c80071629028e00785190a1a028c1008dc700c2093e0de8e8305f20aaa100c0b7000e2c22051c00f01fa146428680a304420ba417682ef04fe08040368dc71bb6051415581470046034417c81fb0e8a1602100c00f01fa08841748007161e089475c8b128147003c07e824f00da05140118e290146024c00780070282012c0288201092218141d08e7109a613542c481db0fde07946b0420181460e6c14440a3849e003c1af82410146019c0348b948147001c0a08093001e093c1af824104921814248804b012a16bc3588599014612b41008b7c86bf01b407e814501a2008c6ed81471b8e003c02582e905da07ec177827f0b02019c04a85af0b661ac435085d50b82062c07f8ae4849f024c00782cf000e2c4c58d8b0f049e0e846f9424f83b6001c58d8069001e03f402580951b6616cc20b8b110d4209242f08e5505d9024e007800701fa1464286823b05d20bb417c88210555003e00380fd001e2c5c0368145004a0e04003800f0282024c5bd861d172212b45e381879c7e2f12095c04b0b661a842e0859301fd024e003800f0fba024c0b88b328127024c0078b9d000e2c5c03680fd028a037c56980611c5a166435885af044a01a402580950736093a007c093001e01fe169807101fa01fc787814480ff001c07e807f08822c8203fc5631d1d003e003814100fe003c30e84171b8e0de403f800f0c3a105c03680fd028a037c06880250046024c0308dc710ae012c0958afb15ae2e540178067030e02541cd844117bd061e02585af0b661ac435085990b82015407f834104fe061a095c07f001e187420b806d01fa051406f80d1004a008c04980611b8e215c0258069025602541cd83a11b8504ae00381410c3a012c2d785b30d621a842cc85c1025612b45668e79005e09fc02a8341030f07440548336825716bc358859900962b84017805500f70d04244833a801f001c07e800f012601fc313869b00c2371c03d84851c0101ee03f862701261a6c0368dc700c203f40a2802301a204ac00381410b0a07841af807b07420dd40c3435f9d5607f4034806d01fa05140688ddb028e01846e3804b012a16bc2d986b10d4216942e0835f0bc63c0c03b8f09153d178e03485e286bf012c578835f16e916162c28e1717dd1a6e00380fd1646105c5898b1b161e01a41d0869b001f2174007469b8172012c04a85af0d6216642ff81db017201bc34d802303f207f412b469b80de001c0258053161a00ac018819f00520c2458c463985e2062a305cb99095a2fba1b7c36f160d18165cf8b8b095a2ea22f1c1fd03b6012c6de412b815207ec095407f80fe0a26144806d01fa0514012859d89060cfa144c0fd08820a22242cb7d15f6076c3f540a380da03f40a280df17162b347168b7280ff02a405180fd0b3a0514011807f039312140e940d99d9207245c5407f812616746e385190a1a0abc2b3807f01b116760038305876a2c82049c007028203f42718305162e2f1c0368145004a024c2568381977e0e041d68bc481270c1404982371721161603680fd028a03446e380070282012c03483a1095a2dcc577828701fe170c34885b5012a02dc5954305860a03f42208305000e03f42c28071070200945f58b208b0b138c1828007028203f41448137046e3c1c5cc41378ace159409b4417800e39fa182c0070282105c182861d1e0a3be42568d63074a2f622c0caef13ca2caa182c417060a02a40518007028203f41d38e1b075a2c745ec8145095a008c0fd8b96860b105c05480fd060a357c5f14305800e003c27186270152028c0a080fd060a371c0a2802301a207ec09580b7173239f45a34305800e050459183051d41105e05480a309c603f42c08417028a008c54d4581800e) (ReplayFast.packedGroup 6 0x1fc58b85ad1626159c17f8b09037604c42ec41e7830621720ddcb17161e06ec1ce8131163906ee03480bd02e6013c04a85b50d2218a42d786b10bfe0bc477f860703fa06ec588806f1a6906ee0038a590c5a07940ff82db152607040618e11120d04c60038a590196381c5864011802201fc5df8065166605bc0988eaf17562e7459980bd16f6013c11280950b621acc2f68bc7000e29c42ec80cb06d2079c02f8b91002a06ea0f3c225000e29c42b38565032e12b40f581fd03fe2aa41af8e3c8377032c2b3856306d2381c02f8019006e087c0fc4131800e29c45e28131019606ec20b41e38486137a0ddc3c3086d064601d805e82630ed40038a7117821104052809909be384478840a3857e12aa008c01100fe16b40bb80650ace146428682ff0146027c052813116fa2e7c5f08b39009e0bc405e8bdf03060abc57d8ebd050e221445482bf09aa2e5477a86068263028c052809f0ace01fc17f80110322060c09881f703ce083c59381fd0a3214341578227084e16b40bb80650aaa078c17880bd1d7a0dd45b884a909460804576828303750806027860683c7146428682af044e109c5ba8ba91d2206ec69d8eb48377089c213855505023af2098c5190a1a0abc2b382ff0b5a06ec0988b2916562d1c5728287060904c6113842702ee01942aa82f1017a3af41ba836f009a02542da86910c52078c25684a909462dcc1438131110a22a429a8b4e83c705dc5c48b9b050e2afa0ddc6050d5637a20c8c07f04022e9a051c56700fe0bfc00885ad02ee01940518b7d173e2f8459c804f05e206ec5ef8191051211020c8cb9f167202f403285670aca2abc0b381e7029602a43c8878d087a1354221819083772ce40038a790ace0bfc2b1824b025601ac06181e317bd028e03f8011014606ec10042818952128c4428281115106ee220856303750a26027806f01520e9c0fb81fd041e38145b3420180fe00441008255018600dc6a385d88403159c17f856502ce2d142aa82f117de2ae409cc14b0f121dfc3c881390f19079e03785670ac637ac0fb41e3815606ee1d384ea814721745d3401180fe028c037824303f6067c0ca80190022026405384df0376383c0038a6514ba398473b804f05e23bea0ddc019000e383c53540118ac6159c037824303ee07ec0cf821f03fa16b40bb8065000e00445b683b50156030c535800714ca29747308e77009e0bc46df40a380fe028c0dd800714f2029c05284df0132159c17f8b391c2204aa0ddc0a3014e029426f809900fe159c28c850d05fe06ec0c182af03c6079c15f8e11000e29945358a5d14aa0bc4143888483cf13840f341e38a3214340518099014e029426f81bb03060abc27081e28377159c03f82ff04aa384410040a381460a2c5ef412b972a2e7c2b385631089028e03f856705fe028c5b98b751652030615f82f112120dcc48040a381820ea4220804f0ace01fc17f85ad02ee019412a8b99057e2e9c0958b4505e202f44848375012a16d43488629157e028c0dd412b8ace0bfc28c850d0256089c08882ae8403159c2b1821b17322e9c5a285df15710306060828b170d07a61ce8e6c8257159c28c850d054e0bec11340c180fe04ac2d682010516030c027817700ca2e6415f8197018216c435985c90bda07a40fe8e3d0512051c779813281832f8c1ce8095018202fc596428981863912100c28b040104ae145825480ff01fc04f80a502562c6c1448137025e07ec54980190703001c52c838b070e2c646a08b1c851309344b9412b80fe029404f8007025629c4144838117210a26095807f000e29c404c828906b2001c538841780be00ec5ae428980fe04ac5bd8bbf09c62f1c2568eaf0c4e3adc027800714e201940b68099013e023c04a85b10d6617b40f581fd1c1a03f20a2c0371b9504ae03f80a5013e001c28c850d09c6189c0a28a7916fa04ac1578afb050e0a241c08b9485132df40278be100ca05b415f8197112e224c26a84d1039a1794274866501261fda095c145000e04ac53c414580fe029404f85670aca14642868289055e051409781fb02ce0af40038a6514aa2974526828702961de41b98774828b01fc28c850d05120abc2718099028a105c1ac8141090912ae2568de8890b146428682af028a159c2b28167090a0afc25584ad1d6a1e0c4848e6b1d2912ae5c48b4715762c1c143814b0ed912162aa8b9b16e62a845778b2b050e052c3ba876d0ef204e43be4417828a02640f1803705450a26271807f014a027c0c1828904aa0d6471d8485003200dc0fd8416890b026402f441797320afc5f78b45157212b40a58782851301fc0c184e30c4e05b4052809f04aa0a241c0c2bd03f50a260328b99057e2fbc3ea8b4517c60e842568199017e1acc2d8870f0129079e04c80070aca29a401b843700be107c22941e386f20afc14481e7050e078a1bccb97070e2a821afc11702c90c1615f8e9a828b001c53482bf02890a2644983731115078e7808b7e80ff01fc037823703f604bc14481e3057b032400c82a386ba017a144c0cd074a02aa140c2bd1cdd09960668efc84ab001c542420189562f8a0f3caff070e2a420f1c00714f2001c53e8387149901fe03f84e3026e21741b841bb960a0a1c5c34145800e299452a8eef1511050601b805e82730af421385771c4103f65df8f111781))) (q (q (ReplayFast.packedGroup 6 0x3c11d82f905d2159c2b2835f028902160538e5b016a159c2b28167010a045c3618e950b7a170c35886910baa16d4745818b1b3e025203fc00701450186007823b05f20ba40c28e09160900461c68d26801f01fc5d8801100c201fc09485190a1a371c154813b0ace0bec0078baa80ff0044003812b00fe29c408b811d17863b5c00881290fba2ccc0308b9d177e001c53880c102e2013430e80d90ace15940988dda80ff0044003807f14f2045c08e809302fe2f7a049c00714f203042b385651bb605ac061805f077a2f7a03fc0610256187406c801100fe045c08e809302d202940bf8f0b168a05e45d380bd05e20134034806d030e050c0a38de0830f0134034802301a2074413f80ff0b861a442da8095017a2e9a0b4c01100c2159c30e80d900fe030403685651bb605ac061805f030e05a41de8b44830f0e6c055824706b206620b4c0111bb6051c030861d01b201fc0498179009a01a40b480bd05e237820b4c0110182159c2b28ddb02d6030c02f8061077a2e9a049c06900c2187406c856705fe00446e38ae515e20bc40b4809301423b320b4c61d0e3a02841b7407f9b8e001c5358e6114aa29740bc82f100fe001c6e38a55009a01a46ed81470316176c34885b5012a0e6c2208a84825701840088dc70252001c09587dd14e22efc5ce80c1022e04740b48ed71bb505a62b28bc316662dec112800714e205c405a85670263051c0b580c300be04c41b48bc0826302f403481e9088a1b6c2d7412b8022371c05a85190a1a0abc2b3806105fe001c2b285050a2e04ac53c8b7d173e3a3459c8afb0182045c14380bd05e22b5c047811d0b7a0fc45ed86b1113217541ee8193179611146a08bd8825700440308dc70a321434157856705fe089c09483730275024e6e38ae515e205cc05e82f1012a16bc35885d50316051c582817f1bb5023e06980fe80c301840088093177e2eac11c808f02562f12047c1290fba001c53880c10192045c56980d3023a2f0c02f8341166605c45e0808f073a11140988eed00463b62098c04d04fe03fc2de86b106ed024e03080111b8e1464286809305523bb40118beb02fe2ee2049c01100c2024c776802317d605fc094813b17be1874271860a814729a427184ad1511024e030861d0022371c13f80a30192030402f811702623a345ca8afb15ae08b402680d301fe170c34885b506d2371c57d804d0c3a2e540338e8d01262f6436b80948263028c06480110182017c1b4806900c208e405180c9002203041588ee303fa045c08e805f04fe18746e3856508a6138c57481991c1e0d940e98131032a10dc026817902d219942f9860b03d62e6209cc0250665028e0518010825701b40bf82648147001c542817f1d9e2982043c00714dd01860088087177e001c538806d0ace1594030812f046e07ec011814302d6045c5d5406180d22ccc09487dd02e22dec6e380b50a321434157813b00c22e4425684a7095e2f1c2728bc1011e0e7404a85b30d4217045d58171000e29c42aa8117023a2b4c5e180d301fe0404142828d07f234da043c0111b8e146428682af010e04a409d806d0ace1594051812f046e04e2051c0111b8e146428682af09c6189c2b380a305fa04aa060c039018104ae094812b0275028e04380c9022e028c6a380c180da159c2b28b368147021c08b80c9014600dc02f80c1019200dc0368b308147159c2b2816b1bb605fc0b681290276371c03685670aca028c0b5814301a22f7c05a806906de066404a85b30d42170407f828716e612b45c441698b6e171404a80ff01a62b0c05f8ada827307ec011814302d639ac08b812a82632bfc1c18af88257003c5d840c1893e0ae205ac04d009e2bb2043c129027601b40038a7909c62a242568a69046e07ec0118beb00ff05fc54240118022187403f80a1026d01fe008861d000e159c2b1807f010e29c45df8b9d1722061c5e384ad0262032c05a805f007200ec01b8169042e399c74a8768816b001c1b48a70810f159c03f82ff00221874003808714f22e7c59c8b9502560bc415f8037018624344848bdf1c7e2f842688e0f120d021e008807f0ace0bfc04380b5026204e404382bf018206ee0658d46828306740dc41398196159c17f861d17162e6c59582f106b2050459585670aca15540b38139154106661ce83a117c904c603f80b50bb103f604c809d0881030601c803702d23a543c083730f0502d60508010810f18740038a6914d6030452e407f89d201fc5df800714e203245e080fd006e017c1b28383177901fe274807f010e06640038a79019200442718be10c3a2e540bb8ae9047238645ec8093073e025405a8130833301340f38afa8263032411c85b10b6a1acc34885ed0c520aec0988ee6816b001c53c819503a62d8c01d8e0e810f004430e8e1909c602d40434131857e03240bb823905de098455f8ed304fe383c00c8eec816b08e415e8a9a810f05dc30e8ae9000e2a2453483a1095a0afc495870f03321acc2d8809509d2021a051c085167a02d454b4085817e02c4559407f978a2f7c1b880110472187470c84e310ae0954064807f04ce07f40dd8bb9026202145f78b99095a0afc05181ed04fe0a742f78aa7160906ee1d08bee8263187442b83711c322fbc5cc84ad057e1c3c5dd81ec80ff159c17e8b6d05623722008c0111636) (ReplayFast.packedGroup 6 0x9da350c3f706bd1a7e07883e48d3b12f432b469b8c9219c423384fb07bd1a6616a82c4896b130435a838d09690a4613582d7052112de17383f1096d1a5e0328067058d1a5633384468d2714ac1fb86ad0a8d1a4629585468d170904174468584ba3c52340c0f9044d19fe07881528cf71214103467587e20b9a339c673097e1d5a339c7570ab20194034806706be1ad420b838d096e13ec21787408cdb046c0b2466b86de13b42a3466584c213aa163c26d058d195e03480670cad1986774854682a30194031818902a10f261d383c90155195e22c84b68cab0f44217464f84823ab2322c01703650d3e184834f066d190e0218df88c7f01140dc463d80660134058863b011e384c2d2463b829e01da31bc525037118d6219816a8c67107c22845ed80ee17b40c6462d819200f46a145878456065c2c3462b80863972314c4350ae9189e14b82a10c4b0c5418985208c33019c11688f48c2b37540e34613874a0ce2305c5010cba10a2302c3d1085117fe04982048bfb0d2402a85a306f20eea2fdc0a9079517e601f8df88be708ec0c282648bcb06142f245ef81ba042a2f6c5a70bad17961248d488bc70ec419e45e18612177e1d883368bb709b416045d986ae0cda2e9c3a5066d1736222818c8b930d4419b40139aae004a2e3c3a50795170e013832e8b83148c2ba4439830a10e22dec309067d16de23b833e8b6b01046fc45b3857a18222b8c0371bf10866253836e842b08642b882148b63354423645af87f20afa2d6c0410b27031c6fc458b80ee16a472c80528b13031c72e433186120cc22c3c0770dfa07aa187c36f094e0bd2186c30f061a14822c2cd2b0aa90ab61af8427088d0a96152851305590b7602782dc8b07013c6e245818aae3942030c22d00c10aee03382ba8a97018c2a5408f82e2023a2bfc1711bbd15ee2ae8e888af315747534577808a06ca2b0c5571b15015e025805680a7012c02940558096015202cc04b00b112e62ac84b8896b156425a44b78ab212da259c559096512c62ac84b0885b156c21644298ab610a2099c0650265071602781c483d7019c0f5413580ca04d203bc06300ed073602781cc838f013c0e341cb809e072a081c04d02050406026810081ff013407f45558aae15e2160c55d058110be2ad842e8857156c21542c78aba0b1a162c55d05890b0e2ae82c28aa7155c2bd45058aae15fa280c6a90d391396354867e89ab1aa432a44d38d521862257c6a90ce50c1635c830489571ae42fc428d8d420a32254c6b11c4d129e31a8632894718d431244918c6a184a242c6350bf911d631a85d2884f19b433544178cda19821fcc66d0cad0fde336864e87eb19b431e43f38cda18da1f8c6970d150fbe34b8680877b1a5c31d43a98d2e19d215ec6c505790e36362868487031b1433d437f8c561a521bcc62b0c890dde332869286e31a442ed428b8d660a2a1b7c6c10ac10d7e35f8560860b1adc2b042e78d7a158216dc6bb0ac10afe34f8500857b1a6428040138b16004a146c58700250a2e2c180128513013c31f428581ae01346fb4283886a360a04fc16f013d036e1d280da83bb156c0ee42818aae3aca0f9c06f03e5093e038837e83f701bc0fd41f580de07d20fbc06f03ed092e0378d3283f301bc0fc42278a4e0fc2040c06b01010806292847483ff149c1fb41ef8a4e0fca0f6c52707dd07a629383f483cf148c2a9413f80da04fa09ec06d0279050e036814280230dac0084199862235320c3c03b1a8905a60658e06800f001c5444163800e2a020b0c00714f105160038a748277001c5354137800e29a2098c00714c904be0038a608257001c52e40d9800e2952060c00714a102d60038a588147001c538409f80ca03540a48132812b081c049c60f0d2e17ea041c2c9042d01fe0b1857302c101860338177057e0184099407d8bde1a842e08177009e0a1c173406183de190c2e64011801e146428680111b8e093a008c011001e08ec3c382ec8023003c11d85190a1a0044155818105d23b1403e800f0476143428c80110556060417482cf00fe01842b3856502ce15540868e950f8a09843b484c71c9e1f0c0898d9080ff143428c82ab019201ac01b85670aca020a030c00f0a1a146400882ab030221740308137152613941c38b1c80c3003c11d850d0a320044155818105d201fc5a285670aca059c5cc8061157101fe007807f16562a5c2568b4b092101fe007807d0a1a146400882ab030208ec0648b8300d22e1c5cc8ab9009e08ac0a580b11bc901f6008808680c3052c13086d30da1004613f800f04760b3c2b385650aaa0be4174809f030a0184008812f130e059c00c82551d26045c74a87c50f863b941c68e4e802309fc030800f04760be41748099013e159c2b2807f002200dc08b816500f90046007823b05f20ba404c8267030a093416785670aca15542b18167043a00ec08b8e950f1a0044772407f801e08ec17c82e9030a0952030c061001e08ec17c82e9030a027c7048e5b016a159c2b2807f025e261c0b3801904aa045c3618e950b821a842e5809307022a4a049c06901ae0dcc09a40858d62171a03fc00f04760be4174818500fe0214049822b170d024e0078b7304661244272809306f10216007823b05f20ba4704807f00c206140348b99095a12442728093010a2cf41c38a968127)) (q (ReplayFast.packedGroup 6 0xc66013801b06312fd622d84d109612fce22c85590b611aa6354836e90eb130c2638874951303b45444b07898e2db218cc31906162c1a5f7c20109360cb25f2c0f115112f8e1358276861f06241874b7586462c4a544ca8916e92f8625f8590971f0e8c5c74bdf8aae14ac2618eea97770f3c3ee4a2d977628b25edc3231ac92f6619184c30d410c5e18b8ef697ab156425f8304979715645e3c459097a2f166a884689787092427549ef881227ba4fbc413081627da5b1c52f16c51bd601180250dea07ea5d4c0a5014e2ea25e0c24102fa0ba234ac65b0d292efe065805e977b10244de4bbb880228025d8c53705ae154a2edcd7b0bb514062ac845b0a6614025d5c3f70ced19ee35a84b71aea19ea5d4c65703f52e9e2028411133516ce13585b314a12dd62a386a51b3619245ba4ba191320f825cfced50a992e762ab8b8695cb0c1416d86a51ae22b942a44b9b831205524c5c4090826262a5cbc2cf1d452e4e02481b89723006c0dc4b8f875e13aa595cb2b02492e2e6b5854c858f0b1c6bd8eb08a03140425cc45b09a212e25c4c3ff03cd1946328849114a11a260d882008a0314043444b87860a1a9474f44b78ab212da2bdc2d50af52e0e2958d3096ff03c41f2889904f92df6206840f0802267249cc93309a224e25b8c559097a2dc25bac3e116e713fc13c4b7188b212da5b6c5570a5619825b3c2b917692d8e20486608bdb02c42f64b5d8306042a30cc1770c312c5e05d8b1690bb15a442e4b21897a2c82145c04f05151c3e063870e8c7700cc31d42bb87a610ba116c22d0575152e016854a882b10c420a41b7809206da58ac17f16292d4e25e846c969f0b5c2b0477d818e1df2047c04d011d0a8e06482a2969701940348e52968f050c0128ddb014e3bdc0be800e963305fc58c41a78902069a3fbc55d0fed179e01b85e6827f05fc09f424b847e092a37ac0a91ded19ee27d842e8caf009c77b45f789760194034806300ce195c37a82070bee35d421687428caf12ec03180670ab20dbc33d86568de70ec41a746578976019403484cb09921bcc32b868d082e10b43784b4581f207a237ac4cb0de92cf62ab855b0e911cde03487371a4a1d0a59cc5350aa92cde11c81d68bd319c42f44b338046005c0dc4b31833a0752596cdd700a92cae2f781269653031c0404b27876a10e254bc197152d2c8e02280fa96430c8c2364b1f8862089a58ec5390a5e14d45224b1b819a11422c5c02d0b152c660748bea962f0d2422283ba8ae3030c2b841b7841611cc0cf81b6961314ac5844aa789062a9a2c5c0af0b152c561d6843c8d6310cc358450785960bf20d3c50f0a0e145428d81a70472074a589c4c308cd2c461358d36961f16640294b0d87a20f7a584cd970aa92c1e0d98200960b149c291842495ff09fc17142eb85f20baa57dc1630ae92be616a8ea295ef0f3c2d7428b80ce065c145457f850e15fa57ac49104f92bc60cb82dc95df215c2374aed84563902574ce7b038d0046008816095cb13cc13c4061832e0182571c459097a11a2570c2310fd52b7e27f84f307f51ade29286b695b72b6c5fd8bf102962fe256dcadb17ea05345ff4adb829e05245f94ad7898a11ba569c3cf1b292b3e164826106052b3642b8276820707346ee810295870b5c2b082f3157f129c3674abb8aea10d41964ab991323b02559c1db198916be29c85af1b2921762b6885c955f10d40f64aa99aaa0ce2553c3b306712a7e04e809b09bd2a5e11581cc8beb039408545e78186017a1bfc37f0bcd136e0f585f506ff0dfc26d437786ee136a549c3f10cbd2a062618a809523215c13c427b89fa09ea544c4f109e623d2542c433089d2a0618f846694fb13cc2a44a7989621a1c2aa4a7587ea19da538c2e7077a0e6209cc017027129be16b82f494d70b6c6b8827694d310740f346158c2a015a532c38319b529865308c3b070630da530c3870716324a3a0c7410891297621081e6857f0afc52cc3f707bd105620a81ec94ab11a442bc3a90c1d01be164806b00de098442b4a5184d609e240ac2cb10291fde2ac871286ef0ddc3fb4a4d898e19824c3cd4f1d6125ce35289299b363ac2486c3d107c123d61f088a984f222662488650910b005400f81b290bb18dc10e48578996086a422c3f10c4120a61f884b29043087400a801f037119d633a84b28f8b15743bf47918f8a1e4463a814d1895185e30f86168f8b1f1464d481580d601b421981668fd3053c0a48c448fbb363416d46a18d420f7a3eac57306051f16635814f187d1e460a4814b18511e3611f81a503a51e1e11c85968f07205418f87fc8f03366c13e477f8982079435a8e69058106b60d581ad0a411df62c482cd1bf11db61d9833c8ed308dc0fa446d88b211b23abc3870e970e0c61547459d9610aa3a0c42706bd1c76037824101551c3e2658e5c8e1702a404e81d30032017a070c17b01c2042a35dc3ab0d750b8e0be824105c51bf60628e5c8c6335c431845f38be60c0a374c2cf05f917ce2f984528db7115c23446d7879e10041f046c5879e1b12369c4571ba11b4621386cc8d8b100414083e10c961b22361c4210d8310cc22646bf886215d235ec43103d91aee18883388d7312bc34446b7899215d2359c5230d630b342658574866b155c173432b8656006c19a46ab8a2a15d2354c26b0922) (ReplayFast.packedGroup 6 0x12966c082d5157507c603981f1094a09b470344a5894a0f9c32644a589e62894330826d128d07c651281f10c9a2e7c13b8609092234a41b7850515760b542ed8281094a282a2e3c4c908c200441008211091a14942e347ef8a9a2c243528d9b1d6224e22e3c2cd0a3237cc03c876d0b8e13aa326c9ab1d3e1a946cd8eb111fa23ec48189010c9a24220f8cdfd1c222e7c0f84011891a00423f1c95b1236278c0f285da8faf1f843f782d10ff517c63f185f10fad2ace6008ab3197934be37e8989107a34bc5134da592b60b5448d4d6b84e20a9a434ca9f09d51bf652381e51291004602180110dfa21a2662c425024d29e620c8452890b121458442739b2e1982138c27104e529c6366857490d3004449a84c910d213aa49ac0430b11211e42d8871081a218a242c48515f2211a43ec1830249211e42384d110911a2e426868b090a0f9c43f84d110f5121624288528d17155c584887f10f614144388d8b08b614cc3458a78909b2134441887d1102157466248698022010c54f8e5c820f0ae4083812090cb220c432886910fa151c1e78dd31b290046239801084e709cc0144915874e0f2a3f1c2d705b21f8a366cda5001d14162aa85050a66250416a89808d171b342138d29088e0e1435a41f1948e26dc6c78a70802335ac16684c90a4a07c410b8011086a03e42ba800f037a0592008c2cd099207c410b825d0086179c292832d004e074c0088df3084a262c21b8cd283e3010c16684c90a4a07c405480a70d1607ea1d7c2d51b022b0416241f180f2010c2f3806b1c1a10d407c81f1044e10640218079041a0ebc2648dfe87cf3a7c5848ea30d5a0b542138935122a111a0f8c0f907ae0f9c0f88e170155251e25f89469c1b083402183af00f20b342648525065a009c0fd8241001e37cc6ffc3cb09d524e648484d1120d24d649c8934922b155c2958ea305aa19841dc84bf12292aee4a284d1128129c625f83b914e1193625f864c875f0b3426483af09c6085a1d7c4c90a4a090c0f181fb014e0ebc345c0270d16003c55d49ab9bfe25e24a9ce0d1356254a708cb9f1c21385e09382b90212048270ac91b063a245a708c9b7063a279a707ceb1123925364db8a2713ce36fc51b488985aa0b5c444494b929625444ad840d12f1252e4a58411081e2532706c9b713ce103451b49ab8822103c4d54e0984ea0c32703c91b125a24dc6df8916918b237446288b71b7e2392702c4d30d91380e21985c091a314ac46845db9d620b542ed4e0184da09ac446489797c6225a4b9c9731d3d21464288bb09bff25c44ad8dbf12a137f65cf8a369bef09dc24886af141137d641781c1146128262a48e9f141137ce21985749bd706046f4c42502412e9e5d3898f081627026f2c32117e533562998a0699a3330c66884ad19a9378620f8ec2961b22645864ddf8782114a215c42b0d69234629a853711a134ae1e88d2a9bbb155c3544bff897a2ffa566cacd08d1376e2ac86a89bab131425e887e9ba7194c3514dd18a6e14f44fd47458a6a0f4c3a28d809afb10d46be4da3825205921f9c3f30ced35f66d185110bd12f6e2008bda9a5f09446974ad7969e21466be8be28bd303e420e8226890b1344428420795ae081c242867883bf17a40ef4dcb8ab6156450d482985ce11644144a93838211ea258ca93096111b61f18bab08d926862ad89a0872b0dcc1ca4875897e21d26e4c625067d371605383ca885735d42154dc3881a36146b34dbf863a0ee42068db79b0a2c326dac023004e0f626d9c251158536be18e8d668c9b0f441b9840d063a0ee41ef8395077a193269cc5311dd5218626384bf10c1274e4ea89d713a62e7253ecd3914f9367e2ad85591425363627886a0944b1564512466b8cd612446c6827693770dbc18284910d4a26ea5bec65b14fa21ae25f886a94fb0f44215486f897e131c43749d3897e274a4ddca7d04ed025604a82769327156c2ac89ca92a7275c20989929297252c4a942f384a20bca4caca1507a227524a5c4131295262e4ca8b7d1316367a4cac9bb132a36ba4ddc9bb13aa102c4c64daf9352100c4fc4d9f9386101c4c84d978a5614c429688f29a2f345c2228cb89b1f156c2ac8a2291b7156c2ac88da8cd71abc3354d8d89f213cc330418d81ea374c0c64881897e131c44046958d2a34926c5c4bf098e21fa20dc43501f2106c0ff4c5d9a1e342c1c58c5c9a9303e40b5486b898e21aa512c5570ab6289263ac55b18e90bde31782f682ab06246a481549af710046c74d6b8616093a6b0cd310d4a13f472b4acd89e62b326aac4c306bd3536261897c9a93174423a8d7106de13e413c4d478812104c4cd4d4385ae0a0213dcd7104f5350606284ea9a6f12fc7754b45886a2d12504c52d0a5e282269ac047065d19960c48a6e874735c45f143198992398c12783a3075e199418c4d3389961992343c4bf0d0d34ae1e989c28d0f2fd43438c9294b3296433b49f1879e27c2693c40d06420f7a662c52d0cc1324e26885330aa931d61e886a0971f2e3c7314c6b8ab21642625cd7104f931161e186329743100c1e78ba0987f09ac29d82bc9877116c2688478977b2ef44e746518ca21b5a4cac4050822265252aca5517c530de1358bff97fe183c13b4bff88b20ea42344bfb8a5a15225c3c4bf0ab22e1a57acaf506dd2fe6202840f13e9))))) (q (q (q (ReplayFast.packedGroup 6 0x26c05482431bfd0a2e264821d043e080412e846303f509ce10e821f04ba07ea12cc0f90832113403f8b19044d0046246801084330b541394011802209646c582190515096618c888104b23ba4504420583ca081218cc011064a0c6457c838c864b0c6419243e788321132145c989110620f44a4868b04a217fc7584219851608642ab89851302242c4b881e509a20dcc25a438d970e2122192cb8710a5030613680c085db15744c342598ab6157449741e9864a0f540f442198aae08642ab8945125a0dcc176421984320b54179826d04b10c662638b9c85db0bb426086b505b60e346b88bf5060f3ac44a042ed9072251416a88fc8517212c42a887b10fe0a0e16a853309a209ce2a989290d8d09663f6883905aa1f120b1c2d505e5057e264815e80c3018427540c185aa0b0a043cee102cd0186054806080db02646e24061813a099a008c00709920b2c008843302ce05ac0308e991595004616580070992149400884350aea021c264843500c3149416585750a2a01b40308200810f09846f682fe80c30b2c0b3816b034215da008c061000e004416584c904c2086c0d781628023262c1658007091a021c17e82cf0021021e158808701822532127c1e5058d088e011864483d7319468e83911a4101b60b3816b00da068406f8e99008e003c1858028831f21ac5ce4095849e1184185820080c3132400382cb00f2123404a82fd059e28940088953044607ac0304011831e09644378b6d146a24dc008887084b328947518060812b262c04a422390de2e744238a35126e00464ca8a31142a0794136801083d7103c4308b9c812b001c04a84c9059601e40c7ca25110216444a64095856202520afc019004e2fba04ac4c9000e0b2c03c848d010f021c04a815f16da04a44308a8900fd021e043825882bf025474f8b6d0d4a2df443040958aae018470382d9118901e6130821e80230dcc280400780220b2c2f384c90a4a001c21a8575025e004429284c90596001c21a85751b06145c21a815708e607a2030cd8b012a381c2c084f30a661dfc520400780220b2c2648147000e123403c843302be056c0308043065a009c0c784c9126a10f43154061899212342f3820108c2118c0c780611989063e130821702c70bfc09bc24103f5018612785e703f2018417c816309d6031c1e580a9026d058e26f8249026f029c15882ec80c30bfc27181a700c237a2060c881144a09ca04ac86d07ce218a043c86f16d9018608a898b198632fc6688c7d19420184667407989920b2c2f38525025e15d2003c0110596179c26481470a4a2d0403c84331be611cc0958087026e12340608157016a05bc095844300820bbc158811b031e2cc422985d7026213842c48e311c8608ac0cb800703fa058425681ea80f3004416585e70992149403c815f0aea021c08d898b02c501e624680110596179c04a807904c20bfc1118acf056237ac176425993aa26a450a8937063a2c347584223815209241e58d32812b132404a40c19682010416582ef099214942ba8145010e04dc0608035050606cc0fe8261063204ec0078161044615f4183813102ca39846f1825901a20a2c3004283859605940d0c02700462fac6f180a702bb3bdc007409580821412008c0950022057414181a10a3e2d12141c4350992149435582008343025421a801100d601040d081af0506055c1eb81e88343010404a80110366008c0ce8283086a179c0ab8beb03d207fc0be817b0a22068408f4283812a0a0c0aec095086a0044246815d03d20f5419d44419d62225a0d0c1a105710f9e6df885a83e335fc13b409583e20f9c219809507fe179c22985890d8200fc1e083ff0882060c090409583e2004424684c9012a080423181f908aa12144f389b70d160c746604485910219aa22aca2508aa12146c584ab094a25c4485898112b625941e8826d0b5d12962528580812b07c402081b3004e0252255cb1d19a912165838484894b369416a866d1c2a1a821ecc2a703430454157409587ce07c424685e70992149402081b30046068425280410366008c1ec8094894b10cc6f9808702c6193415c4095808216240d980730ace068c29484a510ca12ac2a38a4712921a2c260826d012912ae35286a31b36194c7588943123a2b4c49244a58aae12943f78985121626044ad896504da116c57b44a58956171c37e84a50aa91bf636386c91b361354758892315a62502255ce9f090a3a8c58486a50d460b5426784ab0ca613ac12682090982248449f8ad31231137e12484de8d171bf444145c78fc6218a148c537052114162c48e5d087b031443443e783e2123442683e7129628944d5852b149a1a2a1f3c48d03e221341f384c9091a07c4282884c87cf0314133823b131602a4052843d084a0f9c2e345058a0a13ac06383cb122a02a405382e91316109447d4505899e262c51283e71b161ad46948504909b07c42468953144a213444085911a5d240e16a82f491fb0bcc3188eb091f732ec68c82f119f9171e70382d51a31018606a806083e3004424684c90a4a0b342e381f1086637cc28a8201049e0844538861309d519b669589f08cc334ac4f889cc8b8f0b34008848d0bce132429284610402171c0f88df3010e10cc01282b90c9a114c1e0833c8c9b143433681151bc62fac15780a50b2d07c64c5848d03e1) (q (ReplayFast.packedGroup 6 0xcc45af4049868216941528bcc808f03dc27485250a4e0974130804716ca2f3469f820b00922174199404781ee037c29381fd020e011c08f8b351556152c0a3814f16462b5208fc20b10ba149429380490665011e2938b2516be2a642a58147029e2b1402380fa820f03dc292852704222d7c021810706160cca083c0f704222d7c021820d169a019c592804b01be15ac292852716c20e740838055000600bc56280fb02ae051c5858619065605bc5ad8de1023e16e41178b6f164e2daa08fc39d06f22c5c1b08b68820f0e7429285270b460de458b8b6906c20caa07bc4e901ee08445b2810707062d82083c21106fa2daa07bc26104ba13a407b810715622a64105885d156e352c1c18aac820f037c0fe8107068a358c1c58bd6820f041c1c88b64820f149c2a58147029e2c8c1c88ad881ef2c9459d8d3f07222a52075c5250ada098c265868509ba01ac41040df8a4a148c130824d166603dc07580dd01be041c15c827f15ce2c2c1428d570b3e21342928527027204ca083c52516662d52082cd63175d03ae27489290a16142408280eb0a4605fc083856b0a4e113c212825d004624a42858509020a03ac0be850304c2148c07b8051023e0ae4157849503a524a62928b33020e00743428929004a005c2938b6516d60eb41998b6107062d7a494c5230a4e0efc1e08424820f041c2928b3316d124962918b66820f03dc13081068fc7148c29383bf0782262a2fec0bb0bf9041e02883ff0a4a2ccc291810716a903de00b82a301ee13a453d40f784c603dc3f148d38a460ae453640f781ee009400b85250a4e0ccc6fc8a730722292a3f1c52504c6005c012801d0a4e0974541833314e60e0c1c88a7714960eb43f18df8843b1e343c3821c90bb009c00d885c8663010c19845a58a4a149c19542a59556358c1c38bc8826702ec2388b5e810b249446982d112cd01de15a82a4805b035c05b802d0296021403b81fd1d7e2792042c0d70b5216942d58e25010a0dc41428aa302652486064891d807a017a48cc4331bc124560788d788da31b445a744b186e612fc25884289213053462449079b362f8a13ac027004a09d2344c4bd186d0ca626683290d1123f610e88fb818a37e2462ce5709fa11aa44bce2f04b521365b284e916a11e8e291852713150e662988d9d17c501ce44b8073109a22b43d1407381da225c1ee856b0a4a15b4291816b00e623142078a0109860e646a9844514912316076889707ba15b42b5816b00e623141ff856b0a4a148c47d8a0108223b0c4cb48fb87fe15ac22983b70733130c1cc8a7508dd2316292852313ea27e4456c4c30bad228e27e8276912f149429185271386225c4de46838b2a1a0a44bc5d7097a2702441c525007606e40cf81b50ada15a42f38187043522062b6856906ba0a8c2f3821a90ff13142eb47bd868e0d245e6479b8a4a148c3cd87bc90d70d44539486988ae16c2432c0bb08e11e8e29287a290c312f45f9484d8a46149c4e180f10f51212e3dc80f113a90cc6292852706611f8e055817f0fc51e6e29285270f36103c3da47a381e21e8a1e2c56b078a114a424c53b152518a629382cd0c511a6e34d8d988b8700642e14529838214a231fc19d0c7d211e2978d6c907b10640ff418d81a605c40c648398ade15cc10d40c3806e030a0aec15d0616003a3f7cd65079e35ca3f1c56d0ad605923e2c14f029230f23bfc983120e0b644514243848607ea282c53b0382141237ec3a5067919ee2ac867a8da32afc53746cb8d9605340a48c4c8d9731040a78c9c8cdb19b461046ab8ba61a4e00d805e8d0331b40a58c768cdb31a40a58c728bd317a41f583e90b1119360d1863e8c8b0b2c0b3463b82e632321a6c34d1da118d601680548c5714c429788ac8bd317a42188419024e113409082270562060c2fa4601886229e22ffc0170bfd0b0e13782c28bff009419745eb804e009470445e9886210646d484528b9b02fc2e645e19666042a11fcd171a3106960d2823f03a10a4e1d58311067d069e0d38787040104061858d4a8107132c04140138526040402680128baf175c2778acc8baf35842a443e1879e101434983e082030a3c149817902010fbe1f786ca8b8f0b2456541eb898628f20cdc04b033504d624485bc81ab00bc06a8149016e04d40f580548b5f0d342f0459b9d82226436b458d8172015a2c5c0b7011e00bc5964589886a1a022bec0f114a115de13682c28aeb130c5b1452984de0a3a28acbb11c0a35a2282c26f05a20a3a280c4bd0ce21b6a25ac4350bd112ae058863a894b150415a8a5c890b01342c64471868a00c402a42f795ea080e101878105ed111e22386d11b010cb6023832c864b106458f431984762f0a145c1890891030e0618e5c83d737bc2cd40118a5612aa003c00700220b340f584351a9109ce16881f083d7123400882cd000e132429281eb0436087c0cf8273090a0c62139c4330022001c26482cd03d6087c0d8821b0f1a07f40a38425131610dc67e8ced18ca0c9460b805f02d221a20f5c011059a001c264852504e607ac1458485030e004416684c9094907ae2198273000e13a4212898b086e07aa139c4730992004400382cd08e2057c13944a58a4a10944c58afa890b37cc31a8167010e03dc6f18455814e0e36731800e863317ac18c432583b6162a18cc21b03f6) (ReplayFast.packedGroup 6 0x8d426d41cf832a088401181c8832b088400e802301323084112822b184a308c0ca868503e906566108233186a0ed46194193804e0a4c19d8c2d06a21d5a050c195004e006423b80a104fe073c61082a3046607345f88dcf0b320abc617818108e230ac60f847306a2170a050c0230132042a03dc39f074230bc6af8c2c800705e40268181000601ec2cc8e591c2603fc004818b014230d203dc181151a2a2c2388c2b061a01ec02a400382f201340c08001000603fc60f8e250f0e122c61a818b873e08d471b4141985205cc60e40f783b61632058cc33185611141ae80b117e230d401880f6816311140c083b7076609341ae84830b7a2fc40678c2b08e2167c1b880b100e2062c2f2814103250d3e23b829301ad05ee1d98099047a0ccc00a82a2816f02dc02a40a58bbe0c441848c2b01ae177c0658692813305ec5f880a50682160c6178099184e0474618891d068630aa0bdc0a50b0630bc0538349068a05b61a78c30827311c461540a58b0630bc09c84ab0b0630bc0c0817b07820294610804f0b0630bc0c0854b02da08c471b8e7b050e073400684848a97019460d817f1865142618485c883870aac6124181817e30720bdc47702f62fc40c0835318560a4c2c180d68303029c19e417b830205ea0dfc757185906060528c210462070c0df8c290a9606020bdc477014e05ec2de8c2a82f7160c61780a51842013c0b6803108e214242cc81c11c2612a40328009183603fc0bd8c188b07160c5f88169183d160e25583c1014a30842c181db06c1160e0528c2102da2b8405c83608a97375c02c434f869e30aa284c0a51842013c0b68e0b00ca306c0bd817d0a1106b60d681fa8a13055c614435586aa1bf212ec0bd183906060c0817d04ba306226dc263185112ae614818518650f0660c818318650eee2748c2e814b307c0528ac685bb0b742548005161d0de60c0810a86c70d643498d3c82070024005810286c313a46124333819202aa028cc1d00b6012c02880ad1862049c14e829b184230a41188173095200042fe42d3828e04f202dc05b00ba0cca09cc39d073e30b41698c3480bb0454613405b8226016c09c8c2e80b704441ce839f185a30d403883110526066402e85430916016c6b5433387362a34545812705420a5c09c8c2f073e30d4171c4831b9104e65468a8b0272049c15082970c4a0abe1ab85d280bb0e6c038839f186630d4188833700ba1792155c4e318690aa60858c18854b0e7c61a4289866e027402f40578176015a117c22f09b5098e14c8c2684bb0a1460d421d80ce2bc2106c27f0417308c0f9c2e31835077e0e585831b9e000458741a9844a013c16e8dbd032a065c0fe81f31845062e60e80cf02e61794614415f8002002c30a41578fd630620a0c2f1185104e60888c2682670d4455341198efe250c16888f2821b23b44bf82d11279042608488a105b22412084c2d705aa223a083c77f05ae0b54448410596ca2d7c1c88a9881d702dc0c540df8eae321206bc0b1190e0e2c61740b187220e0c6164049804e06a40af8332808f011c0248a5b009202c408e8141167d02c65978049808e037c291852704c60984024827f0572234c0588039021a017c07d811915e60d040a3892502e213a45d980bf088a17342ee837907760e7408240b189d20984291804904fe0ae456881fd01622a9425585ab06e2053c02388d30a4a2ecc06b8af3022624945aa85cd02da178206bc4ab0b560dc40a780330a460ae429381710bda17342218925084a0d8c09c40b184c2148c024827f057204ca024c04703fa04240838a530092293c31e820a8093098402381070212294c2748a7b11a603ac05880df0a06142c2b6826304ba132c08d82a9091208740e98049004e0e6c19f404982e202fc293806b041a01240ab8a6714ae019c06b8485045e2a1c2f28a82820f02c408380eb023a2d52083c03b020d0426075804702260422075c4e90ad6114c0ef80eb01622ed43d1805b020e2d52075c0eb0249077e05880470a4a148c13082b9053a077c090863f14bd077e08b852304c202c415c829d03fa0504157821116d10506274856b0a46149c229835d1315041e29281408163011c0fe80b114c62ddc08b811115922bac31e8a9d06ba179a058c047020e02c40758109822a29b2075c261008e234c08480eb0736148c29381fd14fe077c4c587e3068229ec05f8445077629b4320810f0b4e293c255820b9496084452f40b1820e04340888ad1020e0984086811303be0444023825d01622ed20efc56b08a611341e0818301d502c62b5856d049a07f45aa8d3f041605ac5528b8d0162053c25580330b0e1e6c2d48e7b0512077c5714107820e011c2b585230a4e07f415282ab14a6292c31e8a4f023629fc274845314f60e44435898a8557041c1528117023a13a40fe82af0ad615b40b585230a4e114c155844506c22a3c55e814f00e61e6420287b886c30d84545862d07222b521b0c26303fa18f454c835d03210abe55a8b010c7a2b72155cab115b218f457e42a5808e140c285826304c207f415588d3154a2bcc31e8ad10072017c1ac8353176604e61c88bac820f08441068047020e297a099c21116a9047e0698484820f00dc44040f7873e17f2024c03f01f5011e12e8261008e02dc0578b251a7e2a52023c4e901ee011c1a080490422))) (q (q (ReplayFast.packedGroup 6 0x54056809d014a2fc402584a91c6e382c2cc8e7b000a01640e3834108ee0cf2006c0211832005405680a517e2019c032808b1846306c57f8dd88017002400180211832005405680a517e230740b88dd9184e09fc17c800b00ce0194105400b8042306400a8c1d02e2033461780ad013a02945f8804b0952382c2cc8031004605b2004c0030042306400a80ad013a02945f8804b03b6309460f8c27019a0be46178c1d02e20024254859908e2142461540098042306460e817100ce019410680088007008460c8015015a02740528bf1009630a40bc8003184a0334617804d18420a1c0068c1e8007000c0528bf100a2076c0058c1f033a3082028c015015a02945f88021183230a40bc804d15c23082026c003183e067400a809b03a1002e00a809b014a2fc40ed81d11841000e61480511842000c0348c2d00ce308c00a809d151a2a2c3c68c270902150c14a83170a41000e13f8021183205e400a80ad014a2fc402584a91c6e17547128003004230640bc8015014a2fc40058099185e033460e8c25050a0bc40264003814a00541db80cf014a000c5f8405184fe008460c8c2902f20054056809d014a2fc40258ae103b6307c61280cd185e003600484a91c6e12142cc8e7b001a11c40e68c2b08ee16f2004c015019a30bc0108c19015a02945f880670012308c07f81b71aae30ac2cf847080470d2402c402180ba002c04c810b00b609fc00a80ad013a02945f88a8d1516008461780cd183a049c612829d05360a8414b8c21185237240ed822502e611dc0ef4021801602640858015013a02945468a8b004230d409382a1052e0b8a010c02300423092011c0a517e230c41a4800b0132042c00a80ad013a025c5468a8b183a049c22282a1052e01446e486250b320284014802b00a9008605283b7002a09340674015844202945f880e3016230840ed8015004630640bc8c2901321c74611822504ba00842cc85a11b9e163c576825708ee07f460f8dab067d008e0388c2f01c602c46108225014a2fc40ed800b0132042c13f80210b32373c0e58477011100860388c2f014a2fc407180b11842076c12e805700b230ac1a08eba802b01c4617801501c602c46108225014a2fc40ed825d004230ac01883450336057c03482928043005407180b1184208940528bf103b609740258309004238dc0348c2d004611dc0af83410331008e0348c2d075616f2010c023066e008c1d58c2d00d20cec23b8020804702945f880e3016230841a0802280af00c41a2805680e313841ab80711bf630b461a83a5013203a40a0871d184612b40588c21002a038c11280a517e2076c1bf8aec81d337ec616806900420d5c038c4770df9008600a80e30162308411280a517e2076c12e804b05b900560108015185d008661980e301623084112825d014a2fc40ed80e9004230a41cf839d186a30b403885e4802b005461a83a11bf630b200acc3301c602c4610822504ba02945f881db01d2008461480150bc903a6005809900b6042a058c0db185e12240588c3281c730941b08c2f01d2308411c848901c503a61b08c2f184a026411080e9073e0e7461a8c2d047a01c405540e9984a0aac61280e901ee308c1158361185e06040528bf1009604d40338e371cf62a5c13f8221001602640998c2d00e202ac11d80eb185104ce61280e901ee308c1158361185e06040528bf1009604cc09ac22101ee308c0cb8c27184a03a404c8091028208ec17c80ab09c6099c0388c3503fa30b4256822e826712b4033837681ef309404c822109b903ae14382a881d30eec23b80e90d7630b41c18dad185503a61ab8351069e30aa065c0cb06c502961ae80a51865039606586aa81c7064c54d40b18762022619f8309062206fa026c0eb05a6306a001cc2704fe0a7414c829f052a30640018c288047076c12e8e5900b1008660c817902ad007e1848132803b005404c801d047a099200ac00b003e0054010848306ae2aa200ecc1d17e2309400e809907920e6c21f401d848e0924610857f1851002e0718c1901a2038c60c801d016230846138287185202245f8804d004611dc13f81950132039400582eb1849002e0ca825d009a008c23b808917e2076c10e8c2301c6306400e8287185209fc0d4800b00ca0bbc0f9400b84ba06a412d800b15d2180a072c23b04823094611825d03b60872058c489004502261ae8025002e0a22026c023009a30bc1cf848318690136012839b0bb1008e01281f4803b08840128337009a355c2cf80b117e20224610801d184a0d5c617825d08e204d4615401d8046026400e8239039102260588bf1009a355c2cf85c51b9a0d040ca80e501d23094044801c81630d641a9835b183a30bc61880b1184a00740bd82a481d30d5c1a88139185d03960ed80f7000a0712026c0e318320134068c171183901360718c1901a203fa00ec0e3183201340ca8025003a08e411d8237184230a4611817900ce039471b81810bb230ba00ec0e3183206540688025003a02645468a8b01560ccc0568bf1183a05c407f84851aae0194000859f1836015407380e90682121a0e4c07b039230d2072ce7b0b6e2a5a071c0e501c600945468a8b044211fc19f4293985a11dc1494221876230ca0fac29306760abc61683510e9630ba0e7cd63185906560ca8221004607440ca81cf186a) (ReplayFast.packedGroup 6 0x35620e2c1c5180e0d1c67341c586920d0c602412580360cea086cc0919d20d1467540dd974e282c4f184031365030606e82fc80ff02a4732404587320114452807f0ef223dc74f86a51b36187c35784a711260286060810d1d8101fe0228399014223dc2a288cf029a230c20283e10d2203b435286491b5e01fc45a40a1808a0e6446780a1116a238c1dc82e281430e6402288e30142230c1ea88eb11b615d2050c399008a238c0e2849b11d501160228559097e3bac2468d96808b0e642078125097e15640228c6b1dd614bc2798471122a22ea022c4bf0ab201142a2848500fd011625f85591dd61644022852f0c56028445d4125881e106425f84310ab22b94076812503fd12160768ae4824b0c6c092440f873212fc2ac82db0d4e15242c88d97092a348a1f1c4fb07c5095e4ef84051405060e24d898a8217179c316821e80ff10cc20f825701c2059403f844d08a6060c3be801702150c3624d800683eb0cec18981ec838b103c0e241d18a5e0742046c53503e90076276801c811702340454049833a0122150c433061905de03282a0806f159c2b28037007205aa016c1770059055e2ae81568903156433a40598a760162081c04b1c15016e261805a80431564010401d8abe0072045c08b0205012600c804888cf132c07b412585b63bac25784ef0a5e14c423388ca81bb049406e837888e31dc420287728727155c1c940dd824e037409243c5897e28aa08cc2c909960f140414107820e0462236c66d0f8a242464c446b97f22ef2234c3c5042d113e26384bf10b110fe35a8d29169d10ae07e844e88370b5c40643fb8c12361c6b443f389ee0f7a022c8b1082222fa020c041008a05aa1f3c4c7097e214a1f2c4331add0e4e2ac883a852b0a541c942a385460f7a1eac32708350f2625f89ca854713fc1e883cf05461e7a1e2c5b504350f061658d488777048c0928039177d0eae6a389a680eb1efc03a8878814b0b240524393901e10244094289842e0a2410d4089874a0222075c4c701d50dfe75886311c950dde158841f02d90d8e17080aa86c30f3c07888f486af130c1b7435392e6221a0b6c81502da1b021a7c3d306210d2e4d784c3122e0b9c4c3433389860cca157c3d7044d09d613a82af070e0e0c62b42af9a0a0e4462c427598b634341c58d06808710d411381ff07aa0cbc021816a839717ac197415f84ea02220a6c4350396057c07c8419029a114c226804316320aba19fc52f1dd50cce25f89ac850b1314142431988021a8218bcb291a8202020e2c323038a13bc2788a5916250c4622b826b187e3b1a186c42108a50c26207866a85eb0b2418142eb93220c8c4d742e78ab22682171c409108d0b76078865085a70f3c15f42c18d623972157c1650efa01fa155c4c308d10aa62ad82da838b130c0e242a5898621a2120c53f03cd06b612081ac829b10d40ff414b854a05340a58c78854b00040a48c4e85471a7c07888a88543018c0348c428133298404c8c390722325214ac405081e2072149c2b50a8229a2144c041037105d6144817502e205e464d4289851205bc0bb8c8e851318ec644428581e22bd2132c45708d5098e0bf83ad17d6009477b425d9baa21dc2608a3c84b7130c36940d181a20bd212cc899121908b611686170a09095e15c812280fb076c03e424781f6048211bc31905d108ce2b98dde845f130c06640fb804a006c07d422d85a20b0a110c189120508761368bfe841b06243a0400586420012105c95709a22562086c14912050426084810c84130da4275420787120e3c1c98c60835b144c28585190a3e06b2102cd1f1a420e1c63240e781ce050a0fac3d307f507ce16c856083bf2374511868914390746468853d11f103560b780d4839f130410240af815e18d2041c2610105073620f83c480f3132c03c40c7818e190a0e5c43304b10726262820680f30b2403c419f836a06e40cf8838838f09140eb41c58646103c34d407b86be31d420b807b0851070e1f9834a837f132c31441b789a60a3a0d4c53d08ae070423e419b859e171a052c4cb04c2029403c419588ae2a020c9c1890da1060629a82d51c962afc6c0417b8bea17bc113416d88660b2c2f9850682bf10642c44157825a10aa0a0c0ed1b4504e629f8da0826b115c2618d51150104ce21883e681ef149c35f400985920022075c0751a5a0822074c0671ce5038e2488b7281a3362414740cf89ca2122066c2e706de0ea424888a308d102c616a8280814b06d40dc84cb1bcd028625e8de48133298464840898c4a0cda03ec78300fa0c74402407d86461e0a03dc38307120ab2038c167007e059202ec19700fa08b202dc32308d9016629486831091015e25988450581015626184bf147d014e01f859280a3189419d404d9112226a011c4c710d90036006827c804312f4414401d89ea34c200ac2cd02c9003642b846a801715cc17e400984c20bea002c0f115720f92001c55b14f9000600080b11842089411981c2800300040528005002a033c0e78021183202941d08002800b000400a809d01360264066807b185e0e7461a8c2d06221672001cc35003a30ca000c003000230841318da7183d00060048015015a002c612800d05de225c0048015015a02945f8805300460004002400d8012000c0108c19001a034400240238042034460c40058012)) (q (ReplayFast.packedGroup 6 0x116c268805681571b6c33c849104ee13e4066409386a236b2048c82f12f228d44388093126d015e26081e504de015a035c52d0ae900fe659824919ba338c0d9839d19be00fc2d78cda807f338c1248cdd03660e846728585007e31fc11e8c03005e02dc2cf837101220e6c07e838b06da314c06a806b194a05fc0558101028e16d465e423d849233740d9839d19be0e84672835908c506ce160803f024e06cc0b48cbc83670b04670803f18fe337c222823d0366300a11eccdf049233745328365047a0c2a160c2c119c50c2e2f38c528583092466e80fd0de6336c19683b1089636e2061c5710d62030a124c37d19c508f61858cde820308f41248cd719b202f431c403f807e0b0466d8383074a0e1c19b82c1020200fc2c483130d7a03ea1c3c3c30b110e0e2c38cde865b0e0c66f42c185820d3466f42c18582314c185c3870b050b0607e803f0bf10406160858f19be040466d83eb0202336c01f80fd0c860cb41858c528583107c2c441018b0e00fe5bc8b770b12040462980fd007e0b02080c39119b6164c66f810119c5164e1c8834d19b5163e2c4844b19c50e461c8838b19be37ec66e458781fa161a1fdc26b07f629422c6c4990655162621b8ce28b0f17e42c3430b870e0c2c66e40fd81fa338a080c387020233722c3c39118a516161a084628b07358c66e412b88062b4a05ac0b5025515fe1e880f10b6515de218883c814b25045228eb1092202944c086cf0162281a183c3b509bd02961838577014a23c45228537059e16022bbc5c70aed0f8e1fb83e28aef21ec05288f1098e376c5204307897e2902052c941010221ec263855d1a9e0c1a020c433059601e402080a48837106c3ec45758a7614cc47c444f889e3ba20d9c02f0bf904be02081b281ef006c013838d1ac6003c1728db1026e04bc1f08dab0932001c07b438d80be02746d8838c8aa7123454f451b883a1ff2147c537051e38142b0437783822f8c1288ede8557366c1bb405785b2015a0e7c99b0556265c0e7899905ce12644ce852d1a6d024e12880928557243c0e7899908ae3ac430783a90555073e24689971336116425e899f1706124c4ce4093839e024c75844ef897e2fd20bcc951134626dc3cb8917025a15ea07fc9b712a20dfc48b408f81a6023c07f8179197106063c287a90f8e06043c744e782d2061c27544e585ca003a0afc15f066d120607c883c88fb115c23e446389061db20d1cdb5034510562f887d687af026c2fd422b859e00220d3c4850901018637e833d0eda0182075c25101d5065e19481a7082903a60cb822b01d1052e0a58c9f02961fa46374329899a118c0d78200834f146c19483d6809313240d3804903a51206523868b148a116c24043ef8a6a324c1f78c3a8917218c078876a842713141094447880210343ff442b96ea2eac5ed42e18a6a1ba42c041c385960b8417e4195863e070c0ca43f3898a2f12156c55705590f9620685330fdd09ee1dc8dc28427155c13d40558426015213dc2db04f62f121f0c0271721050676081410aed0f063a281490da101561f08055067e0f021f0c8ad09f6372a1e0c055173a22b427d8a0280ab13ec02a852b097e0f0445684fb0a9202863dd80a112750f06456801d09f625f2050c6a50d5e366c30f84a701410dde078827c86132b9427684f91d4905ae2ab843e8233156c3054043859a010a07bc2610231038e29a844680eb3a640b5401d803a01d427d80e300aa175a071cdcb145e0154184401d915a007202dc81b107603c4590805b01c619e200ec075003a13ec41a80f7029a007403a84fb106a03dc02a8dcb13be34e41f988ed06ee26c207bc4fb00aa1efc07b8dcb09de277a184cb63140501d603a801c81ef0b242658261010601e407b861d0ae20f8409d4081859209846f84075972e171a00ec4fb003a01d424585d680eb2f7c00ec01d09f613942458075010219ac1ff83c08103277c1588b5916aa02041848a2e81030b2c6f884e707c901d627d84e5091601d4517866b0812280a03ac4fb003a13942a9807501020ac46284081965210ac04045538f7e277c12b8be4803b13942a984fb10fe00742458d391085154e27284fb073223b2272c4fb09c9152e191846e8a87104c6bb45319b52045c0ff441181fa2c6a1f9c411063a0fca294c55b0ab227bc6cf43ab897e27dc1d545218aae156450643f387e61a942a384ed1b190fce32483f28a3312fc4e045138152186a27dc49b09f51426158800887830ac407c83c10186049a283c2cb1be10f0621a83c089f7123426484619b5a1182215c431085513de21b8d1289eb04cc6e0860088c30804230833a89df03c457243f387e60c12272c52b0aae21d477544dd8986131c3e744db863a1fba256c4ad0965134e1b9892c895b2f2c25641eb897e07aa259ca2d13b90a9619182a4895b282c51a840113c50a5614a882f1046100440c42eb81be0baa255c6cb0d020002245c4c3091511ee22b847a895313142c0448b898e21e20ecc0a903b108ce119833c890f21f4595408595762522026c04d010906de29b8553036e1b22026c04d05b2222447f44858aae16120e2c0a71655043647e821681bf0c7c18e89dc81b3071408640b582de05c405a8dc701b1035e06b80df190511c60f6856f0401103e1908dc287c339dc09843d58992118c10042e38862) (ReplayFast.packedGroup 6 0x2a02ac44d08a213a43ea40398186015c12080390182038201cc0c30072090402b8557093208bc4ec40398072030c02a8057048203c424f80c10f2604bc06e40e18f8203c44f040dd81f61eda02ac05701da090406e8055137d0376120805701e203043d240c381da015202bc0ed00aa037406182411b22015c091881a80af015c17e805701da3644074812680af030c06e8d910482038401f81c105921f9c3e58057102d04e60e38b3705f5037607880dd018604cc0608766826709046c88123838200fc070c1c7166e0c0206ec0dd007303b46c88127002e002e00587d5082200e206ec0f101ba127c0e780e1081a03043d040e1818609046c880e101821d8a070c1c1007e2cc466540c19b22030206ec49f01860f3c2ab80dd09320c440a340dd81e2030c1e78d910932037407080c185963b7406080e98606032401c40e18aae0c443da40dd863a0f92061c0ed0186015624c81e70a22127c0f785ff044e15cc02a40c38932364407488bf093e22ac12088c1117603b40f3850d0a460cac18f819501aa05b43b880dd01c2049c06186ca81d3126424f8d91065603a40e78201119503a624c849f0482364407488b3040223a2074c0f101d21dbc0b7816d08ae10ac45740e981e203a43bb816d025e2382074c4030642342206ec0ed024501566c880e905f900ce11a80dd09ea0ffc11a80dd014200740998601074e01c40c2815d02720b24019805505fd057628b815d0d7904e602481b4814308d4050852100920832050c0a1144a0cfa050c40b0a5e152425f80dd046a0284390894f07ce04e46a640a1846a03742618049029a028451f40dd81ba10144c9824909860cfa124c0dd080a264c12489db097e0cfa06ec545049208d412980dd141a270474f86a512320aac3d34253970e095c4e284bd10c20f741844249809208d211ec559046f12fc4dd4235846e08d42948231137508de29489bb09360eaa11ac4130812073c24d84090a52083610689ba8463130c1e2420d897e130c4ff41e583ca22bc100c31f098611bc33c849104ee13f427c85b083e33ac401a41e583ca127c47241e5893622b447041b3880e0ab20cbc45707e5061e22b8a5483030f8419d400d81e209f400683e30c2105fe33888c482fb131417641758ab615fa0b9c25914a104e61938196825f0c7413d40338a4e0b8a017c02f006504a65a385670aca06840978211010e05f422a410b86ca042a07cc11d0a61028e25f839480e310cc2f48480802f10842528453089a121c1b481bb0776005c5ae4043856e10840b64015901a073c09c817300e203e4021848f100e14e44008d7d0fe210d43f282d50b021d142638129002a1f22021c17300e2107409c80f91afa1fc43f281cf028e010c40687c90a6a0b54254407180e2200c0e782e70ffa0f3c223817517b2051a038c80d0fca04e40b984a5054210843ec82d9030201c4165817e80e30a843618421094a10cc0b380710bce380c2438e93014506063ec87e502e604a407085790776128c15b86cf169e1fc20bfcad70fe104e60bf817303021f642a0880302721fc43b082e7030e08341ff8d92830f05cc0c38499028d061e25e880883031d840bf8803101a04e40c987f082ff04e43f88173094a106c3ec880d02fe29443048d290ac105fe0b984a50fb204e43f8841b101a1d8440083c1039d04e60b981390842073c40688030ec205fc3fe80f102720ffc0b982e717761b1416782b705fa0b2424c84dc82ff04e40b983db0a3504e60b98139100e12640a3845705ce130c5e24175893205ce40484bf10160b9c4dd416f9172051c24c8353116d051e489833305d904f656781b4826b37d44724101838203fe00481c7007d03ee07880d4806b00d407d849b126103ee01a849f115a24da01ac0ff126e03ec01a89330a5a151c35186530d4a366c13b84ff1b2a247a01ac48d006903fe24c803481f700d407d8499126d03ee488840b123d00d601a8937122224c418f84c301f611bc33b83f70526247c6b380d481f72444498888d063e130c5778be2806b22b44984033806600d45fb40bb8bd634d204ac1a51b4e085a046c499061901260b9818709d22a14246817f0d760cec6d6801b11f609d4246817f02e6061c27484510676040454284c9067a1184013801b1db603ec24c88fb0736029c0128dad07fe1aec04a8049049a045409e8a25028e05d407f854d0d4a1a8c6cd86490ca602ec0468be102dd02ee0bb81350f561ce405d413596da146410382a2811b04d40468b6d1b5e0f2207fc0ff0302052c255834515b5061e0c3817f091a132437e84ea830f05fc231410182e604ca05dc4ab02962b6c236879110ca02ec1188dba812b05fc0b984c90bce02542398169030e11445c7811d04e9025604a84c9091a05fc0804095891a05fc6d6817308a20474264809502fe179c13a417f988a05ce246849b0bc505be5d3898f17ca1e52024c2390091051e2648236826b36bc707411f89a62512080c61308760c5410040bf8a6a0f3c20085570e822eec156835f090a16040b980bf07f20e7c11a811f07f901c60b380710e1d03f60e0803e8073127c02f8017007203a61bc812281ab03a406a89ce81d303a424f89d281d3274c4c6849313a2275c2ab813481ab12644e940b7843209b42ed857b06fe0b5426884d703e205bc12980e880af)))) (q (q (ReplayFast.packedGroup 6 0x127c4d24069915a287c033849b1349019e0348a2700ce15343528d9b1d6224ba034c4931442126450f806911be129450b819513e501a64158499143e2884483867d035227ca033c067144e102c4f940679056019c46f8069143e27cc2498a210352241c33e406993e6101c0248a1680cf129450b840713e50196514882d03822382007c55701d5000e033800300ca003c74f875c80cf000c0328e9f0eaa0194001848d17f619ca032c6a50cb6019403481850d4a187c34b406380661532007cae30d721a72001c00300ca01a403180670e921b7400781330e61003e05880670e9a000c36e874900ca01a4031873b07a610bc331847502a603b400740678162019c032873d00d2022c15d8734811702c409c8067967a0194034806701161a3420b87370092067c034806716e21cfa045c10102461cdc03480670115048e080806900ce105c024808b1aaa1d3a058cb3d0006019403480b10daa10b420b835f097e1b62058cb3d00ca01a405881510b9e11d46ba842d038e0dba058c12b00ca01a438d842d082e0d7c25f871e811712e40e4400f8862180420c8577064a031c1bd844d027e05da001c101025605bc058808b001e000c15a806500d2019c6568cf11782340416a81368007022c2a0800f000601a403386e702460b3c15a8cf1049632dc15382f103561da467d412380ca01a409182b51959048e0348067024606f45e08cef04a21b7a091c069056a3402045c00f00060194034806309ca0b9404581230e321be416b8caf18be05640ad806900ce1adc38688750e22116425b4123801e022c17284e500ca01a403181230dfe0b441618caf18be18840ac815b07e21adc3aa869d0eb9048e007808b05ca1394032806900c60b546578c5f02b2056c03280670d32128c2ae836f09761702045c0650e0204bc392400f80ca022c00781230e0204be37d8579158207ca091c0030116003c091812f02b9048e032806702da1b9a007c0030162003c0e840b1825e1c02007c08b0006003c1258123075a076431786c703a6058c05886e083a71b7c0e982f283b3019403480670c3e196c34c8185885a1c22045c003001e092c09183ad0e4a1bdc38c81850116074e1678d5b00ed022e032806701160b120c2c7190dee1c9403286ff05a20b0c045c61f0c5e0bcc371400f826e0194033800f058e1c02007c123162a0194033808b001e0b9437c82d71951003e0328067001d022e0328067075e0b5429985370a6a32a4172818505d209146538ca30536022c6454123826e019c091812f0e02074c17286f905ae33d20e9c2b519e5074603280670dd61b9c37b83af0a6a1bba0e4c4930ce504de0328067058e1c62091c1370006048c0fb81f90152195a091c06500ce32aa007c2b5194d000e001806300d2003c21b8c62801f003c031800300ce10dc62a400f826e10dc001806500c6311a001c00f169606fc0918499000612fc261874e8007000c034806303921cac1918397077a0cd20e4c06500d2018c216865f077a0fc41cb869d06461cba001c0650e7e000c3964123967a019403487490e6219546ba81230d69071e25f8742833f12fc33d400f82b6003a0b7c43302de003e00786b2826f2ea437a8bea801f2d2c0d0819f026e07ec5e9800e833f2d2c0348067172a098c5cc416f80d2018c033816f16963aac5508b951c62098c542416f85420f0c210816f0bee380a0b7c06300ce05340b7812f0e0a1c0c119848f0e1a0c840e4416f80ca01a437686e70d2e188c20b86550de105b63728537075d057638086f90e3236cc36f412f80ca019c163412b825604bc21080088267195432c867e825f1d6409787510d3a1a3c25186970e2904be024812b82ba04ac080c7470ab60194034842d1aea040435a412b8256002420e872b08461c9c097873282570024211841d02da198c251869702da197426a864b0e0a1c1c38183d11a4e04ac099870c82db019403486551a4a1ca20aec73d0e6a0f4c0328069085e04e633184a30d2e00d2099c48f0ce5048e25f875c820312fc3ac40ff85be0d8a07ecde7043d03ee3fc8765031220ba074c1d30b2e0f5201ec1ff007a0aba070c8d103a2283a06ec1a5166e085a061c321001903060cf821e80130adc0044057954e184c6994055843e00ec0cf4037826200dc1c64015827203f2005c00b068e0d0c60a400b9a360d246094009893200241208d91002a015402b81010015015e41a803980ae207a005c499036a126424f8015001600241208d910266051c46588e1080e178c66940158016127c00480390482364400a80c1018620940ca88308187030401c800904262b3c3e683ef0fa103066c882410072002424f800b002a03040f28bcb032a233a060c1c1002e00fa00ac015018222d44da81c1042603fc42c40c1897a2b8c33c83a90922294419a88b880af0fbc4194055919623b41f788ea802f0cec19e802703b1002624c80390482364400481fd036a005c4798a3b04d613145ab8d78802f155c0fe821311d2005c35440098482364400488cd11e623a442088ef15c619bc694822b0501002602a803914a2183c1d48ae30482290c02a80390f021b1c528860f07522b8c02b800b05020b3c00481b5086e333202bc24114090156005824109ee27f45148407093e051a00bc4c3098e1264439400b9b22015424380171b22) (q (ReplayFast.packedGroup 6 0x12e025801511ba01bc0118d8f0d51012e033806f0732012446a883f160e104c24d8006802b002421084990096005403e89eb11ae0b743d7407d824612644e3401582460adc03e88bd00ce155c24989c9032e217c1648015102101f60258067093e001c00483ff06422dfc039c79f07ca124c3d8404b8246127c00387ad11aa035405889e8808f126446b403389321eba015c49913d5007e00f8033015a02bc00f808f022e01f400380a907fe011c0dd81110bce00ac5a88a9900962b9c5628b250166110c039814f031902be00f80af01ca2eca057c00701520d0c2d28bac815b011c2b482088153007c0478169003e2d5408e8b68811f00cc023856909d501f6441801e8067118c1ae801e80630d0c003401f8ad600c400f8de1086d007e018800700fa00cc1a383b1003e16bc19b8027003618dc5af401f808e15a4275801f0f7900ce03e80070a4a148c29385a514e600cc06f407d80fa29fc01880470ad22c1422580c680fb00c402385230a4e02a403e808f174501f603e80a9808e15a4063407d80623c5c03e408f8896109203ec5250a4e0cac5e780db00fa2e02025c7a316d100c60258bb71506023c0188b03015204545f340a98096001c54185250a4e0d1c0544031808e2e9429285230062076c2508489170900c65a18171008e2e942708bed045202e42d28bd10062040c1d0819917b9012e0478367011e0f0c54185230a4e2f9c24a8295008e2e945b581db170a1e340254073880601ca054c32b17a1027e24184a0811f011c2b484eb0a4a2dac1f083b30b39012e02385250ada15a40ce82890369011e047852509d2011c0da8a5f0a4a06d402589210bce0412047c4e9009614942938047036a023c1958104811f138c5b2804b000e0d141a480c50096148c293856906622f3c72e8317084a006c2ef8a848097023c02582b1008e02a2047c08f015a12540eb408f8a4a011c0da8b55092a012c1ae856b1bc2027c023834105f2045429281b5011e2d245ad828715cd027e2928047036a09342918527016e027c057884d16922c944568445026902de1588b54815f11ac25940ad84be012e069823909d20d04292804709c606d405b82670c1a02b40648b2516aa297c5b28a9916de0a7414c804b015e2b9c5ad8e5902e204da069c04701a614940da8267039a35745b540d38ad61494281850b0a46149c11d8047036a02dc1ec8de116d200cc256408f8a4a06d40548a5f164a046c08a808e816f148c15c80a98a4a06d45aa409f8a4a06d45b4408f95ce162c562401588ee0052003c007028e0b9c11740078932001a045c2d904de07041474007800e022c173844f00c5022e0458001028d022e00380630d4a119417383330609020e16a8140800f0d2c003800110b5001e48b89a30106001c3cb812d049e26ca041c17d028d01e624c89bc80eb027c0ee405d88ae2c42022cd3b147900be188855f030d00b65c58448803b084400e4025859601d4322400b897e23aa000c49900de13ec246804903fa02340008b310572011401f80a5009e01e4041806b11f2229c44a80b70fbd0006024806f09320234246800b00020dac01280a5144a00b430784911b360fc41b7862f005e022c02e84ef1469022e25f8a4680bb13bc3e18221130900be4a284ef129100b675889450d0e2522012c36b14121a946cd865b04ee13fc279842900d1002e0058df704da04e2005c0a50e2e1d7c3ad82830e45000603784fb0936123402484cd0016000421b86cd09ce0952005c08d00de13ec024849908e606bc0d8849b091a07f413482710dfa178c19e80a9013a144c07481fb0b6a064404580e704fe05e462e829701f6002c04c83db023600b406b400180de13ec024849908e610dc0008d0b1a1e00941c482ec804b289408f80a107121642000c049086e09fc046806f09f6126423981af0936123429281fd06761bf419e862700a20094054809d0a260a7c0a181fb0b6a064407d83db00ba046c0f4883900020264016c02f011e034c2df8d570b76167c07a8adb02962194365400198e22ff40008c7b18ce00b4640405d867600940a1833d0a261bf421b800b02f20284102400b81b2002c68c8c9719ee017465840fb884a091a063c46309d5020e0e0826b0ff209cc3f6407981f6029409a81c1114e06243bd406f80de020c063807901fe142203cc4cd04c201e42a984ea818f1334130807909d60234164809d08d2090c00c8df901f9020e0ae8d3300f301e419480830092126c1eb81fa80f3023423980c700f105762e3848d010601fc0f1408384c20b2426680830436123404685b50b5a10f20acc159014a018c3528bd5140905660ac849913f905660ac816302ba129415a89bf0a82148c232849f039e10dc1908ccd1772342c0d18b9282c70a4c0aec4c313da23341d182a882b7131c3544159814a018c352867115c628120a9c15312ae25644ae820b0a6612fc242415392b2257425f848d12aa11642498b8312b505466bc84ff0fb904fe75884910d5e018a09cc7f7046e1c4a05fc9bb09da13e472f4003800602fa081c003020504de001818a8027000c009413380060a32097c0031b7904ae001860681bb2cc406e4123883a0022080c4c5019903ae2628a5480ab179c02a40b18afa03c45d0408b81422e7a034c5490d4a366c7588bd51255019e0348a2700ce) (ReplayFast.packedGroup 6 0xb542c084f11a7602fa065c0f1016d001e1a28006818b0d2400340bd880e001a042c40d000d0046068848d010a004408840b581be062406b40a388ae03aa04fc49301950256022845717890206176803480ff0d6c2f1406f84da09ac05e406b8002045200ac01500d60edc010806f0202001402280bf16a619dc1fa80a280d70984265801500de01aa010c0810592008423380bf002a171c07b80050592098417784cb03fa37b403f80950bce3bdc09d813102c2089402783751cc202d40954021802a098403784cb004201ae04f84ea8043171c00a807f1b620f2a00ac0bf092a01bc02284590042031400a402184c20b24265806b1a660f1c23481e1092a01bc0228021018b0874042406b892a03fc2e383070c66098417a82b100de011426780a50a0219f4035847b018a041207fc3bf09be171a00ac015000a03fc25840c580de011422c80c5088609842658005171e10dc1b982b11a1d03860d98006818b00141b984bf01c2046c06680c507a609ac08c411b8336160208ac04501f608ba05fc04305da02fa021c043000203d2056c18901590096012884a808b00940224047804a011a070c02501c1044601281a6820b009409a4091804a0242081c0250915029601280a48203009417540ff804a1982042c025010903f6012825c81f700946c740f5804a362a074c0251245039e012890a81cb00944bc40e3804a1ee206fc0250ed5036e012886281b3009443840d7804a2152069c025131103460128948819b009450740c7804a28da062c02511f1030e01289e6817f00944a240bd804a225205dc025123502e60128784816f00943e340b3804a219a043c0250f5101c6012881880c700943ce4043804a07aa020c02500920c8c0224025804a000405f80630082126c003886f0d5a109c2a140418092009645680630d4e001409f82a9097e24ea00ac015037d0076261854a802b005416585630aca007413082170a0e0bfc181807f0c9e10e40b2811704a900762b282cb003a0054165850705fe01fc21c82550aca0b2c17f8025041e0c0c2b1811702ca06840378288803b08440948166802b10cc165804300e22464037804105d600541588df103860074043404180de2464038832b00ce01042f381448163100c0034045808a0012056c0ad05ee0552022ca0107a60112057c3b9000d02b61018b9b1896174203dc3d100f502a6100800681430c74003405d87a614e402e408f863e001a045c96301162f2c4b0408b8932259403186a517aa258a00fc01f0395022600f80ba80fb007c0444073803e057a028c01f00a101a600f847e80cf007c3584057803e1932023c26d129100ae05e812e802b22b46e58399046e23aa002c0150932005402b802b000a01a40038047076e0a841dc8968808f015c015896b0056015c023806702a5011e023802b00ae227400a8005096a124c1e6802f12d9019e02b802b12be00540348007000a103c4b484930bc61b0a02bc073002a00241ff8069000a0b2c003805702463b7406a89b9059e0ee4071806680af01a4003831d07b6005400282cb056e0c0c02b832b04c206d46634073802a010c0024047808e01a400a84a5056a015c21b8181199901a624f8014808f124c00a402b8056019c016c557045d00ae0158ad700cd00ae0158047002900ae01584a5002900ae033802d00ae01a400a802b0a6a101c14984db138d01a600a849f000d015e24c8014805b005424c8a10802b019c0168b87002900b60168005061a286a016cbdf0029008e26185571aa500362628a6a800b019c00680490046015c50e84a5008e124c50c853b000a00b416b858080af019c2ab802d019900160168023001a00144b884a5113a0124249896b030e25b2025c1c107f500b6002802d12020014006802312e2129444e806709261fcc045896c805b008c025800d098600b2025c4990096124c2618a188097019c02584c3104d012e00684a500ae012c56b877480af2b5c445404b801a129402584c3008d012e29982d504da08b40e083fb02920342019c321000d008e0338023115a2e1c50d402d80922872011c049001b00b40118499001a1ebc508803311ae064c0334033893228440c48293138e00ac0788d7a801b008c033855700660a4c249849f000e033425e804b1396019c190800d0f5a0f943d8404b9372030c3cf403380ce155c019849106ad00ce261803317c61dd2019c023005a019c2ab836f05b6129c2578033087e2352019c0670cca124c36d88d8805b008c24c80050f1225a44b580670aae25bc25e82db0c9600b40a980f10dae257a016c005004612644b580670aae25bc25e836f09220a4c5f1889c804700140118971000a08f44b740238046285411e8a128047008c00ac0151259008e0118001031e019a011ca2500c61a941828005004612f43d98189014200b2011c00500c61ab421387af031202842244015827e0bb425f8a22800b001401180670a5601a2002c04b0246127c00a82b300661194512843709260404002885f199a0f8402b400580120ffc091849f000e00cc033804b000a0c840068072806700241ff804b0246127c003800500fa00ac047859b01e200ca047c499124d00163d680d5006a12640028a108097129400a40238046020400a4023925a008c176401580960054456839911ad0056025801503bd))) (q (q (ReplayFast.packedGroup 6 0x411381ed01da0c6c5488264808b0f3c0304043814600fe2688ad70022027a015c03f05221b445618171005500fe2ca86cf1b0100ee13582d7051d002607c8008805302b40044025822e002200fc0a50011006603f8008802f100400b401581560026010801500de014400f80190012005403780448013002400a811300de009403b870b0679009600a806f01760cf200cc01107c20054037833a802f36146b24009804200540378009002e023405b8024802f00440c08011002a01a40048017156613a402d85e301d5002600a8051005201bc008832b0076035400c809b019236c40eb803f00ca001419180bf0011006600a8051005201bc008832b007603540c8805f0032075401f80650646331a01dc043015e016a018c06100960562012c025181500a602e80158036005401086fc802b008402d801b014200540188191110a36ac111803b004e00a2018cccb006236b466340158036008406180c1002202740498014813b064401d80270371024e02184cb09d611441da85e703c6085200ac0c309ee010c02d80930062027400a40938042024a061c02101421bf402d40c1803613a402d80a10192049402f40bf99fe33e41788cb48143024c0508031018a3032050cd09000e303a04ec3b11a15009e04e802700420ce202bc47300ad010605080948013002402040bb8012144a05cc00909c902de0048414809b00240264003893a000a05ac009021102ce004810680ef01dc00140b18d86000a056ce93000502ae15a8002814b153c001409f801225f204cc0090fe902560048152812300243c5408d80120b92045c00912e9021e004897a81030024450407f8aa2000a03cc009109d01c6004897e80df108c001406b892e000a034c0510655018e004840101150186004808a80b7000c24f805b0762344202dc003093233241f0833680a31074001400d8726000c24f800300c2206c20e882500a220c421b80630fa602f468982b50fc209ac006805a80c7000c030881b00c61d9c0df85170969018e00480031076126441a84bd0726018440d805110621fec187829308290186412805110620f3c200801107262f6441a40518726004441a84c300a22464008883509860144030814d103501860018011106a023c41d8459094a1f8413588250a7a02c202ec4210005016e24c883480a31d9c02d800305261f84412800500a2124c41b405580061264517808f0006015424c8a2f0526124c41888e7146605fc6e881c10cfa11f202ac003093228bc06a8033003a19dc33c83f709222f8c13b88e709fe150415a8b8907bd014e0008dad03e901462ad805c808f000c0288053118e011c24c849313be278401783d30009014e029800915ae054a029c00300a2126401688be80a3000c02884a501a901460048047003602f40a9828b0cce19a46cd84d5017a2b7c13b4049898602aa023c04700f2000a023c9c51382155c5e3400980060adc00184990006127c0108dad000604f4010849f0012011403f8ccc808b331c600800706aa3322021c09f000500966d686fd19fe001c681401f8b1a000a00ac00309260cf2000c003093e000c2b9856f004a126400f81e70a220054000832f07da0f840858126803f000c012854f003e000c24985650a3e0142020c55b011625d444f834f12ed009600180090ade124c03040218926000a00fc0030526005400084990aca153c24f801e800307b40f78aaf002a000400880530ae615bc27480c08003000c0108001093e000c0f385410a7e00940c8809d06790006001802103de07b42b2854f0002015a010c003003607b42b9856f002a0084287853f0a82153c23880251a8a0152012c1c50679008600d81ed0aca008403480508043000c00d81ef03da079c2318015155e043c2b9856f021a001407686bd04d214742388293035a069427588fb0ab6037c0cc82790922156c1ab80988037127c00140158006127c001801b09260cea008c499000701ac001801101ae022c08a84c701a6012407280210029004600880048043126c08a401181ea004408a80d1019a02341e98157016d004608a80bf0021005605780e0800704542468015000603d417680108007000c01080a501fa03ec04a4003804a000c158806f01f6010c5354025804a010c03140258006010c16582ed01a20b84074400f8aae0f3c29a82bc800702e4012800f008603ec05d83050d8e03440018034801f010c0078491008203442ab836e808315741b7400f9d62012402280d10aae003c0218d52804b034c2ab8153001e010c04583cf004a012418c80e4804b155c0218d530089003e00780d30aae010c4c380e6801f003c05c80ba801f003c19180010089003e0078043004a010402280331232010c040404180920242012c0fb060a1b1c53582ed008e000e00180e8801f010c035800f00820094056808715ea155c27c8071016e10041b040878086032c2ab83050d8e021a056c103016a35ec0594087815a021c05b80039a86000a020c041001d01c62ab80cc804b031c2ab80e301b2010c012828502a2060c022400f80d601c400780c28173010c176406385da03ec02180b915e9003e06d8153001e018a056c0f1015903ae68580071821032e06580c281bf08c46bc40999af212fc10380af013223ac67382871a2902c605882d2817302e407880ba817f) (ReplayFast.packedGroup 5 0xea002c01b0152000c010808680070054008800700120b34001800d009211dc04081c1000a158c01480b501ba2dea002c0010092001c001800900220254002806700c6022a002c007001200340018049002202040e08477000a01bc16684cb1232037421b8cec800b000416680950996001406e803700ce022c0208085015e36da004c011000200240068003012a012404880f10afa1824000826b012a11dc03880310032003a004c00300920022001c011002a002c00380490006004c00b8ad70eed005e0178533002a0b34219855515ae1b1c6cd861f0106223a009c003002a002c00380490f7e02c4033837d0171000e00a800d0092004c299802f0006000400288bf11c2155424286c70cb618141c28389002e232a009c049145e000402489df002610045014013800201244ef8015001a00143a988ed0ab605cc13580f301de004c00f807a8027070429d83d10ab60f7c15f86470c92117422f8d751b0e199c09980130a0a172c03a8448803f0e3c1c486951405002e000804700920044005801511da14ec002817508b628fa005c001008e01242ab801f1b360c142be80150022002a00fc02f002201243638bb1002a2ce4465400d8092003400880388033116c04f4007802a001c0068049002221e4038837711d9001e024802f000e004404c801510a21f6a003c0110032001c01785330092005410c888e801300440044019802201240038009802a0202003c02f0aae012413581c10a2a00440ad80788007070416b8bb1036e1b2427e80ce8003005400d80510002000c221808d003210dc11f800700120484036817a800f001c00184430032023421b823f06f602e400f803e8033000c0038001088610dc00c8025123a025c013803c804b000c02680bd088610dc003801917d2007c000812102f6029c03940198006013405e8be9003e0fa402b8cd2800f007c0008003088602340f681ff0a2e147c01284370032013405e8c171a3a001c03e8d20803301f411f40038036000c01080b3002202d422b804d0a72023c589866f0cf20e042488479005e1102001c0210006006c37e40038006180401a88c913f6004401089f502b2115c01580591039000e00d80030032007c000834d03da145c28f807c807f004404440038c0200d42ae8e01000a0f4c00182810d8e366c0f8400380aa239c001806b1ba228bc12d8a32805b0084016802f007e28e40178087097e05aa01fc02d09863772016c02f005a00ee01088e8805f006c23b84d10056005400880190aae014c46182a511d500ae26b84d90a66010c01782d70076013c0e0802a805f00fc0178019007e09ac1e68045012a)) (q (ReplayFast.packedGroup 1 0x2400a8ad70001001e0018015000e28ec4798be30c1e0ea400e4007802a0014016800b10a2001a005c0330045000600088c0801300044f040078006) (ReplayFast.packedGroup 0 0x1b002200840028003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25350 : (runProg 6 (evenMask 217) (s25350,get4 s25350 0) p25350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h18 h26 h28 h30 h38 h46 h47 h64 h76 h80 h84 h90 h93 h99 h102 h107 h109 h116 h117 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s25350 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5130 u84 84) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1080,(R Z5805 u107 107),Z1080,Z1080⟩,⟨Z2243,(R (R Z6796 u18 18) u28 28),Z2243,Z2243⟩,Z3546⟩,⟨⟨(R Z297 u102 102),(R (R Z5309 u117 117) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1352,Z6016,Z1352,Z1352⟩,⟨(R u116 Z2643 116),(R Z7142 u47 47),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3789⟩,⟨⟨(R Z515 u12 12),(R (R Z5513 u93 93) u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6218,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7735 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u71 Z748 71),Z5645,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6434,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3318,(R (R Z4971 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R (R Z5831 u109 109) u127 127),Z1129,Z1129⟩,⟨(R u76 Z2287 76),Z6888,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3594⟩,⟨⟨(R u71 Z325 71),Z5437,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1377,Z6056,Z1377,Z1377⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7316 u18 18),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3854⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z5555 u93 93) u107 107) u117 117),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1726,(R Z6284 u47 47),Z1726,Z1726⟩,⟨(R u121 Z2964 121),(R Z7843 u47 47),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4456 u117 117)⟩,⟨⟨(R u65 Z845 65),(R (R Z5683 u109 109) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),Z6516,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3357,(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5217,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),(R Z5864 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6924,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3690⟩,⟨⟨(R u7 Z344 7),Z5468,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1469 u30 30),Z6108,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2781 62),(R Z7504 u18 18),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3879⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5579 u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1818,(R Z6336 u80 80),Z1818,Z1818⟩,(R u121 Z3048 121),(R Z4631 u109 109)⟩,⟨⟨Z926,(R (R Z5757 u107 107) u117 117),Z926,Z926⟩,⟨(R u120 Z2064 120),Z6584,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3425,(R Z5050 u127 127)⟩⟩,⟨⟨⟨Z194,(R Z5273 u117 117),Z194,Z194⟩,⟨(R u120 Z1223 120),(R Z5976 u18 18),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2541 121),Z7022,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739⟩,⟨⟨(R u65 Z424 65),Z5488,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1585,Z6168,Z1585,Z1585⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7593 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4155 u84 84) u107 107)⟩,⟨⟨(R Z699 u80 80),(R Z5619 u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u116 Z1858 116),(R Z6378 u18 18),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z4909 u84 84)⟩,⟨⟨Z1023,(R Z5782 u127 127),Z1023,Z1023⟩,⟨(R (R Z2159 u46 46) u58 58),Z6672,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3501,(R (R Z5101 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5134 u84 84) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1102 u18 18) u30 30),(R (R Z5810 u107 107) u127 127),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨Z2248,Z6814,Z2248,Z2248⟩,Z3563⟩,⟨⟨(R u7 Z306 7),(R (R Z5422 u93 93) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1359,Z6028,Z1359,Z1359⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z7173 u80 80),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3805⟩,⟨⟨(R u76 Z525 76),(R (R Z5517 u93 93) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6236 u80 80),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2952 121),(R Z7744 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨Z774,(R Z5652 u127 127),Z774,Z774⟩,⟨(R u38 Z1930 38),Z6448,(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3322,(R Z4983 u109 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1139 7),Z5838,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6892,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3610⟩,⟨⟨(R u71 Z332 71),(R Z5442 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,Z6068,Z1390,Z1390⟩,⟨Z2731,Z7334,Z2731,Z2731⟩,Z3861⟩,⟨⟨Z599,(R (R Z5561 u93 93) u109 109),Z599,Z599⟩,⟨Z1758,(R Z6300 u80 80),Z1758,Z1758⟩,Z3018,(R Z4555 u107 107)⟩,⟨⟨(R u65 Z853 65),Z5691,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2013 71),Z6532,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3375,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5231 u93 93) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),(R Z5895 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6933 u80 80),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3708⟩,⟨⟨(R u71 Z366 71),(R Z5474 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1541 126),Z6118,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7526 u18 18) u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3883⟩,⟨⟨Z653,(R (R Z5586 u93 93) u127 127),Z653,Z653⟩,⟨Z1836,(R Z6350 u18 18),Z1836,Z1836⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4647 u109 109) u127 127)⟩,⟨⟨Z941,(R Z5763 u109 109),Z941,Z941⟩,⟨(R u120 Z2076 120),Z6606,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3443,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5284 u107 107) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,Z5984,Z1235,Z1235⟩,⟨(R (R (R Z2582 u18 18) u52 52) u58 58),Z7055,(R (R (R Z2582 u18 18) u52 52) u58 58),(R (R (R Z2582 u18 18) u52 52) u58 58)⟩,Z3760⟩,⟨⟨(R u65 Z431 65),Z5494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6180 u18 18),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7608,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4200 u93 93)⟩,⟨⟨Z703,(R Z5625 u109 109),Z703,Z703⟩,⟨(R u116 Z1863 116),(R Z6386 u18 18),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u126 Z3204 126),(R Z4933 u117 117)⟩,⟨⟨Z1044,(R (R Z5789 u107 107) u109 109),Z1044,Z1044⟩,⟨Z2171,(R Z6692 u47 47),Z2171,Z2171⟩,Z3509,(R (R (R Z5107 u84 84) u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5149 u84 84) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,(R Z5817 u109 109),Z1114,Z1114⟩,⟨Z2256,(R (R Z6845 u28 28) u47 47),Z2256,Z2256⟩,Z3569⟩,⟨⟨(R u7 Z315 7),(R Z5426 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),Z6036,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u116 Z2695 116),Z7266,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3823⟩,⟨⟨(R u76 Z580 76),(R Z5525 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6248,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u121 Z2956 121),(R (R Z7760 u28 28) u47 47),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z782,Z5670,Z782,Z782⟩,⟨(R u38 Z1937 38),Z6460,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3331,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5177 u84 84) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),Z5845,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2386 126),Z6897,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3616⟩,⟨⟨(R u7 Z336 7),Z5448,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u76 Z1426 76),Z6082,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2740,(R Z7392 u47 47),Z2740,Z2740⟩,Z3866⟩,⟨⟨Z618,(R Z5566 u93 93),Z618,Z618⟩,⟨Z1762,(R (R Z6312 u28 28) u80 80),Z1762,Z1762⟩,(R u57 Z3022 57),(R Z4587 u127 127)⟩,⟨⟨Z909,(R Z5697 u127 127),Z909,Z909⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6548 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3384,(R Z5031 u109 109)⟩⟩,⟨⟨⟨Z141,Z5242,Z141,Z141⟩,⟨Z1193,Z5960,Z1193,Z1193⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z6949 u18 18) u28 28),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3715⟩,⟨⟨Z387,(R Z5479 u107 107),Z387,Z387⟩,⟨Z1554,(R Z6130 u28 28),Z1554,Z1554⟩,⟨Z2836,(R Z7553 u18 18),Z2836,Z2836⟩,Z4056⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5596,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z6358 u18 18),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R u116 Z3117 116),Z4687⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5769,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u57 Z2089 57),(R Z6618 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3454,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5296,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),Z5996,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u116 Z2589 116),(R Z7065 u47 47),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3776⟩,⟨⟨(R u26 Z459 26),Z5501,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1614,Z6192,Z1614,Z1614⟩,⟨(R u57 Z2940 57),(R Z7646 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4223 u109 109)⟩,⟨⟨(R u7 Z710 7),(R Z5630 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u38 Z1876 38),(R Z6400 u18 18),(R u38 Z1876 38),(R u38 Z1876 38)⟩,(R u126 Z3208 126),Z4956⟩,⟨⟨Z1050,(R (R Z5794 u107 107) u109 109),Z1050,Z1050⟩,⟨Z2185,Z6713,Z2185,Z2185⟩,Z3522,(R Z5115 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5155 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,(R Z5823 u109 109),Z1125,Z1125⟩,⟨(R u76 Z2281 76),Z6884,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3575⟩,⟨⟨(R u71 Z320 71),Z5433,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,(R Z6046 u18 18),Z1372,Z1372⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7294 u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3833⟩,⟨⟨(R u76 Z587 76),(R (R Z5547 u93 93) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1704 65),Z6264,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2960 121),(R Z7791 u47 47),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u1 Z828 1),(R Z5675 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z6484 u47 47),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,Z3351,Z5014⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5188 u84 84) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),(R Z5853 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6911,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3663⟩,⟨⟨(R u7 Z340 7),(R Z5453 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6092 u47 47),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2745,(R (R Z7458 u47 47) u80 80),Z2745,Z2745⟩,Z3875⟩,⟨⟨Z625,(R (R Z5571 u93 93) u127 127),Z625,Z625⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6328 u80 80),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u57 Z3032 57),(R (R Z4617 u107 107) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5753 u107 107) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z2041 38),(R (R Z6560 u28 28) u47 47),(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3390,Z5040⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5254 u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1206 u56 56),Z5968,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2512 57),(R Z6995 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩,⟨⟨(R u1 Z404 1),(R Z5483 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1566,Z6150,Z1566,Z1566⟩,⟨Z2843,(R Z7588 u28 28),Z2843,Z2843⟩,(R Z4107 u117 117)⟩,⟨⟨Z686,(R Z5613 u117 117),Z686,Z686⟩,⟨(R u99 Z1851 99),(R (R Z6364 u18 18) u28 28),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4715 u117 117)⟩,⟨⟨(R Z969 u67 67),Z5774,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6656,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3471,(R Z5090 u84 84)⟩⟩,⟨⟨⟨Z287,(R Z5302 u127 127),Z287,Z287⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6008,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z7077 u80 80),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3783⟩,⟨⟨(R u76 Z479 76),(R Z5508 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1637,Z6204,Z1637,Z1637⟩,⟨(R u57 Z2944 57),(R Z7689 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4315 u93 93)⟩,⟨⟨(R u7 Z722 7),Z5636,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1897,(R Z6412 u28 28),Z1897,Z1897⟩,(R (R Z3232 u47 47) u64 64),(R Z4962 u117 117)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5800 u107 107),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2193,Z6732,Z2193,Z2193⟩,Z3528,(R Z5125 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5131 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1092,(R (R Z5806 u107 107) u127 127),Z1092,Z1092⟩,⟨Z2244,(R Z6808 u28 28),Z2244,Z2244⟩,Z3547⟩,⟨⟨(R Z298 u102 102),(R Z5312 u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1353,(R Z6018 u47 47),Z1353,Z1353⟩,⟨(R u116 (R u99 Z2645 99) 116),Z7146,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3792⟩,⟨⟨Z519,(R Z5514 u93 93),Z519,Z519⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6222 u47 47),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2949 121),(R Z7736 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4375 u93 93)⟩,⟨⟨(R u71 Z749 71),(R Z5646 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u38 Z1925 38),Z6436,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3319,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5163 u84 84) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2288 76),Z6889,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3595⟩,⟨⟨(R u71 Z326 71),Z5438,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,Z6060,Z1384,Z1384⟩,⟨Z2722,Z7320,Z2722,Z2722⟩,Z3858⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5557 u93 93) u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u38 Z1729 38),Z6292,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u126 (R u121 Z2992 121) 126),Z4464⟩,⟨⟨(R u65 Z847 65),(R Z5685 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2007 71),Z6518,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3359,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5221 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),(R (R Z5865 u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2454,Z6926,Z2454,Z2454⟩,Z3691⟩,⟨⟨(R u71 Z361 71),(R Z5469 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1470 u30 30),(R Z6112 u80 80),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7508 u18 18),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3880⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5580 u93 93) u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1829,(R (R Z6338 u47 47) u80 80),Z1829,Z1829⟩,(R u121 Z3059 121),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z935,(R Z5759 u107 107),Z935,Z935⟩,⟨(R u120 Z2073 120),Z6588,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3427,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5275,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1224 120),Z5978,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2542 121),(R Z7024 u47 47),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3741⟩,⟨⟨(R u65 Z427 65),(R Z5490 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1600 u93 93),Z6172,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z7594 u28 28) u47 47),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R Z700 u80 80),(R (R Z5621 u107 107) u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1859,(R Z6380 u18 18),Z1859,Z1859⟩,(R u126 Z3197 126),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z1027,(R Z5784 u117 117),Z1027,Z1027⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6680 u47 47),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3503,(R (R Z5102 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5136 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,(R (R Z5812 u107 107) u117 117),Z1103,Z1103⟩,⟨Z2250,(R Z6839 u28 28),Z2250,Z2250⟩,Z3564⟩,⟨⟨(R u7 Z308 7),(R (R Z5423 u93 93) u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1360,Z6030,Z1360,Z1360⟩,⟨(R u99 Z2658 99),Z7176,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3806⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z5519 u93 93),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z1692 65),(R Z6238 u18 18),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2953 121),(R (R Z7745 u28 28) u47 47),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R Z779 u12 12),(R Z5663 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u38 Z1931 38),Z6452,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3323,Z4985⟩⟩,⟨⟨⟨Z35,(R (R (R Z5171 u84 84) u109 109) u127 127),Z35,Z35⟩,⟨(R u7 Z1141 7),(R Z5839 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6893,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3613⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5444,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1391,Z6070,Z1391,Z1391⟩,⟨Z2732,(R Z7340 u47 47),Z2732,Z2732⟩,Z3862⟩,⟨⟨Z606,(R (R (R Z5562 u93 93) u109 109) u117 117),Z606,Z606⟩,⟨(R Z1759 u102 102),(R Z6304 u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u57 Z3019 57),(R Z4559 u109 109)⟩,⟨⟨(R u65 Z854 65),(R Z5692 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6536 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3376,(R (R Z5028 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5233 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1177,Z5954,Z1177,Z1177⟩,⟨Z2485,(R Z6937 u80 80),Z2485,Z2485⟩,Z3710⟩,⟨⟨(R u71 Z367 71),(R Z5475 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1542 126),Z6120,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7527 u18 18) u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3884⟩,⟨⟨Z654,Z5588,Z654,Z654⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z6352 u18 18),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4648 u109 109) u127 127)⟩,⟨⟨Z942,(R (R Z5764 u109 109) u117 117),Z942,Z942⟩,⟨(R Z2078 u102 102),Z6608,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3445,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5288 u109 109) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5988,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R (R Z2584 u18 18) u52 52) u58 58),Z7059,(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R (R Z2584 u18 18) u52 52) u58 58)⟩,Z3762⟩,⟨⟨Z436,(R Z5495 u117 117),Z436,Z436⟩,⟨(R Z1604 u127 127),Z6182,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7623,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,Z4203⟩,⟨⟨(R Z704 u80 80),(R Z5626 u109 109),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1871,(R (R Z6390 u18 18) u47 47),Z1871,Z1871⟩,(R u126 Z3205 126),Z4935⟩,⟨⟨Z1046,(R (R Z5790 u107 107) u109 109),Z1046,Z1046⟩,⟨Z2177,Z6700,Z2177,Z2177⟩,Z3512,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5150 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1115,(R (R Z5819 u109 109) u117 117),Z1115,Z1115⟩,⟨Z2259,(R Z6860 u47 47),Z2259,Z2259⟩,Z3570⟩,⟨⟨(R u7 Z316 7),(R (R Z5427 u93 93) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1365 u28 28),Z6040,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7267,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3824⟩,⟨⟨(R u76 Z581 76),(R Z5526 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6252,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u121 Z2957 121),(R (R Z7763 u28 28) u47 47),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R Z783 u12 12),(R Z5671 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u38 Z1943 38),Z6464,(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z3333,Z4997⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5179 u84 84) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),(R Z5846 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2390 126),(R Z6898 u47 47),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3619⟩,⟨⟨(R u7 Z337 7),Z5449,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,Z6084,Z1427,Z1427⟩,⟨Z2741,(R (R Z7413 u28 28) u80 80),Z2741,Z2741⟩,Z3868⟩,⟨⟨Z620,(R Z5567 u93 93),Z620,Z620⟩,⟨(R Z1763 u102 102),(R Z6316 u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u57 Z3029 57),(R (R Z4591 u107 107) u109 109)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5703 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6550 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3385,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5243 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1199,Z5962,Z1199,Z1199⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6961 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3716⟩,⟨⟨(R u1 Z389 1),(R (R Z5480 u107 107) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1555,Z6136,Z1555,Z1555⟩,⟨Z2837,(R (R Z7561 u18 18) u47 47),Z2837,Z2837⟩,(R Z4068 u93 93)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5610,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u99 Z1848 99),(R Z6360 u18 18),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R Z3120 u128 128),(R Z4689 u127 127)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5770 u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u57 Z2095 57),(R Z6620 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3458,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨Z247,Z5298,Z247,Z247⟩,⟨(R u121 Z1277 121),Z5998,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u116 Z2602 116),(R Z7069 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3778⟩,⟨⟨(R u26 Z460 26),(R Z5502 u127 127),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6194 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2941 57),(R (R Z7649 u28 28) u47 47),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4231⟩,⟨⟨(R u7 Z713 7),(R (R Z5631 u109 109) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u38 Z1879 38),Z6404,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u126 Z3209 126),(R Z4957 u107 107)⟩,⟨⟨(R Z1070 u93 93),(R (R (R Z5795 u107 107) u109 109) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2186,Z6715,Z2186,Z2186⟩,Z3524,(R (R Z5119 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5156 u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1126,(R (R Z5824 u109 109) u117 117),Z1126,Z1126⟩,⟨(R u76 Z2283 76),Z6885,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3579⟩,⟨⟨(R u71 Z321 71),(R Z5434 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1373,(R Z6048 u18 18),Z1373,Z1373⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7298 u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3835⟩,⟨⟨(R u76 Z588 76),(R Z5549 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1712,Z6272,Z1712,Z1712⟩,⟨(R u121 Z2961 121),(R Z7809 u47 47),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4439 u109 109)⟩,⟨⟨(R u1 Z830 1),(R (R Z5676 u107 107) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1977,Z6492,Z1977,Z1977⟩,Z3352,Z5015⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),(R Z5856 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6912,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3675⟩,⟨⟨(R u7 Z341 7),(R Z5464 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1458,Z6100,Z1458,Z1458⟩,⟨Z2772,(R (R Z7483 u47 47) u80 80),Z2772,Z2772⟩,Z3876⟩,⟨⟨Z626,(R (R Z5573 u93 93) u117 117),Z626,Z626⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z6330 u80 80),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,(R u57 Z3033 57),(R (R Z4619 u107 107) u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5754 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2055 u56 56),(R Z6568 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3413,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5256,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1207 u56 56),(R Z5970 u80 80),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2518 57),(R Z6996 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735⟩,⟨⟨(R u1 Z405 1),(R (R Z5484 u109 109) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1574,Z6152,Z1574,Z1574⟩,⟨(R Z2848 u56 56),(R Z7589 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4108 u117 117)⟩,⟨⟨Z687,Z5615,Z687,Z687⟩,⟨(R u99 Z1853 99),(R Z6366 u18 18),(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4716 u117 117)⟩,⟨⟨Z976,(R Z5775 u117 117),Z976,Z976⟩,⟨Z2136,Z6660,Z2136,Z2136⟩,Z3472,(R Z5096 u84 84)⟩⟩,⟨⟨⟨Z294,Z5305,Z294,Z294⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z6010,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨(R Z2635 u52 52),(R (R Z7079 u47 47) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3784⟩,⟨⟨(R Z491 u90 90),(R Z5509 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1654 u128 128),Z6212,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2945 57),(R Z7691 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4319⟩,⟨⟨(R u71 Z742 71),Z5638,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6416,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R Z3233 u64 64),Z4964⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5801 u107 107) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2210 u35 35) u47 47),(R Z6733 u80 80),(R (R Z2210 u35 35) u47 47),(R (R Z2210 u35 35) u47 47)⟩,Z3531,(R (R Z5126 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5132 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1098 u18 18) u30 30),(R (R Z5807 u107 107) u117 117),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2245,Z6810,Z2245,Z2245⟩,Z3548⟩,⟨⟨(R u7 Z303 7),(R Z5418 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1355,(R Z6020 u47 47),Z1355,Z1355⟩,⟨(R u116 Z2646 116),Z7147,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3801⟩,⟨⟨(R u76 Z520 76),(R Z5515 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1659,(R Z6224 u47 47),Z1659,Z1659⟩,⟨(R u121 Z2950 121),(R Z7742 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4383 u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z5648 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u38 Z1927 38),(R Z6438 u47 47),(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z3320,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2289 u107 107),Z6890,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3596⟩,⟨⟨(R u71 Z330 71),(R Z5439 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,(R Z6062 u28 28),Z1388,Z1388⟩,⟨Z2723,(R Z7322 u28 28),Z2723,Z2723⟩,Z3859⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R (R Z5558 u93 93) u107 107) u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1746,(R (R Z6294 u18 18) u80 80),Z1746,Z1746⟩,(R u126 (R u121 Z2996 121) 126),(R Z4467 u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z5686 u109 109) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6522 u47 47),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3372,(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5222 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),(R Z5868 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2472,Z6927,Z2472,Z2472⟩,Z3696⟩,⟨⟨(R u71 Z363 71),Z5471,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1471 u30 30),(R Z6114 u18 18),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2790 62),(R (R Z7512 u18 18) u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3881⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5582 u93 93) u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1831,(R (R Z6340 u47 47) u80 80),Z1831,Z1831⟩,Z3071,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z938,(R (R Z5760 u107 107) u127 127),Z938,Z938⟩,⟨Z2074,(R Z6592 u47 47),Z2074,Z2074⟩,Z3428,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5276 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1228 120),Z5980,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2560,(R Z7031 u47 47),Z2560,Z2560⟩,Z3756⟩,⟨⟨(R u65 Z428 65),Z5492,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6176 u80 80),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u120 Z2914 120),(R Z7596 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4195⟩,⟨⟨(R Z701 u80 80),(R Z5623 u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u116 Z1860 116),(R Z6382 u18 18),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u126 Z3198 126),(R Z4919 u84 84)⟩,⟨⟨Z1032,(R (R Z5785 u117 117) u127 127),Z1032,Z1032⟩,⟨(R (R Z2162 u46 46) u58 58),Z6688,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3505,(R (R Z5103 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5137 u84 84) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R (R (R Z5813 u107 107) u117 117) u127 127),Z1105,Z1105⟩,⟨Z2253,(R Z6840 u28 28),Z2253,Z2253⟩,Z3566⟩,⟨⟨(R u7 Z309 7),(R Z5424 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1361,Z6032,Z1361,Z1361⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7179,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3808⟩,⟨⟨(R u76 Z574 76),(R (R Z5520 u93 93) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1694 65),(R Z6240 u18 18),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2954 121),(R Z7754 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4399 u93 93)⟩,⟨⟨(R Z780 u12 12),Z5665,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u38 Z1934 38),(R Z6454 u28 28),(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z3324,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5172 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),Z5841,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6895,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3614⟩,⟨⟨Z334,(R Z5445 u107 107),Z334,Z334⟩,⟨Z1392,Z6078,Z1392,Z1392⟩,⟨Z2735,(R Z7356 u28 28),Z2735,Z2735⟩,Z3863⟩,⟨⟨Z609,(R (R Z5564 u93 93) u109 109),Z609,Z609⟩,⟨(R Z1760 u102 102),(R Z6308 u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u57 Z3020 57),Z4567⟩,⟨⟨(R u65 Z856 65),(R Z5694 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2018 71),(R Z6538 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3378,(R Z5029 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5234 u93 93) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1182,Z5956,Z1182,Z1182⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6938 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3712⟩,⟨⟨(R u71 Z370 71),(R Z5476 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1546 126),Z6124,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2816 126),(R (R (R Z7528 u18 18) u28 28) u47 47),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3885⟩,⟨⟨Z657,Z5591,Z657,Z657⟩,⟨(R u99 Z1845 99),(R Z6354 u18 18),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4671 u127 127)⟩,⟨⟨Z943,(R Z5766 u109 109),Z943,Z943⟩,⟨Z2083,Z6610,Z2083,Z2083⟩,Z3446,(R (R Z5064 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5290 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5990 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2585 u18 18) u58 58),Z7060,(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩,Z3763⟩,⟨⟨Z440,(R Z5498 u127 127),Z440,Z440⟩,⟨(R (R Z1605 u93 93) u127 127),Z6184,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2938 57),(R Z7627 u47 47),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4215⟩,⟨⟨Z705,(R Z5627 u109 109),Z705,Z705⟩,⟨(R u38 Z1873 38),(R (R Z6392 u18 18) u47 47),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u126 Z3206 126),(R Z4952 u93 93)⟩,⟨⟨Z1047,(R (R Z5791 u107 107) u109 109),Z1047,Z1047⟩,⟨Z2180,(R Z6706 u47 47),Z2180,Z2180⟩,Z3519,(R (R Z5113 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5151 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1123,(R Z5821 u109 109),Z1123,Z1123⟩,⟨Z2279,(R Z6875 u47 47),Z2279,Z2279⟩,Z3572⟩,⟨⟨(R u7 Z317 7),(R Z5429 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1369,(R Z6042 u80 80),Z1369,Z1369⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7278,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3825⟩,⟨⟨(R u76 Z582 76),(R (R Z5528 u93 93) u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6256 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 Z2958 121),Z7771,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4415 u93 93)⟩,⟨⟨Z811,(R Z5673 u107 107),Z811,Z811⟩,⟨(R (R u38 Z1945 38) u46 46),Z6472,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,Z3339,(R Z4998 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5182 u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),(R Z5848 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2393 126),Z6900,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3620⟩,⟨⟨(R u7 Z338 7),(R Z5450 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u76 Z1430 76),Z6086,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2743,(R (R Z7445 u28 28) u80 80),Z2743,Z2743⟩,Z3873⟩,⟨⟨Z621,(R (R Z5568 u93 93) u117 117),Z621,Z621⟩,⟨(R Z1764 u102 102),(R Z6318 u80 80),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u57 Z3030 57),(R Z4595 u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5704 u117 117) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z6554 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3386,Z5036⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5245,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1203,Z5964,Z1203,Z1203⟩,⟨Z2507,(R Z6979 u47 47),Z2507,Z2507⟩,Z3719⟩,⟨⟨(R u1 Z392 1),(R Z5481 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,Z6138,Z1557,Z1557⟩,⟨Z2839,(R Z7563 u18 18),Z2839,Z2839⟩,(R Z4091 u109 109)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5611,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u99 Z1849 99),(R (R Z6362 u18 18) u28 28),(R u99 Z1849 99),(R u99 Z1849 99)⟩,Z3124,(R Z4691 u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5772,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2117 121),Z6628,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3469,(R (R Z5088 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5299 u117 117),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6000,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2611,(R Z7073 u80 80),Z2611,Z2611⟩,Z3780⟩,⟨⟨(R Z462 u12 12),(R Z5504 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6196 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2942 57),(R Z7657 u47 47),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u7 Z716 7),Z5632,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1885,Z6408,Z1885,Z1885⟩,(R (R u126 Z3210 126) u128 128),(R Z4958 u109 109)⟩,⟨⟨(R Z1072 u117 117),(R Z5796 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2187,(R Z6716 u80 80),Z2187,Z2187⟩,Z3525,(R Z5121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5158 u84 84) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,(R Z5826 u109 109),Z1127,Z1127⟩,⟨(R u76 Z2284 76),(R Z6886 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3589⟩,⟨⟨(R u71 Z322 71),(R Z5435 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,Z6050,Z1375,Z1375⟩,⟨(R u116 Z2706 116),(R Z7299 u80 80),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3837⟩,⟨⟨(R u76 Z592 76),(R (R Z5550 u93 93) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u38 Z1723 38),Z6276,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2962 121),(R Z7812 u47 47),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4453 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5678 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),Z6500,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3353,Z5019⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5192 u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),(R Z5858 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6919,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3677⟩,⟨⟨(R u7 Z342 7),(R Z5465 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1459,Z6102,Z1459,Z1459⟩,⟨(R u62 Z2777 62),(R (R Z7491 u18 18) u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3877⟩,⟨⟨(R Z646 u93 93),(R (R Z5576 u93 93) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z6332 u80 80),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,(R u57 Z3034 57),(R Z4623 u109 109)⟩,⟨⟨Z917,(R Z5755 u107 107),Z917,Z917⟩,⟨Z2061,Z6572,Z2061,Z2061⟩,Z3422,Z5045⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5257 u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u120 Z1212 120),(R Z5972 u80 80),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2521 57),(R (R Z6998 u28 28) u47 47),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3737⟩,⟨⟨(R u65 Z415 65),(R Z5486 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1577,Z6154,Z1577,Z1577⟩,⟨(R Z2850 u56 56),(R Z7591 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4119 u127 127)⟩,⟨⟨Z695,(R Z5616 u127 127),Z695,Z695⟩,⟨(R u116 (R u99 Z1854 99) 116),(R Z6368 u18 18),(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z5777,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2151,(R Z6662 u47 47),Z2151,Z2151⟩,Z3475,(R (R Z5098 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z5306 u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z6012,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z7091 u18 18),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3786⟩,⟨⟨Z493,(R Z5511 u93 93),Z493,Z493⟩,⟨(R (R Z1655 u80 80) u128 128),Z6214,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2946 57),(R Z7727 u47 47),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4353 u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z5639 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z6428,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,(R (R Z3234 u47 47) u64 64),(R Z4965 u127 127)⟩,⟨⟨Z1076,(R Z5802 u107 107),Z1076,Z1076⟩,⟨(R Z2212 u47 47),(R Z6745 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3534,(R Z5128 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5133 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5809 u107 107),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z2247,Z6813,Z2247,Z2247⟩,Z3550⟩,⟨⟨(R u7 Z304 7),(R Z5419 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1358,Z6026,Z1358,Z1358⟩,⟨(R u116 (R u99 Z2647 99) 116),Z7158,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3803⟩,⟨⟨(R u76 Z522 76),(R Z5516 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u1 Z1666 1),Z6232,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2951 121),(R Z7743 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4387 u93 93) u107 107)⟩,⟨⟨(R Z754 u80 80),(R (R Z5649 u117 117) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u38 Z1928 38),(R Z6440 u47 47),(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3321,(R (R Z4978 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5166 u84 84) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),(R (R Z5837 u109 109) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2313,(R Z6891 u28 28),Z2313,Z2313⟩,Z3609⟩,⟨⟨(R u71 Z331 71),Z5441,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,(R Z6064 u28 28),Z1389,Z1389⟩,⟨Z2729,(R Z7333 u28 28),Z2729,Z2729⟩,Z3860⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5560 u93 93) u109 109),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1752,(R (R Z6296 u18 18) u80 80),Z1752,Z1752⟩,(R u126 (R u121 Z2997 121) 126),(R Z4483 u109 109)⟩,⟨⟨(R u65 Z851 65),(R Z5689 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2012 71),(R Z6524 u47 47),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3373,(R (R Z5025 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5230 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),(R (R Z5871 u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6929 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3707⟩,⟨⟨(R u71 Z364 71),(R Z5472 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1472 u30 30),(R Z6116 u18 18),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z7523 u18 18) u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3882⟩,⟨⟨Z652,(R (R (R Z5583 u93 93) u117 117) u127 127),Z652,Z652⟩,⟨Z1833,(R Z6348 u80 80),Z1833,Z1833⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4643 u109 109)⟩,⟨⟨Z940,(R Z5762 u109 109),Z940,Z940⟩,⟨(R u120 Z2075 120),Z6600,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3441,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5283 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u84 84),Z5982,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7050 u47 47),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3759⟩,⟨⟨(R u65 Z430 65),(R Z5493 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6178 u18 18),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7607,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4199 u93 93)⟩,⟨⟨(R Z702 u80 80),(R (R Z5624 u107 107) u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u116 Z1861 116),(R Z6384 u18 18),(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u126 Z3199 126),(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z1038,(R Z5788 u127 127),Z1038,Z1038⟩,⟨Z2164,(R Z6690 u47 47),Z2164,Z2164⟩,Z3506,(R (R Z5105 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5148 u84 84) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R (R Z5816 u107 107) u127 127),Z1108,Z1108⟩,⟨Z2254,(R Z6844 u28 28),Z2254,Z2254⟩,Z3568⟩,⟨⟨(R u7 Z314 7),(R Z5425 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),Z6034,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u116 Z2694 116),(R Z7193 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3809⟩,⟨⟨(R u76 Z575 76),(R (R Z5523 u93 93) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1695 65),Z6244,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2955 121),(R (R Z7756 u28 28) u47 47),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R Z781 u12 12),(R Z5668 u117 117),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u38 Z1936 38),(R Z6456 u28 28),(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3326,Z4989⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5176 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),(R Z5842 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2320 u46 46),Z6896,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3615⟩,⟨⟨(R u7 Z335 7),Z5447,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,Z6080,Z1393,Z1393⟩,⟨Z2738,Z7364,Z2738,Z2738⟩,Z3864⟩,⟨⟨Z615,(R (R (R Z5565 u93 93) u109 109) u127 127),Z615,Z615⟩,⟨(R Z1761 u102 102),(R (R Z6310 u28 28) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u57 Z3021 57),(R Z4575 u117 117)⟩,⟨⟨Z897,Z5696,Z897,Z897⟩,⟨(R u71 Z2019 71),(R Z6546 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382,(R Z5030 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5241,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1187,Z5958,Z1187,Z1187⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6941 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3713⟩,⟨⟨(R Z386 u80 80),(R (R Z5477 u107 107) u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1553,Z6128,Z1553,Z1553⟩,⟨Z2825,(R Z7535 u18 18),Z2825,Z2825⟩,Z3886⟩,⟨⟨Z663,(R Z5594 u117 117),Z663,Z663⟩,⟨(R u99 Z1846 99),(R Z6356 u18 18),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u116 Z3106 116),(R Z4679 u117 117)⟩,⟨⟨Z958,Z5768,Z958,Z958⟩,⟨(R u57 Z2086 57),Z6614,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3451,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5294 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5992 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2586 u18 18) u52 52) u58 58),Z7063,(R (R (R Z2586 u18 18) u52 52) u58 58),(R (R (R Z2586 u18 18) u52 52) u58 58)⟩,Z3775⟩,⟨⟨(R u26 Z450 26),(R Z5499 u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1606,Z6188,Z1606,Z1606⟩,⟨(R u57 Z2939 57),Z7637,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4219 u107 107)⟩,⟨⟨(R u7 Z707 7),(R (R Z5628 u109 109) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u38 Z1874 38),(R Z6398 u18 18),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u126 Z3207 126),Z4954⟩,⟨⟨Z1049,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1049,Z1049⟩,⟨Z2183,(R Z6708 u47 47),Z2183,Z2183⟩,Z3521,(R (R (R Z5114 u84 84) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5153 u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,(R (R Z5822 u109 109) u127 127),Z1124,Z1124⟩,⟨Z2280,(R Z6878 u47 47),Z2280,Z2280⟩,Z3574⟩,⟨⟨(R u71 Z318 71),(R (R Z5430 u93 93) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1370,(R Z6044 u80 80),Z1370,Z1370⟩,⟨(R u116 Z2700 116),(R Z7287 u47 47),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3830⟩,⟨⟨(R u76 Z586 76),(R Z5530 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1703 65),Z6260,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2959 121),(R Z7788 u47 47),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4416 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5674 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u38 Z1949 38) u46 46),Z6476,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,Z3341,Z5000⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5186 u84 84) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),(R Z5852 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6909,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3658⟩,⟨⟨(R u7 Z339 7),Z5452,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u76 Z1439 76),(R Z6090 u47 47),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2744,(R (R Z7447 u28 28) u80 80),Z2744,Z2744⟩,Z3874⟩,⟨⟨Z623,(R Z5570 u93 93),Z623,Z623⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R Z6320 u80 80),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,(R u57 Z3031 57),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R Z913 u84 84),(R Z5707 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2030,(R (R Z6558 u28 28) u47 47),Z2030,Z2030⟩,Z3388,Z5037⟩⟩,⟨⟨⟨Z164,(R Z5246 u127 127),Z164,Z164⟩,⟨(R Z1205 u56 56),Z5966,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2509 57),(R Z6993 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3722⟩,⟨⟨(R u1 Z398 1),(R Z5482 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1560,Z6148,Z1560,Z1560⟩,⟨Z2842,(R Z7578 u28 28),Z2842,Z2842⟩,(R Z4092 u109 109)⟩,⟨⟨Z683,Z5612,Z683,Z683⟩,⟨(R u116 (R u99 Z1850 99) 116),(R (R Z6363 u18 18) u28 28),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4695 u117 117)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5773 u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 Z2119 121),Z6654,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3470,(R Z5089 u84 84)⟩⟩,⟨⟨⟨Z268,Z5301,Z268,Z268⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z6006,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨Z2613,(R Z7074 u80 80),Z2613,Z2613⟩,Z3782⟩,⟨⟨(R u76 Z467 76),(R (R Z5505 u117 117) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6200,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2943 57),(R Z7682 u47 47),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u7 Z719 7),Z5633,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1888,(R Z6410 u28 28),Z1888,Z1888⟩,Z3229,Z4960⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5798 u107 107) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2188,Z6723,Z2188,Z2188⟩,Z3527,(R (R Z5123 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5159 u84 84) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,(R (R Z5827 u109 109) u127 127),Z1128,Z1128⟩,⟨(R u76 Z2286 76),(R Z6887 u18 18),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3591⟩,⟨⟨(R u71 Z324 71),Z5436,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1376,Z6052,Z1376,Z1376⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7302 u80 80),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3840⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5552 u93 93) u107 107),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u38 Z1724 38),Z6280,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2963 121),(R Z7837 u47 47),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4455 u117 117)⟩,⟨⟨(R u65 Z843 65),(R (R Z5679 u107 107) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),Z6512,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3355,(R (R Z5021 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5214 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),(R (R Z5859 u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6923,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3689⟩,⟨⟨(R u7 Z343 7),Z5467,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1461,Z6104,Z1461,Z1461⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7497 u18 18),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3878⟩,⟨⟨(R Z647 u109 109),(R (R Z5577 u93 93) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R Z6334 u80 80),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,(R u121 Z3046 121),(R Z4627 u109 109)⟩,⟨⟨Z924,(R Z5756 u107 107),Z924,Z924⟩,⟨(R u120 Z2062 120),Z6580,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3424,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5269 u109 109),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u120 Z1217 120),(R Z5974 u18 18),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2522 57),Z7003,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3738⟩,⟨⟨(R u65 Z418 65),(R (R Z5487 u109 109) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1584,(R Z6160 u47 47),Z1584,Z1584⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7592 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨Z696,(R (R Z5617 u107 107) u109 109),Z696,Z696⟩,⟨Z1857,(R Z6370 u18 18),Z1857,Z1857⟩,(R u62 Z3181 62),(R Z4732 u127 127)⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5778 u127 127),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6664 u47 47),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3498,(R Z5100 u84 84)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z5308 u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1341,Z6014,Z1341,Z1341⟩,⟨(R u116 (R u99 Z2642 99) 116),(R Z7097 u28 28),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3787⟩,⟨⟨(R Z514 u12 12),(R (R Z5512 u93 93) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6216,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 Z2947 57),(R Z7733 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4367 u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z5642 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z6432,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,(R (R Z3235 u47 47) u64 64),(R Z4966 u93 93)⟩,⟨⟨Z1079,(R (R Z5803 u107 107) u117 117),Z1079,Z1079⟩,⟨Z2242,(R Z6764 u80 80),Z2242,Z2242⟩,Z3545,(R (R Z5129 u84 84) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25350 ok25350)
