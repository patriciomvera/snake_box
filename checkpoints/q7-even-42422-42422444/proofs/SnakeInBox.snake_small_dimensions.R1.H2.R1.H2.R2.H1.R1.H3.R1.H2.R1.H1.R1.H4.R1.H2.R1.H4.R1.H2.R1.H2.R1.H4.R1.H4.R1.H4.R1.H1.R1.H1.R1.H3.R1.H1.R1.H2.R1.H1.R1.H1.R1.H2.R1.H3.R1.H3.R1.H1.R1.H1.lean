import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37304 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292929096) (lf 90117) (lf 90117)) (node (lf 1564831) (lf 100061598400566) (lf 1564831) (lf 1564831)) (node (lf 1581121) (lf 1130493675819008012) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 7969741119849947774998) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205138888510980100) (lf 864774696171208728) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 112155286896698) (lf 15503646887) (lf 15503646887)) (node (lf 48933703852103) (lf 1130500274633703462) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445818464107209818288) (lf 891813892429758502) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1187981) (lf 1080949679992668188) (lf 1187981) (lf 1187981)) (node (lf 7449468967) (lf 8855473088855513284672) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1130525566220091472) (lf 16040845519) (lf 16040845519)) (node (lf 3293453) (lf 1071971072872398928) (lf 3293453) (lf 3293453))) (node (node (lf 819738705199775878) (lf 136350985306156) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638307680295) (lf 8855464092651374805076) (lf 34638307680295) (lf 34638307680295)) (node (lf 16644776148) (lf 7010429357724455305228) (lf 16644776148) (lf 16644776148)) (lf 3244399))) (node (node (node (lf 1597573) (lf 126453166162010) (lf 1597573) (lf 1597573)) (node (lf 105563720745104) (lf 1116998272918487094) (lf 105563720745104) (lf 105563720745104)) (node (lf 5033730115) (lf 138001058529300) (lf 5033730115) (lf 5033730115)) (node (lf 2040039) (lf 7305793441184017317910) (lf 2040039) (lf 2040039))) (node (node (lf 80999653353768227677749252) (lf 8412634115505134338072) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515685) (lf 1035944469373550650) (lf 1515685) (lf 1515685)) (node (lf 99740291233317385788735498) (lf 1130514568553513002) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056518695862450) (lf 882806693443436586) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 8855473069064303984668) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605713) (lf 1080980466318344264) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178579089) (lf 6124994647185017716744) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293463) (lf 8191291221909447508030) (lf 3293463) (lf 3293463))) (node (node (lf 101715094462601) (lf 819754094268170292) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 136354743484506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 828755799320117260) (lf 794719) (lf 794719)) (lf 85771235835932))) (node (node (node (lf 4630585349) (lf 16644137066) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 8855392018564662329398) (lf 15235113123) (lf 15235113123)) (node (lf 55530505150531) (lf 1103489670912180246) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906480301) (lf 891813891624452122) (lf 15906480301) (lf 15906480301))) (node (node (lf 385041) (lf 83569998037016) (lf 385041) (lf 385041)) (node (lf 783720904639398026) (lf 126450951569466) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 134703463465030) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105581) (lf 936849889374634032) (lf 2105581) (lf 2105581))) (node (node (lf 46732801187861) (lf 1116992774689177644) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686381) (lf 1080990361923141704) (lf 16174686381) (lf 16174686381)) (node (lf 396363501956268052) (lf 7969741112153366380552) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3162411) (lf 8781650096957661364312) (lf 3162411) (lf 3162411))) (node (node (lf 50031738724379) (lf 1035926877187407924) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 1035953265735155812) (lf 16711622837) (lf 16711622837)) (node (lf 6510329936) (lf 7969885229540465754124) (lf 6510329936) (lf 6510329936)) (lf 100064618414134))) (node (node (node (lf 13221798021) (lf 7822230218754297856024) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 1117018064128081974) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878448541828) (lf 1130514567479771162) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407076245678) (lf 936849888569327652) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 810733700873879580) (lf 1695883) (lf 1695883)) (node (lf 130304007577741) (lf 954868681233039424) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 1103490773510832196) (lf 7449747535) (lf 7449747535)) (node (lf 3252619) (lf 891820490707484740) (lf 3252619) (lf 3252619))) (node (node (lf 117110136348821) (lf 94564040376364) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 1117018065604477004) (lf 12148170899) (lf 12148170899)) (node (lf 6375923735) (lf 7305793433487435923464) (lf 6375923735) (lf 6375923735)) (lf 3162439)) (node (node (lf 1946370068) (lf 1026919677798645812) (lf 1946370068) (lf 1946370068)) (node (lf 4362592315) (lf 1130496974085505032) (lf 4362592315) (lf 4362592315)) (node (lf 55531914428452) (lf 1071957876316946452) (lf 55531914428452) (lf 55531914428452)) (lf 9328869434)))) (node (node (node (node (lf 286727) (lf 126452897726536) (lf 286727) (lf 286727)) (node (lf 14966579355) (lf 100062672142390) (lf 14966579355) (lf 14966579355)) (node (lf 4362584112) (lf 138001058463756) (lf 4362584112) (lf 4362584112)) (node (lf 131407143526567) (lf 7674638250666331865110) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10268778629) (lf 8855301930079440338968) (lf 10268778629) (lf 10268778629)) (node (lf 11208532105) (lf 126450682888250) (lf 11208532105) (lf 11208532105)) (node (lf 44535120437257) (lf 1130511269750145062) (lf 44535120437257) (lf 44535120437257)) (node (lf 6577340466) (lf 999900283486847014) (lf 6577340466) (lf 6577340466))) (node (node (lf 11879456905) (lf 1117009266290098204) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 1117024661869035584) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 1130534362850115672) (lf 53331750412361) (lf 53331750412361)) (node (lf 3244303) (lf 7305793463174249873470) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 1080958476085887020) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 1117019165652992084) (lf 105015777091735) (lf 105015777091735)) (node (lf 16644776088) (lf 7674512144379207122956) (lf 16644776088) (lf 16644776088)) (lf 3187075))) (node (node (node (lf 1597575) (lf 131950724382810) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 1035927976699035702) (lf 2617548835) (lf 2617548835)) (node (lf 6644392003) (lf 1130517865612050452) (lf 6644392003) (lf 6644392003)) (node (lf 2040049) (lf 7674737329858134196246) (lf 2040049) (lf 2040049))) (node (node (lf 112710479126669) (lf 8412670144302153367576) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450121) (lf 125351037190202) (lf 1450121) (lf 1450121)) (node (lf 113263389532298) (lf 1130534359763107882) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007221) (lf 999900283755282474) (lf 2007221) (lf 2007221))) (node (node (lf 12013723795) (lf 810742495758942252) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 131948912263240) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 131955422773392) (lf 7305586267904576503816) (lf 131955422773392) (lf 131955422773392)) (node (lf 3277083) (lf 8781650082664010203198) (lf 3277083) (lf 3277083))) (node (node (lf 12416393365) (lf 1116992775226048564) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974297) (lf 131948912394330) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376087631) (lf 7969786150348663422988) (lf 6376087631) (lf 6376087631)) (lf 94567328596012))) (node (node (node (lf 2483200005) (lf 702645111196188696) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 1035927976699183158) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 1130517865746268182) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211051) (lf 1071957876719599642) (lf 7584211051) (lf 7584211051))) (node (node (lf 253959) (lf 1026904285038542872) (lf 253959) (lf 253959)) (node (lf 95668988559498) (lf 16643866682) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724033677) (lf 138002669437008) (lf 114912724033677) (lf 114912724033677)) (node (lf 901182) (lf 7305766433879904206896) (lf 901182) (lf 901182))) (node (node (lf 99516071190675) (lf 94564040261676) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174817457) (lf 136355548889160) (lf 16174817457) (lf 16174817457)) (node (lf 119311307530389) (lf 891813890416492552) (lf 119311307530389) (lf 119311307530389)) (lf 3309867)) (node (node (lf 85231410240267290920763402) (lf 1117004869854134324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622809) (lf 136354743533668) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 7231799298206673846292) (lf 6913040483) (lf 6913040483)) (lf 100064887046198))) (node (node (node (lf 188423) (lf 7822239225953552613400) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 1080963973644107830) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528771) (lf 1130534358689366042) (lf 4899528771) (lf 4899528771)) (node (lf 7584202800) (lf 7305766427282834440228) (lf 7584202800) (lf 7584202800))) (node (node (lf 1433759) (lf 7822239228152575868956) (lf 1433759) (lf 1433759)) (node (lf 1062946280693907596) (lf 1026926274868363328) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 1103500669115629636) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 999906881764573252) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957885309074) (lf 136350985158700) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 1117024662674341964) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 7969885227341442498568) (lf 1777753) (lf 1777753)) (lf 3342663)) (node (node (lf 86322065875085) (lf 136351522226228) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148527) (lf 1130507969201946632) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369543845) (lf 7969885233938512265236) (lf 15369543845) (lf 15369543845)) (lf 7114014727)))) (node (node (node (node (lf 286739) (lf 112159514902604) (lf 286739) (lf 286739)) (node (lf 12953313437) (lf 7527136373262611120182) (lf 12953313437) (lf 12953313437)) (node (lf 12953575601) (lf 1130517865075179532) (lf 12953575601) (lf 12953575601)) (node (lf 131407143297191) (lf 891813891356016662) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 352267) (lf 83569326751768) (lf 352267) (lf 352267)) (node (lf 1450151) (lf 954875276826345530) (lf 1450151) (lf 1450151)) (node (lf 1663051) (lf 1130522264866586662) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 7674728331454972461094) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 136349911564316) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 1035940071326974024) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 7305541231908302716936) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178773) (lf 8781532989073698357310) (lf 3178773) (lf 3178773))) (node (node (lf 48380189523988) (lf 1035922479409578028) (lf 48380189523988) (lf 48380189523988)) (node (lf 100617327796375) (lf 125351037239386) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 7305586270103599759372) (lf 50033349713947) (lf 50033349713947)) (lf 819738704393715736))) (node (node (node (lf 1335443) (lf 126450683084811) (lf 1335443) (lf 1335443)) (node (lf 6644129827) (lf 7822338321638029361206) (lf 6644129827) (lf 6644129827)) (node (lf 15235326147) (lf 1130488178931875862) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 8781623039076013375510) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552966797) (lf 83569326899224) (lf 112711552966797) (lf 112711552966797)) (node (lf 32438747504683) (lf 16643735610) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921925) (lf 1130512369932877872) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130777) (lf 7969849217236121141290) (lf 16712130777) (lf 16712130777))) (node (node (lf 7748434236364146507923) (lf 1116991675177533484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333678096) (lf 7114326088) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107603027) (lf 828747002958528520) (lf 6107603027) (lf 6107603027)) (node (lf 3227941) (lf 7969930297422576746566) (lf 3227941) (lf 3227941))) (node (node (lf 119309428007061) (lf 864790089333997620) (lf 119309428007061) (lf 119309428007061)) (node (lf 136902151184567) (lf 125351439925344) (lf 136902151184567) (lf 136902151184567)) (node (lf 14966964382) (lf 936849886958714892) (lf 14966964382) (lf 14966964382)) (lf 94567328989228))) (node (node (node (lf 10000343173) (lf 7822194189957278826520) (lf 10000343173) (lf 10000343173)) (node (lf 12148056227) (lf 1026920777310273590) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311491) (lf 1130493676758532122) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960551) (lf 828755800930730020) (lf 7449960551) (lf 7449960551))) (node (node (lf 81605370723245044590002182) (lf 1117019161626460184) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 105560230395968) (lf 24741897609229) (lf 24741897609229)) (node (lf 936861435992506508) (lf 138004682702958) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17249018049) (lf 7969930285327948841008) (lf 17249018049) (lf 17249018049))) (node (node (lf 117110136283283) (lf 136350985044012) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 954875278302806092) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070630109332) (lf 999900281473581064) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3309873)) (node (node (lf 87421711769747) (lf 8855392017465150701620) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576050203) (lf 136355548889194) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 828753600833699860) (lf 15369789635) (lf 15369789635)) (lf 100064887128118))) (node (node (node (lf 1237127) (lf 8486322012608304431128) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 954868679756480570) (lf 56628540203047) (lf 56628540203047)) (node (lf 113263053914246) (lf 138001058660388) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175194321) (lf 7674737337554715590692) (lf 16175194321) (lf 16175194321))) (node (node (lf 1187857) (lf 8855256896282189807644) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 136352327483456) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 1130517868967493702) (lf 14027448519) (lf 14027448519)) (node (lf 3227913) (lf 972886383511928902) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 954857685043019820) (lf 1237015) (lf 1237015)) (node (lf 3557064724) (lf 1080980466318393428) (lf 3557064724) (lf 3557064724)) (node (lf 6510288969) (lf 8191327221019652587528) (lf 6510288969) (lf 6510288969)) (lf 3293515)) (node (node (lf 2080595991) (lf 1117019163505508404) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372719) (lf 1130517864806744072) (lf 106115691372719) (lf 106115691372719)) (node (lf 56631493189671) (lf 7305604289999667413014) (lf 56631493189671) (lf 56631493189671)) (lf 131950724382778)))) (node (node (node (node (lf 1106053) (lf 6443188235) (lf 1106053) (lf 1106053)) (node (lf 12953264273) (lf 8412580088802280210486) (lf 12953264273) (lf 12953264273)) (node (lf 17248559281) (lf 1130488178797658132) (lf 17248559281) (lf 17248559281)) (node (lf 16711999717) (lf 1071957876451164182) (lf 16711999717) (lf 16711999717))) (node (node (lf 1400971) (lf 136349642981400) (lf 1400971) (lf 1400971)) (node (lf 12416589989) (lf 1080976068271767610) (lf 12416589989) (lf 12416589989)) (node (lf 58829979607107) (lf 138001058709546) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056371) (lf 7969930279830390702118) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 8486529180390187106332) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 116554675683400) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 7305577260705321746440) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293461) (lf 8781541996272953114686) (lf 3293461) (lf 3293461))) (node (node (lf 119307280507029) (lf 136350985437228) (lf 119307280507029) (lf 119307280507029)) (node (lf 7010591510958326464662) (lf 16643784794) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033282596890) (lf 6272586616372495335436) (lf 50033282596890) (lf 50033282596890)) (lf 136349643497496))) (node (node (node (lf 1089541) (lf 126450951569415) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 954863182601158710) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 1130500273559961622) (lf 14161633475) (lf 14161633475)) (node (lf 16175177933) (lf 828753601236353050) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046286980976582794) (lf 1080947480969560088) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90067113590792198824411146) (lf 131948912312378) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336164282380) (lf 1130525564072607792) (lf 42336164282380) (lf 42336164282380)) (node (lf 16711884985) (lf 8191291210914331230250) (lf 16711884985) (lf 16711884985))) (node (node (lf 29139004497941) (lf 819749696221659180) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 125351439925320) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 828753600028393480) (lf 1744981) (lf 1744981)) (node (lf 3227943) (lf 8781650087062056714310) (lf 3227943) (lf 3227943))) (node (node (lf 7969822186296669536392) (lf 918833285130944564) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526453) (lf 136354877718624) (lf 12953526453) (lf 12953526453)) (node (lf 14966964382) (lf 7969849200743446724620) (lf 14966964382) (lf 14966964382)) (lf 918833289358835764))) (node (node (node (lf 11074117765) (lf 8855211858086892765208) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 136351656443958) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311429) (lf 138001058578458) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957436235982) (lf 7969786163542802956324) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1433745) (lf 8412490002516081475612) (lf 1433745) (lf 1433745)) (node (lf 130304007577771) (lf 1117004870659440704) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 1130517868430622782) (lf 1695823) (lf 1695823)) (node (lf 3187075) (lf 936853188446388286) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235077) (lf 8855301941074556616748) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959840803) (lf 1080976068271882316) (lf 3959840803) (lf 3959840803)) (node (lf 6376071239) (lf 7674701293364533772296) (lf 6376071239) (lf 6376071239)) (lf 3227973)) (node (node (lf 85772310036618) (lf 1035926877187555380) (lf 85772310036618) (lf 85772310036618)) (node (lf 34088820228122) (lf 1130485978969063432) (lf 34088820228122) (lf 34088820228122)) (node (lf 1035953273856082082) (lf 891813891221798932) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 9328721978))) (node (node (node (lf 40133852209157) (lf 1035911484024504344) (lf 40133852209157) (lf 40133852209157)) (node (lf 88859811120685952352403462) (lf 1035933474257109050) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 1130517866685792292) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177905) (lf 828759099599880230) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288473609) (lf 136349911302172) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 8486529200181396406336) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1130517869235929162) (lf 14966972619) (lf 14966972619)) (node (lf 3178765) (lf 972888582535184458) (lf 3178765) (lf 3178765))) (node (node (lf 100615582834835) (lf 94564443177004) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 1080980466318442580) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332377) (lf 6124985642184786214924) (lf 53332287332377) (lf 53332287332377)) (lf 3244369)) (node (node (lf 6375596055) (lf 864791188308705334) (lf 6375596055) (lf 6375596055)) (node (lf 105565935550622) (lf 1103463281961631756) (lf 105565935550622) (lf 105565935550622)) (node (lf 16040911075) (lf 7969732112650693017622) (lf 16040911075) (lf 16040911075)) (lf 105562445267008))))) (node (node (node (node (node (lf 155653) (lf 9060483144) (lf 155653) (lf 155653)) (node (lf 1826975) (lf 100062001053750) (lf 1826975) (lf 1826975)) (node (lf 4362584112) (lf 1130494775330652172) (lf 4362584112) (lf 4362584112)) (node (lf 16577781959) (lf 828755799991205910) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205143286557491204) (lf 864774697781821464) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 6040387642) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 134702523793446) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 909828290939273254) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 136349911416860) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 1117019164310814784) (lf 7449600047) (lf 7449600047)) (node (lf 8781650092566125297862) (lf 1130534362313244752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3326221) (lf 999917876880851032) (lf 3326221) (lf 3326221))) (node (node (lf 819742003801809030) (lf 1026915279752134700) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 34638307581975) (lf 1117018066141347924) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564360344) (lf 7231790286609372577804) (lf 14564360344) (lf 14564360344)) (lf 3285391))) (node (node (node (lf 1138823) (lf 7114276871) (lf 1138823) (lf 1138823)) (node (lf 105563720712336) (lf 954863182198407222) (lf 105563720712336) (lf 105563720712336)) (node (lf 5033746499) (lf 1130507970007253012) (lf 5033746499) (lf 5033746499)) (node (lf 16712081637) (lf 7674728322658879438870) (lf 16712081637) (lf 16712081637))) (node (node (lf 81000833945388945089052676) (lf 8855355973274968883224) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351817) (lf 1080980466318344250) (lf 1351817) (lf 1351817)) (node (lf 113813212455107) (lf 1130517867088445482) (lf 113813212455107) (lf 113813212455107)) (node (lf 2040053) (lf 891813892698193962) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 1117019161894895644) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 136353669611592) (lf 62126769446957) (lf 62126769446957)) (node (lf 131955422773452) (lf 6493929528659879837704) (lf 131955422773452) (lf 131955422773452)) (node (lf 3162395) (lf 8781587032269226901566) (lf 3162395) (lf 3162395))) (node (node (lf 119307280507017) (lf 8412535051706494795828) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653868811560468630) (lf 126450951569498) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338079) (lf 7969759128750899150860) (lf 6510338079) (lf 6510338079)) (lf 1026906486276390940))) (node (node (node (lf 1409392645) (lf 136355549077616) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 1117009268034928694) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 1130511268676403222) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080994217999302828) (lf 936849887898239002) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 647185) (lf 1080947480969609240) (lf 647185) (lf 647185)) (node (lf 783720904639398026) (lf 1080990361923141690) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 138001998348358) (lf 112713566560397) (lf 112713566560397)) (node (lf 140754267570412) (lf 972878686393663536) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 83417800140907063963435012) (lf 864785690750566444) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607917) (lf 136354877718600) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734747664404) (lf 7969786148149640167432) (lf 46734747664404) (lf 46734747664404)) (lf 3195179)) (node (node (lf 50029859659795) (lf 98963160629300) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953526425) (lf 8855473108646722584676) (lf 12953526425) (lf 12953526425)) (node (lf 53332622901328) (lf 8191246158425383026700) (lf 53332622901328) (lf 53332622901328)) (lf 918834388870463542))) (node (node (node (lf 7231862348606289805445) (lf 810731502253277208) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 1035927976967716918) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276495052932) (lf 1130517866014703642) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1974385) (lf 972878685588357156) (lf 1974385) (lf 1974385))) (node (node (lf 1302663) (lf 8486313007608072929308) (lf 1302663) (lf 1302663)) (node (lf 130303739076749) (lf 8855392024062220468288) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 1130512371275055172) (lf 5302214727) (lf 5302214727)) (node (lf 3260675) (lf 909834889216999492) (lf 3260675) (lf 3260675))) (node (node (lf 117110136283269) (lf 94564443029548) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388643) (lf 1035940071595622476) (lf 12282388643) (lf 12282388643)) (node (lf 51682952757318) (lf 7674728314962298044424) (lf 51682952757318) (lf 51682952757318)) (lf 3211591)) (node (node (lf 15944663597068) (lf 1035926877187604532) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362592311) (lf 1130500272620437512) (lf 4362592311) (lf 4362592311)) (node (lf 6778552356) (lf 8191210134026410508308) (lf 6778552356) (lf 6778552356)) (lf 9328918586)))) (node (node (node (node (lf 548871) (lf 9060565064) (lf 548871) (lf 548871)) (node (lf 12819095703) (lf 1080963973643714614) (lf 12819095703) (lf 12819095703)) (node (lf 532528) (lf 1130507969470382092) (lf 532528) (lf 532528)) (node (lf 127008828350631) (lf 7969786155846221561878) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 684626317392527492) (lf 918817891968155672) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1368229) (lf 7114129466) (lf 1368229) (lf 1368229)) (node (lf 48933166948361) (lf 1130512369261789222) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056437) (lf 1071957877524906022) (lf 2056437) (lf 2056437))) (node (node (lf 14026940553) (lf 85768350154780) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 954875276826345544) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 1130534363252768862) (lf 62127843434569) (lf 62127843434569)) (node (lf 3260687) (lf 7453367415764194721854) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346069) (lf 136350985355308) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107859607) (lf 1080980466318524500) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006204568) (lf 7969660049559096819724) (lf 136354006204568) (lf 136354006204568)) (lf 3219847))) (node (node (node (lf 1204363) (lf 16644137050) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 100062672257078) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 1130522263658627092) (lf 13356277955) (lf 13356277955)) (node (lf 136355549855972) (lf 7969885235038023893014) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 112711552868493) (lf 954846691000483864) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515657) (lf 126450683035706) (lf 1515657) (lf 1515657)) (node (lf 112163810721930) (lf 138001058758704) (lf 112163810721930) (lf 112163810721930)) (node (lf 16712130791) (lf 1071957877793341482) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 810742496966901804) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678124) (lf 16643735624) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 131955422757008) (lf 7674521149379438624776) (lf 131955422757008) (lf 131955422757008)) (node (lf 3293467) (lf 7674737355146901635140) (lf 3293467) (lf 3293467))) (node (node (lf 14563877013) (lf 98962086772788) (lf 14563877013) (lf 14563877013)) (node (lf 136901614297269) (lf 16643866714) (lf 136901614297269) (lf 136901614297269)) (node (lf 6376087583) (lf 882806691430170636) (lf 6376087583) (lf 6376087583)) (lf 94562832187399))) (node (node (node (lf 4630683653) (lf 8486204919017992585240) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 100062672404534) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926090784102505085681668) (lf 1130522263792844822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584211047) (lf 8191210137324945391642) (lf 7584211047) (lf 7584211047))) (node (node (lf 385055) (lf 8855464059666025971736) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 136355548889146) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 134704671424600) (lf 130306155323533) (lf 130306155323533)) (node (lf 770110) (lf 7969849220534656024624) (lf 770110) (lf 770110))) (node (node (lf 117108257235091) (lf 1026915279751823404) (lf 117108257235091) (lf 117108257235091)) (node (lf 8855301943827497320592) (lf 954875277229064268) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 117112149942421) (lf 909828288926007304) (lf 117112149942421) (lf 117112149942421)) (lf 3178801)) (node (node (lf 85232590831888008332066826) (lf 954862083089530932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9150449853405433594008) (lf 1080990361923174502) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 7181475939) (lf 6272631656766815633428) (lf 7181475939) (lf 7181475939)) (lf 1035927978913873974))) (node (node (node (lf 319495) (lf 819738701105381400) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 136351656525878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6912811079) (lf 1130494776941264932) (lf 6912811079) (lf 6912811079)) (node (lf 7583957040) (lf 7674701308757696561188) (lf 7583957040) (lf 7583957040))) (node (node (lf 1695903) (lf 819740900128636956) (lf 1695903) (lf 1695903)) (node (lf 1062944631225090188) (lf 1035933474257322048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 1130525565414785092) (lf 7449731143) (lf 7449731143)) (node (lf 3350935) (lf 1071964475802632260) (lf 3350935) (lf 3350935))) (node (node (lf 7822230218758660702340) (lf 7822338316140471222316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557179428) (lf 116554675732564) (lf 3557179428) (lf 3557179428)) (node (lf 6510288981) (lf 8191246156226359771144) (lf 6510288981) (lf 6510288981)) (lf 3162443)) (node (node (lf 10537312397) (lf 8486529193584326639668) (lf 10537312397) (lf 10537312397)) (node (lf 4228341815) (lf 1130511267736879112) (lf 4228341815) (lf 4228341815)) (node (lf 9003074083391570215076) (lf 7674755343157132083220) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 9060565050)))) (node (node (node (node (lf 548883) (lf 116557293027412) (lf 548883) (lf 548883)) (node (lf 12953313433) (lf 7822284278442500816950) (lf 12953313433) (lf 12953313433)) (node (lf 17248559295) (lf 1130525561656688652) (lf 17248559295) (lf 17248559295)) (node (lf 135805189808295) (lf 936849887629803542) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 614411) (lf 1026904284635660312) (lf 614411) (lf 614411)) (node (lf 12416508041) (lf 112156226453562) (lf 12416508041) (lf 12416508041)) (node (lf 50032947060803) (lf 1130525563401519142) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023603) (lf 7969876236634862157862) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 1035913683048071196) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 112157300195400) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 7969624018563054534664) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195157) (lf 7674737351848366751806) (lf 3195157) (lf 3195157))) (node (node (lf 10268893333) (lf 8855473077860397006892) (lf 10268893333) (lf 10268893333)) (node (lf 105015642742935) (lf 126450683084890) (lf 105015642742935) (lf 105015642742935)) (node (lf 51683154083914) (lf 7674521151578461880332) (lf 51683154083914) (lf 51683154083914)) (lf 83571943997464))) (node (node (node (lf 1597587) (lf 16644104288) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 918834385582129206) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 1130493676490096662) (lf 13624729795) (lf 13624729795)) (node (lf 58830516477995) (lf 8781650060673777647638) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 6346382602072256233604) (lf 1026904284635807768) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827026571307) (lf 125351037239354) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921869) (lf 1130514568956166192) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130745) (lf 8191210146121038413866) (lf 16712130745) (lf 16712130745))) (node (node (lf 1220629) (lf 819749694074175532) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333661712) (lf 131948912312392) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 745555) (lf 7305604282303086018568) (lf 745555) (lf 745555)) (node (lf 3309861) (lf 8191291226307494019142) (lf 3309861) (lf 3309861))) (node (node (lf 12416393353) (lf 864790091615698996) (lf 12416393353) (lf 12416393353)) (node (lf 12416639129) (lf 1080989262411497568) (lf 12416639129) (lf 12416639129)) (node (lf 1826974) (lf 972878683977744396) (lf 1826974) (lf 1826974)) (lf 1080958477897957420))) (node (node (node (lf 11074084997) (lf 774702704831594520) (lf 11074084997) (lf 11074084997)) (node (lf 15369281699) (lf 1035927976699232310) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182403) (lf 1130494776270176282) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449960527) (lf 7305676355290286866468) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187979) (lf 136349643259928) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 136352327336000) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697804) (lf 1130511271360757822) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17248952513) (lf 8191327243009885143088) (lf 17248952513) (lf 17248952513))) (node (node (lf 99516339658901) (lf 864785691287486508) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 8855392030659290234956) (lf 3557187619) (lf 3557187619)) (node (lf 9002984002601856041108) (lf 1071957875511640072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211583)) (node (node (lf 711654513434574986) (lf 1117009267900710964) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 32439015923739) (lf 1130480481410842632) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789603) (lf 6494019607249497178132) (lf 15369789603) (lf 15369789603)) (lf 1080963975187660854))) (node (node (node (lf 1368199) (lf 8855256894083166552088) (lf 1368199) (lf 1368199)) (node (lf 10846928735012479320070) (lf 105559156588602) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177349128326) (lf 1130507971080994852) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194289) (lf 7969885242734605287460) (lf 16175194289) (lf 16175194289))) (node (node (lf 1140957193) (lf 1116992773615435804) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 1026926274868412480) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 1103500669249847366) (lf 14966989007) (lf 14966989007)) (node (lf 3260681) (lf 999907981276201030) (lf 3260681) (lf 3260681))) (node (node (lf 30238650343447) (lf 8412670155297269645356) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973740181) (lf 136353669660756) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288921) (lf 5534689831825006821388) (lf 6510288921) (lf 6510288921)) (lf 3342667)) (node (node (lf 4228112411) (lf 1080962874132480052) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372703) (lf 1130522262853320712) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 828752501456273430) (lf 61029808136231) (lf 61029808136231)) (lf 16643473415)))) (node (node (node (node (lf 1138821) (lf 9328918618) (lf 1138821) (lf 1138821)) (node (lf 864778000343957648) (lf 8486367065097252634678) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1153027620231119024) (lf 1130494775867523092) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892581) (lf 7305766419586253045782) (lf 1892581) (lf 1892581))) (node (node (lf 1663115) (lf 7822338305145354944536) (lf 1663115) (lf 1663115)) (node (lf 11879620745) (lf 136353132675130) (lf 11879620745) (lf 11879620745)) (node (lf 99739700883462732043010058) (lf 1130507971483648042) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859795) (lf 8191327237512327004198) (lf 1859795) (lf 1859795))) (node (node (lf 3422773267) (lf 8855464061865049227292) (lf 3422773267) (lf 3422773267)) (node (lf 1450033) (lf 1026937269984591944) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 7674512142180183867400) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162391) (lf 7969903271426765963326) (lf 3162391) (lf 3162391))) (node (node (lf 10268893321) (lf 1117024660526858284) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361651925158) (lf 1035953265466703962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 7969732107153134878732) (lf 1826911) (lf 1826911)) (lf 810733704162213916))) (node (node (node (lf 872488965) (lf 1080990363466727526) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 8412670160794827784246) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 134702523662358) (lf 15235375299) (lf 15235375299)) (node (lf 16175177901) (lf 6494019610548032061466) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046286980775231620) (lf 136349643128856) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884478223274941366282) (lf 16643784762) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43985633050636) (lf 1130534360165761072) (lf 43985633050636) (lf 43985633050636)) (node (lf 9445854497302812229816) (lf 8191327239711350259754) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46731190542357) (lf 8412535047308448284716) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607919) (lf 1080989262411497544) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972254741) (lf 7231871349203642138632) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260711) (lf 8191291228506517274698) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 954862082686779444) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 131948912394336) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332690018385) (lf 8191210129628363997196) (lf 53332690018385) (lf 53332690018385)) (lf 98962086723595))) (node (node (node (lf 13221601413) (lf 1116987275788779544) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 8486529194683838267446) (lf 11611185285) (lf 11611185285)) (node (lf 125908377182341) (lf 1130507970409906202) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957436235950) (lf 855785095276511268) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1695889) (lf 8486276978811053899804) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 954868680561950784) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 1130522266477199422) (lf 5436465227) (lf 5436465227)) (node (lf 3195139) (lf 972881985465417790) (lf 3195139) (lf 3195139))) (node (node (lf 117110136316053) (lf 1116998272247398444) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840787) (lf 136353132789836) (lf 3959840787) (lf 3959840787)) (node (lf 6376071191) (lf 7969849198544423469064) (lf 6376071191) (lf 6376071191)) (lf 3260741)) (node (node (lf 86871821664394) (lf 98963160776756) (lf 86871821664394) (lf 86871821664394)) (node (lf 32438948806682) (lf 1130488177992351752) (lf 32438948806682) (lf 32438948806682)) (node (lf 1876069) (lf 936849887495585812) (lf 1876069) (lf 1876069)) (lf 112159514787898))) (node (node (node (lf 40133852274697) (lf 83569997725720) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282290339) (lf 105560230330426) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453701) (lf 1130525563267301412) (lf 44535120453701) (lf 44535120453701)) (node (lf 17248952529) (lf 7305703377987562766374) (lf 17248952529) (lf 17248952529))) (node (node (lf 5435957257) (lf 864776896402423836) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 1026926275271098432) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1130525565817438282) (lf 16040714443) (lf 16040714443)) (node (lf 3195149) (lf 999910180299456586) (lf 3195149) (lf 3195149))) (node (node (lf 100615985504407) (lf 1035922479141044268) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098977826827436180) (lf 136353669709908) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972287513) (lf 6272559594774731063308) (lf 48933972287513) (lf 48933972287513)) (lf 3342673)) (node (node (lf 6375858207) (lf 100060390441014) (lf 6375858207) (lf 6375858207)) (node (lf 105565935485086) (lf 1130484879725854732) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504007367) (lf 828753600967917590) (lf 15504007367) (lf 15504007367)) (lf 136352327852096))))) (node (node (node (node (node (lf 286725) (lf 125353386082376) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 1026920777309962294) (lf 10671579287) (lf 10671579287)) (node (lf 4362584112) (lf 1130496974353940492) (lf 4362584112) (lf 4362584112)) (node (lf 15503777959) (lf 7305676347593705472022) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205143287027277830) (lf 8412580072309605793816) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637157) (lf 6443040826) (lf 11879637157) (lf 11879637157)) (node (lf 48933166964745) (lf 138001058676774) (lf 48933166964745) (lf 48933166964745)) (node (lf 811059) (lf 936849888703545382) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 1117004868243521564) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 1080969471202246720) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1103503968992739416) (lf 1712209) (lf 1712209)) (node (lf 3162383) (lf 1071975470918910040) (lf 3162383) (lf 3162383))) (node (node (lf 819742003734659206) (lf 1035922479141093420) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34088551858198) (lf 1035944469642133588) (lf 34088551858198) (lf 34088551858198)) (node (lf 136354006204568) (lf 7305577262904345001996) (lf 136354006204568) (lf 136354006204568)) (lf 3342703))) (node (node (node (lf 1204359) (lf 9060565082) (lf 1204359) (lf 1204359)) (node (lf 105563586494608) (lf 100062001168438) (lf 105563586494608) (lf 105563586494608)) (node (lf 5570617411) (lf 1130512368053829652) (lf 5570617411) (lf 5570617411)) (node (lf 1974501) (lf 7969876227838769135638) (lf 1974501) (lf 1974501))) (node (node (lf 81000834017446539126980612) (lf 1117004867975086104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 136353669611578) (lf 12416589961) (lf 12416589961)) (node (lf 927853687049044106) (lf 1130522265135022122) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 936849888971980842) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 136349911695388) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672337) (lf 6443188296) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912791199888) (lf 828744803935240200) (lf 114912791199888) (lf 114912791199888)) (node (lf 3195163) (lf 8191327250706466537534) (lf 3195163) (lf 3195163))) (node (node (lf 119309428007063) (lf 819754095341912116) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719541) (lf 1080990361923141722) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338079) (lf 828759097855049740) (lf 6510338079) (lf 6510338079)) (lf 136349911965724))) (node (node (node (lf 2483134469) (lf 136355549110384) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 100062001315894) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 1130512368188047382) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 972878684917268506) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 136349643178008) (lf 253963) (lf 253963)) (node (lf 95669055742090) (lf 136354877718586) (lf 95669055742090) (lf 95669055742090)) (node (lf 130305886871693) (lf 138002266783818) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449862207) (lf 999900284157935664) (lf 7449862207) (lf 7449862207))) (node (node (lf 83418980732527781374738436) (lf 94562832302124) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030833297) (lf 131948912394312) (lf 132503030833297) (lf 132503030833297)) (node (lf 48384216432660) (lf 855785093397463048) (lf 48384216432660) (lf 48384216432660)) (lf 3244331)) (node (node (lf 50031738740763) (lf 136351522029620) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 1117019166726733924) (lf 16711688377) (lf 16711688377)) (node (lf 6510280784) (lf 7969930265536739541004) (lf 6510280784) (lf 6510280784)) (lf 100064886997046))) (node (node (node (lf 1105927) (lf 8855247886883911794712) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 8855473083357955145782) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839556) (lf 1130522264061280282) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856716849) (lf 999900283352629284) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433735) (lf 8855247889082935050268) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 1117009268706017344) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 1130514570298343492) (lf 6375989323) (lf 6375989323)) (node (lf 3285391) (lf 936856486981271620) (lf 3285391) (lf 3285391))) (node (node (lf 6641530511650192507012) (lf 1035922479140896812) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 1117019165116121164) (lf 12282388627) (lf 12282388627)) (node (lf 51682952757270) (lf 7969876220142187741192) (lf 51682952757270) (lf 51682952757270)) (lf 3227975)) (node (node (lf 10537361557) (lf 98963160825908) (lf 10537361557) (lf 10537361557)) (node (lf 4362592303) (lf 134702523547656) (lf 4362592303) (lf 4362592303)) (node (lf 15369789637) (lf 7305793440084505690132) (lf 15369789637) (lf 15369789637)) (lf 125353654517818)))) (node (node (node (node (lf 286731) (lf 131950455947336) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 136351656132662) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389105) (lf 1130512367516958732) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941383) (lf 855785094336987158) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 106507) (lf 954846689523990552) (lf 106507) (lf 106507)) (node (lf 12416589991) (lf 131948912115770) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852041) (lf 1130514568285077542) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007219) (lf 7231979452087373643814) (lf 2007219) (lf 2007219))) (node (node (lf 1450129) (lf 1026906483659063324) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 112156629106760) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 5460866824533992112136) (lf 53331750395977) (lf 53331750395977)) (node (lf 3293455) (lf 7674728344649111994430) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346057) (lf 8855464070661142249516) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 136353669791828) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 8191020978444014092300) (lf 52232909905947) (lf 52232909905947)) (lf 100064618266635))) (node (node (node (lf 1335435) (lf 125353386082400) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 1080963973643829302) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 1130525562193559572) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 8191246163922941165590) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95118293049477) (lf 8855392002071987912728) (lf 95118293049477) (lf 95118293049477)) (node (lf 828759099600830600) (lf 7114276922) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 113263322349706) (lf 1130507971886301232) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712130743) (lf 7231979454286396899370) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 8412526040109193527340) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 125351037239368) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 7969669054559328321544) (lf 1728595) (lf 1728595)) (node (lf 3178789) (lf 7969885260326791331908) (lf 3178789) (lf 3178789))) (node (node (lf 101715094446217) (lf 98963160514612) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526455) (lf 136355548889178) (lf 12953526455) (lf 12953526455)) (node (lf 778319) (lf 891813890684928012) (lf 778319) (lf 778319)) (lf 94567060275244))) (node (node (node (lf 4630814725) (lf 8855139800492854706200) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 1080963973643976758) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115943859833552900) (lf 1130525562327777302) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129856897071) (lf 828753601907441700) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647199) (lf 1035911484293300248) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 954868679756546112) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 138003206307928) (lf 130305886822541) (lf 130305886822541)) (node (lf 7382745150) (lf 7674737344151785357360) (lf 7382745150) (lf 7382745150))) (node (node (lf 99516339626131) (lf 1035922479140782124) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 954875277631717452) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 936849886690279432) (lf 119311307415701) (lf 119311307415701)) (lf 3211569)) (node (node (lf 85232590957989897477251082) (lf 8412670159695316156468) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576115755) (lf 136354877751398) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778806339) (lf 6493992585651732906004) (lf 6778806339) (lf 6778806339)) (lf 100064618692662))) (node (node (node (lf 581639) (lf 819738701508034584) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 1117024661197946934) (lf 1368103) (lf 1368103)) (node (lf 6912794691) (lf 1130496975964553252) (lf 6912794691) (lf 6912794691)) (node (lf 16175194349) (lf 7969849213937586257956) (lf 16175194349) (lf 16175194349))) (node (node (lf 1695919) (lf 819740900531290140) (lf 1695919) (lf 1695919)) (node (lf 1062946280693858444) (lf 105560230543424) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 1130534361507938372) (lf 7449862223) (lf 7449862223)) (node (lf 3178761) (lf 909835988728627270) (lf 3178761) (lf 3178761))) (node (node (lf 7822230220957683957892) (lf 918828888023990316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557179412) (lf 1026937269984641108) (lf 3557179412) (lf 3557179412)) (node (lf 5973385289) (lf 7969930263337716285448) (lf 5973385289) (lf 5973385289)) (lf 3195211)) (node (node (lf 86321998758028) (lf 8855464075059188760628) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228341791) (lf 1130512367248523272) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 7969930269934786052116) (lf 1892455) (lf 1892455)) (lf 7114014731)))) (node (node (node (node (lf 548899) (lf 1026937272333533268) (lf 548899) (lf 548899)) (node (lf 12953297049) (lf 864791190053584950) (lf 12953297049) (lf 12953297049)) (node (lf 12953526449) (lf 1130534357749841932) (lf 12953526449) (lf 12953526449)) (node (lf 9076870067985174806694) (lf 972878684648833046) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 83569997840408) (lf 1155211) (lf 1155211)) (node (lf 1515687) (lf 1026932871938015290) (lf 1515687) (lf 1515687)) (node (lf 58829979623499) (lf 1130534359494672422) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056419) (lf 7674737338654227218470) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 1080949679992864796) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 1080976068271767624) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 828743704423596040) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227925) (lf 7969885257028256448574) (lf 3227925) (lf 3227925))) (node (node (lf 84122774184073) (lf 1117019162968637484) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322663) (lf 7114326106) (lf 135802505322663) (lf 135802505322663)) (node (lf 51683154083866) (lf 7969669056758351577100) (lf 51683154083866) (lf 51683154083866)) (lf 83571944194072))) (node (node (node (lf 1597603) (lf 1035953267681312868) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 8855355989767643299894) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 1130494776001740822) (lf 14161600707) (lf 14161600707)) (node (lf 60480320979018) (lf 6272631660065350516762) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 7526974222789667537028) (lf 1035911484024766488) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 126450683084858) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 1130517867491098672) (lf 42336231399437) (lf 42336231399437)) (node (lf 17249018073) (lf 8781505956480817807402) (lf 17249018073) (lf 17249018073))) (node (node (lf 29138736029715) (lf 7084369473998944649260) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702701) (lf 16643784776) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 828752500516749320) (lf 14295916739) (lf 14295916739)) (node (lf 3162407) (lf 8191327255104513048646) (lf 3162407) (lf 3162407))) (node (node (lf 14563877001) (lf 8855301945472603127860) (lf 14563877001) (lf 14563877001)) (node (lf 16711622839) (lf 136354743484512) (lf 16711622839) (lf 16711622839)) (node (lf 14966964382) (lf 1071957875780075532) (lf 14966964382) (lf 14966964382)) (lf 136350985707564))) (node (node (node (lf 13221568645) (lf 774702705234247704) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 100062672453686) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 1130496975293464602) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927759) (lf 7969759141945038684196) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187975) (lf 1117024659184680984) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 7822338327135587500096) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 1130512370872401982) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303889133760) (lf 882809992917844030) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 117108525703317) (lf 7822284272944942678060) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 1117009269511323724) (lf 3557187603) (lf 3557187603)) (node (lf 1098995421161226388) (lf 7231979435594699227144) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3350935)) (node (node (lf 711654513434574986) (lf 98962489688116) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34088820293674) (lf 1130484879457419272) (lf 34088820293674) (lf 34088820293674)) (node (lf 15504007363) (lf 855785094202769428) (lf 15504007363) (lf 15504007363)) (lf 136351656796214))) (node (node (node (lf 1630343) (lf 1116992773347000344) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 105559559241786) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457193447558) (lf 1130512369127571492) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507191877809) (lf 7969930278730879074340) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473613) (lf 1026906483658801180) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 105560230592576) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 1130525565549002822) (lf 16040730831) (lf 16040730831)) (node (lf 3293449) (lf 1071965575314260038) (lf 3293449) (lf 3293449))) (node (node (lf 3691192343) (lf 8855392013067104190508) (lf 3691192343) (lf 3691192343)) (node (lf 1098979476296319140) (lf 1035944469373648980) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973286937) (lf 5682263784414951669772) (lf 5973286937) (lf 5973286937)) (lf 3178833)) (node (node (lf 6375596059) (lf 136351522308148) (lf 6375596059) (lf 6375596059)) (node (lf 864796144030826654) (lf 1130525561388253192) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 60480052543558) (lf 7305649325995941199894) (lf 60480052543558) (lf 60480052543558)) (lf 16644137018)))) (node (node (node (node (lf 1204357) (lf 126452897726554) (lf 1204357) (lf 1204357)) (node (lf 86871888822416) (lf 864791191127326774) (lf 86871888822416) (lf 86871888822416)) (node (lf 1597507) (lf 1130496974890811412) (lf 1597507) (lf 1597507)) (node (lf 16712081639) (lf 7969849206241004863510) (lf 16712081639) (lf 16712081639))) (node (node (lf 1155085) (lf 918817892907712536) (lf 1155085) (lf 1155085)) (node (lf 1450149) (lf 116554675683386) (lf 1450149) (lf 1450149)) (node (lf 99740291179273090748661770) (lf 1130511270018580522) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859763) (lf 828759099868315690) (lf 1859763) (lf 1859763))) (node (node (lf 5570256915) (lf 1117018062383251484) (lf 5570256915) (lf 5570256915)) (node (lf 35737416622125) (lf 1035944469373550664) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461298454544) (lf 7969660047360073564168) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227927) (lf 8191264200311683235902) (lf 3227927) (lf 3227927))) (node (node (lf 12416393367) (lf 819754093060210740) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651925142) (lf 125351439925338) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338139) (lf 828753600296828940) (lf 6510338139) (lf 6510338139)) (lf 819740903416971292))) (node (node (node (lf 1409359877) (lf 136354878021734) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 8486457137089800208438) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 138001058545686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676941) (lf 7305703371390492999706) (lf 15906676941) (lf 15906676941))) (node (node (lf 139275) (lf 1026904284635856920) (lf 139275) (lf 139275)) (node (lf 90068884532267570048622602) (lf 1080989262411497530) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082885) (lf 138001461477438) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105595) (lf 882806693846089776) (lf 2105595) (lf 2105595))) (node (node (lf 29138736029701) (lf 819749697295401004) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953460909) (lf 136354743484488) (lf 12953460909) (lf 12953460909)) (node (lf 48384216547396) (lf 7305658325498614562824) (lf 48384216547396) (lf 48384216547396)) (node (lf 3309863) (lf 8191327260602071187536) (lf 3309863) (lf 3309863))) (node (node (lf 32437673631771) (lf 98962489540660) (lf 32437673631771) (lf 32437673631771)) (node (lf 136902151184565) (lf 16643866720) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332622901328) (lf 7453376395475658784780) (lf 53332622901328) (lf 53332622901328)) (lf 136351522578484))) (node (node (node (lf 11074183301) (lf 810731500642664472) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 1026920777712959542) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276964839618) (lf 1130511268944838682) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131957436039342) (lf 882806693040783396) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1302667) (lf 8855211860285916020764) (lf 1302667) (lf 1302667)) (node (lf 130303739125901) (lf 8412670166292385923136) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 1130525565012131902) (lf 5436465223) (lf 5436465223)) (node (lf 3219847) (lf 999903583229689918) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626117) (lf 918828887084433452) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 136353132838988) (lf 12282405043) (lf 12282405043)) (node (lf 5973270551) (lf 8191210127429340741640) (lf 5973270551) (lf 5973270551)) (lf 3293509)) (node (node (lf 1286173) (lf 1080962874132348980) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1130493675550572552) (lf 1564735) (lf 1564735)) (node (lf 6778798148) (lf 972878684514615316) (lf 6778798148) (lf 6778798148)) (lf 9060433978))) (node (node (node (lf 9739988966106397196292) (lf 1080947480969297944) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 1080969471201902650) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964805) (lf 1130534359360454692) (lf 48933166964805) (lf 48933166964805)) (node (lf 17248952497) (lf 855785095410728998) (lf 17248952497) (lf 17248952497))) (node (node (lf 5436219409) (lf 864776896805077020) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 8855464081656258527296) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 1130534361910591562) (lf 14966972615) (lf 14966972615)) (node (lf 3244301) (lf 972891881070067792) (lf 3244301) (lf 3244301))) (node (node (lf 6715326495144419672198) (lf 94565114265644) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476296204436) (lf 8486529211176512684116) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287234073) (lf 6493920523659648335884) (lf 53332287234073) (lf 53332287234073)) (lf 3318163)) (node (node (lf 1302683) (lf 918834384642457654) (lf 1302683) (lf 1302683)) (node (lf 864796144030826654) (lf 1130485979237498892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577847527) (lf 7305658333195195957270) (lf 16577847527) (lf 16577847527)) (lf 112159246352456))))) (node (node (node (node (node (lf 548869) (lf 125353654517832) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 1035927976698921014) (lf 12819095707) (lf 12819095707)) (node (lf 532542) (lf 1130500272888872972) (lf 532542) (lf 532542)) (node (lf 131407143526599) (lf 7305703369191469744150) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9731907717) (lf 8486367048604578218008) (lf 9731907717) (lf 9731907717)) (node (lf 12416508069) (lf 125351037042746) (lf 12416508069) (lf 12416508069)) (node (lf 48933703852101) (lf 1130507971215212582) (lf 48933703852101) (lf 48933703852101)) (node (lf 679987) (lf 972878685722574886) (lf 679987) (lf 679987))) (node (node (lf 1187977) (lf 8855392004271011168284) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 136352327614528) (lf 11879702695) (lf 11879702695)) (node (lf 44535523156041) (lf 1130525566756962392) (lf 44535523156041) (lf 44535523156041)) (node (lf 3211535) (lf 1071978769453793374) (lf 3211535) (lf 3211535))) (node (node (lf 1253401) (lf 94565114314796) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 8855473099850629562452) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354006204568) (lf 7453151215494289850380) (lf 136354006204568) (lf 136354006204568)) (lf 3252619))) (node (node (node (lf 1335431) (lf 9329000538) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 1026920777310076982) (lf 1335331) (lf 1335331)) (node (lf 5570650179) (lf 1130514567077117972) (lf 5570650179) (lf 5570650179)) (node (lf 2040037) (lf 7453376400973216923670) (lf 2040037) (lf 2040037))) (node (node (lf 95118293082253) (lf 954846690329395224) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515697) (lf 6443188282) (lf 1515697) (lf 1515697)) (node (lf 927853687049044106) (lf 1130525563669954602) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 972878685991010346) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 1117024659453116444) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446929) (lf 125351037190216) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080978823360118928) (lf 7231799291609604079624) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3244315) (lf 8781623061066245931070) (lf 3244315) (lf 3244315))) (node (node (lf 10268876937) (lf 8855256909476329340980) (lf 10268876937) (lf 10268876937)) (node (lf 12416639157) (lf 136354877718618) (lf 12416639157) (lf 12416639157)) (node (lf 778331) (lf 7305703363693911605260) (lf 778331) (lf 778331)) (lf 94561892663303))) (node (node (node (lf 4630618117) (lf 702645110793535512) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275619) (lf 1026920777310224438) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 1130514567211335702) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929895) (lf 999900282681540634) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385035) (lf 8486529178191163850776) (lf 385035) (lf 385035)) (node (lf 94569476931722) (lf 131948912394298) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323589) (lf 134704134553680) (lf 130306155323589) (lf 130306155323589)) (node (lf 901214) (lf 1071957878195994672) (lf 901214) (lf 901214))) (node (node (lf 83418980840614172431630340) (lf 918828887084318764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953460881) (lf 16643866696) (lf 12953460881) (lf 12953460881)) (node (lf 119311307530437) (lf 882806691161735176) (lf 119311307530437) (lf 119311307530437)) (lf 3260715)) (node (node (lf 50031738707987) (lf 8412634130898297126964) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184537) (lf 1080989262411546724) (lf 136902151184537) (lf 136902151184537)) (node (lf 1859683) (lf 828744804740546580) (lf 1859683) (lf 1859683)) (lf 100064618610742))) (node (node (node (lf 73735) (lf 1116991673835356184) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 1117019163639726134) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 1130525562596212762) (lf 1630279) (lf 1630279)) (node (lf 7584202832) (lf 1071957877390688292) (lf 7584202832) (lf 7584202832))) (node (node (lf 1695879) (lf 1116991674103791644) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907620) (lf 105559559454784) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 1130517868833275972) (lf 7449731147) (lf 7449731147)) (node (lf 3293443) (lf 972885284000301124) (lf 3293443) (lf 3293443))) (node (node (lf 7822122132367603810436) (lf 94565114118188) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 819754100241744018) (lf 136353132920908) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48384015122454) (lf 7674737322161552801800) (lf 48384015122454) (lf 48384015122454)) (lf 3293511)) (node (node (lf 10537361549) (lf 1080962874132398132) (lf 10537361549) (lf 10537361549)) (node (lf 4362592287) (lf 138001058430984) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 7674737328758622568468) (lf 15906676933) (lf 15906676933)) (lf 126452897726522)))) (node (node (node (node (lf 548875) (lf 16644104264) (lf 548875) (lf 548875)) (node (lf 14966841503) (lf 864791188845625398) (lf 14966841503) (lf 14966841503)) (node (lf 12953575609) (lf 1130514566540247052) (lf 12953575609) (lf 12953575609)) (node (lf 135805726941351) (lf 882806692101259286) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 221195) (lf 83568924098584) (lf 221195) (lf 221195)) (node (lf 11879637129) (lf 16643588154) (lf 11879637129) (lf 11879637129)) (node (lf 396360752573235268) (lf 1130517866820010022) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 2056439) (lf 7969849215037097885734) (lf 2056439) (lf 2056439))) (node (node (lf 1712273) (lf 1080949679992815644) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 1026932871938015304) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 5534653800828964536328) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326223) (lf 7969876249829001691198) (lf 3326223) (lf 3326223))) (node (node (lf 48929945329673) (lf 1117018063456993324) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841239) (lf 1117024663211212884) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 8781316788803793485836) (lf 52232909840411) (lf 52232909840411)) (lf 9060286475))) (node (node (node (lf 1597579) (lf 126452897726560) (lf 1597579) (lf 1597579)) (node (lf 3422904355) (lf 136351656247350) (lf 3422904355) (lf 3422904355)) (node (lf 14161584323) (lf 1130534358286712852) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801067) (lf 7969930271034297679894) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112710479093893) (lf 1117009266021662744) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 131948912263226) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1130511270421233712) (lf 1679437) (lf 1679437)) (node (lf 16577781943) (lf 7674701312056231444522) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 8855247897879028072492) (lf 14161240211) (lf 14161240211)) (node (lf 91882494649641645491191824) (lf 126450683084872) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 696403) (lf 8191029983444245594120) (lf 696403) (lf 696403)) (node (lf 3195173) (lf 7969930296323065118788) (lf 3195173) (lf 3195173))) (node (node (lf 119307280490633) (lf 136351521914932) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 1035953265466703968) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827022) (lf 909828289194442764) (lf 1827022) (lf 1827022)) (lf 1035922481624170540))) (node (node (node (lf 9463472261) (lf 1116978479695626264) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 136351656394806) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289283) (lf 1130534358420930582) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584211023) (lf 7305658340891777351716) (lf 7584211023) (lf 7584211023))) (node (node (lf 647215) (lf 8855473066865280729112) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 1026926274868215872) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062963875027697860) (lf 138003608961118) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17249018097) (lf 7969885249331675054128) (lf 17249018097) (lf 17249018097))) (node (node (lf 117108525670547) (lf 94565114003500) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 8486457149184428113996) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070630109380) (lf 972878683709308936) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244337)) (node (node (lf 85232590957989897410068490) (lf 8486457135990288580660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576115739) (lf 1117024664419172454) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181492323) (lf 828752501322055700) (lf 7181492323) (lf 7181492323)) (lf 100062672109579))) (node (node (node (lf 1122439) (lf 8412535036313332006936) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 105557948629050) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217785703672605851654) (lf 1130500274499485732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248952559) (lf 8781505953182282924068) (lf 17248952559) (lf 17248952559))) (node (node (lf 7600842271574581133446) (lf 8486322014807327686684) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 1080969471202115648) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1130514570432561222) (lf 14027448523) (lf 14027448523)) (node (lf 3211529) (lf 936857586492899398) (lf 3211529) (lf 3211529))) (node (node (lf 7822230220957885309060) (lf 1117004869317263404) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 29140413874196) (lf 1035944469373599828) (lf 29140413874196) (lf 29140413874196)) (node (lf 5973385241) (lf 8191291192222633558024) (lf 5973385241) (lf 5973385241)) (lf 3260747)) (node (node (lf 1302559) (lf 8855473082258443518004) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 1130514566271811592) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808365607) (lf 828747003898052630) (lf 61029808365607) (lf 61029808365607)) (lf 9329000506)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080980467862077524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953297041) (lf 864791190456238134) (lf 12953297041) (lf 12953297041)) (node (lf 17248559289) (lf 1130485979774369812) (lf 17248559289) (lf 17248559289)) (node (lf 16175128805) (lf 999900282413105174) (lf 16175128805) (lf 16175128805))) (node (node (lf 1269899) (lf 1080947480969412632) (lf 1269899) (lf 1269899)) (node (lf 1368201) (lf 112157300195386) (lf 1368201) (lf 1368201)) (node (lf 58829979639883) (lf 1130500274902138922) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056403) (lf 7969885243834116915238) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 136349911613468) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 136353132675144) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 7231790284410349322248) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3277077) (lf 8191246185913173721150) (lf 3277077) (lf 3277077))) (node (node (lf 101715094462613) (lf 1080958476085968940) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322647) (lf 131948912312410) (lf 135802505322647) (lf 135802505322647)) (node (lf 51683154018330) (lf 6051225687487578062860) (lf 51683154018330) (lf 51683154018330)) (lf 1080947482513244184))) (node (node (node (lf 7158066364012550996100) (lf 136354743771236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 1117004869988352054) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 1130496975025029142) (lf 15235342531) (lf 15235342531)) (node (lf 60480320978986) (lf 6493992588950267789338) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 7527046280383705464964) (lf 83569997987864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831861283) (lf 7114326074) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388872717) (lf 1130522265537675312) (lf 44535388872717) (lf 44535388872717)) (node (lf 17249018041) (lf 7969930282029413957674) (lf 17249018041) (lf 17249018041))) (node (node (lf 29139004465171) (lf 819749695013699628) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030849709) (lf 1035953265466703944) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 7969732104954111623176) (lf 14295916691) (lf 14295916691)) (node (lf 3211559) (lf 8781623065464292442182) (lf 3211559) (lf 3211559))) (node (node (lf 14564139161) (lf 1116998272784269364) (lf 14564139161) (lf 14564139161)) (node (lf 136901614297241) (lf 1080990361923141728) (lf 136901614297241) (lf 136901614297241)) (node (lf 14966964382) (lf 7674701295563557027852) (lf 14966964382) (lf 14966964382)) (lf 98965106786356))) (node (node (node (lf 10000375941) (lf 8486276976612030644248) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436579) (lf 1080963973644025910) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289221) (lf 1130500273828397082) (lf 117111747289221) (lf 117111747289221)) (node (lf 110620845065368920025317422) (lf 7305703376888051138596) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302673) (lf 774704902646890524) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 8855355995265201438784) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027648652) (lf 1130514569895690302) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3162371) (lf 891817192172601406) (lf 3162371) (lf 3162371))) (node (node (lf 99516071190661) (lf 864785693569187884) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959873587) (lf 112156629221452) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070629994644) (lf 7305766411889671651336) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195205)) (node (node (lf 86871888846986) (lf 1026919677798596660) (lf 86871888846986) (lf 86871888846986)) (node (lf 34088820293658) (lf 1103464381204840456) (lf 34088820293658) (lf 34088820293658)) (node (lf 15504007331) (lf 882806691967041556) (lf 15504007331) (lf 15504007331)) (lf 9060286522))) (node (node (node (lf 1122313) (lf 83567716024344) (lf 1122313) (lf 1122313)) (node (lf 10847144912193109417990) (lf 1026926274868150330) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126457663250566) (lf 1130514568150859812) (lf 126457663250566) (lf 126457663250566)) (node (lf 16175177937) (lf 828755801064947750) (lf 16175177937) (lf 16175177937))) (node (node (lf 5435957261) (lf 1080949679992553500) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 136352327532608) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1130534361642156102) (lf 13893198023) (lf 13893198023)) (node (lf 3326217) (lf 936859785516154954) (lf 3326217) (lf 3326217))) (node (node (lf 84022336846697872777953286) (lf 1117009267363840044) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098979476296319124) (lf 116555346870356) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287332425) (lf 6051198665889813790732) (lf 53332287332425) (lf 53332287332425)) (lf 3211601)) (node (node (lf 4228112407) (lf 1117024661063729204) (lf 4228112407) (lf 4228112407)) (node (lf 105565935550638) (lf 1130534357481406472) (lf 105565935550638) (lf 105565935550638)) (node (lf 60480052543526) (lf 7674584207470803320854) (lf 60480052543526) (lf 60480052543526)) (lf 105560230330379)))) (node (node (node (node (lf 1335429) (lf 126450683035659) (lf 1335429) (lf 1335429)) (node (lf 105563720745112) (lf 8855301946572114755638) (lf 105563720745112) (lf 105563720745112)) (node (lf 4765294659) (lf 1130500273425743892) (lf 4765294659) (lf 4765294659)) (node (lf 1974503) (lf 8191210135125922136086) (lf 1974503) (lf 1974503))) (node (node (lf 42334217805837) (lf 918817893310365720) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416491657) (lf 1026937269984591930) (lf 12416491657) (lf 12416491657)) (node (lf 99740291233317385855918090) (lf 1130512369530224682) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1728691) (lf 7969786166841337839658) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1035913683316555804) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 116555346772040) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178595533) (lf 6051207670890045292552) (lf 132505178595533) (lf 132505178595533)) (node (lf 3277079) (lf 7969930293024530235454) (lf 3277079) (lf 3277079))) (node (node (lf 14563877015) (lf 7822239241346715402292) (lf 14563877015) (lf 14563877015)) (node (lf 9076626847213796245654) (lf 1080989262411497562) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338139) (lf 7305658327697637818380) (lf 6510338139) (lf 6510338139)) (lf 85770967253020))) (node (node (node (lf 2483101701) (lf 131948912394247) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 954863183674900534) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 1130507970141470742) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 882806692369694746) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 1035911484024815640) (lf 253969) (lf 253969)) (node (lf 90068884532267569981440010) (lf 136354743484474) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323595) (lf 134703329247300) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056429) (lf 891813893100847152) (lf 2056429) (lf 2056429))) (node (node (lf 46732801155093) (lf 8855256905078282829868) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686289) (lf 126450951569480) (lf 11879686289) (lf 11879686289)) (node (lf 48384216547348) (lf 7674593206973476683784) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326247) (lf 8781650092559614853200) (lf 3326247) (lf 3326247))) (node (node (lf 50029725442067) (lf 1026919677798449204) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416622745) (lf 136355548889184) (lf 12416622745) (lf 12416622745)) (node (lf 6510329944) (lf 7674737324360576057356) (lf 6510329944) (lf 6510329944)) (lf 100064886734902))) (node (node (node (lf 13221666949) (lf 7527082313574408159256) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 8855464076158700388406) (lf 12148056197) (lf 12148056197)) (node (lf 954875284410613892) (lf 1130512368456482842) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1080995317645164718) (lf 891813892295540772) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433739) (lf 1116987276057215004) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 8486457142587358347328) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 1130534361105285182) (lf 6376005711) (lf 6376005711)) (node (lf 3227907) (lf 1071961177267748926) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670533) (lf 954857684640268332) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170915) (lf 8486529206778466173004) (lf 12148170915) (lf 12148170915)) (node (lf 6376022087) (lf 8781505937789120135176) (lf 6376022087) (lf 6376022087)) (lf 3342661)) (node (node (lf 15944730714125) (lf 136351522177076) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 1130494775062216712) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778798116) (lf 999900282278887444) (lf 6778798116) (lf 6778798116)) (lf 6040272907))) (node (node (node (lf 79791760533807327459983364) (lf 136349642866712) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 136352327270458) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 1130496976098770982) (lf 40136939708425) (lf 40136939708425)) (node (lf 16174948529) (lf 882806693175001126) (lf 16174948529) (lf 16174948529))) (node (node (lf 9731940489) (lf 1116998271173656604) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 1035933474525855808) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1130522267685158992) (lf 16040714439) (lf 16040714439)) (node (lf 3260685) (lf 999913478834339920) (lf 3260685) (lf 3260685))) (node (node (lf 711652314142883974) (lf 1080958476085837868) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1499191) (lf 1026937270387376212) (lf 1499191) (lf 1499191)) (node (lf 136903762026649) (lf 828743704692031500) (lf 136903762026649) (lf 136903762026649)) (lf 3211631)) (node (node (lf 1302679) (lf 954863182198292534) (lf 1302679) (lf 1302679)) (node (lf 105015575691422) (lf 1130488178260787212) (lf 105015575691422) (lf 105015575691422)) (node (lf 16040911047) (lf 7674593214670058078230) (lf 16040911047) (lf 16040911047)) (lf 112159514787912))))))
set_option maxRecDepth 524288 in
private def p37304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c0138101073e0ab4844c19b0115421e047809118ae325c7e5830f210b00c41645083a0f60c0403580d10e121b8439c9075210301ac1398fe9044e325c18782c8a0eb0dfc83a504fa05a413a83fcfe518ae41f60fa85b919714106820907587ee103c655506980aa022a820c7af1ffa08048348cb51902409c7f78c97045a0c04035837f04e61ce437087090e6e1b743b68c07011a41ec34c868f208203440798be320ea0aac1cf507b89ce13ac83cccb31f3a32c283acfe518ae01c48138fef192e301c0468f5b021e32e427680d101e62f8c0cd907120ea0fc4077802b02fd41d60cd8fe500e23de40f6811f02fd41c627684ef09e232cc65886310846163c2505041a0823f9462b81f51eb632e2834cc81204e3fbc64b822d060201ac1bf82730e721b843848c07011a03dc27080d103de41047f28c5703ea32e4035808d09c20c0439c86e10e1203dc06881ef0e6e1b743b685b909f213f46598cb10c6212cc211849ca08330e40fc85af19711ebe7fe83132082409c838907503de0fec1ff83ad07260a04655840103de02fc17e809100e6302416787af06521d2c3a686d90dba1d0437d90691eb6043c82b80ef2026079427781dd0142001402182bb0c62309a834c1ef0d7e1af434090770cca31240f8828b18c631e480981dd20d141de4c98651132d41d67fe90712082409c7f7831300e6080480783fb07fe0e4c1408cab18121004167800909b2138427687af01de043c2da8d008f5f1ec432887ae8013024416780f5001141ce7ce8cf4a0e341048138fef208941be089811920163152836cc5f1f3a3182835c07d000605da82cc0fd09c24162197c32f01a141a607a804520cf028419486fb20cb1e2c3a6505da0ba0342831c7870e392c0658286511601418638e905f8f0e1c2282ec70b20b73e240bb50418516410282cc0d10cca0cbe386832f0ea31ba43a85057a0aa319c0fc8c30a0ab07c40fa8c4ca0a7001c237400985ee0ca47f1874b001201a403686d9186e31143a08f9d057618c46235051811e024462a504b81fa03e45f850418626025481e80731ffa1afc34c869705ce410410083fb07fe10041c38393020203bc8168fd90262412c64c8c3d1956316417e81f1011e136404a86970d2a01a47f180fd01f233245f3804f09de13c405b8f83099210f2827cc5703e230e2826cc5503e230da825ccab209631c27ecc09503d63f62825c2cd193141263b6849c8e371e2438d504780fa03447eecfdd0dd9411614a8c98a0871e0c3945041862609ec81fc20107fd40f611c82c8a077103481cc38707ed40de1bf8401205540d6179806b01a23f8c38484010dc20fdc39c837f04e540ce7f4840106fe0fda800d0010e6940c67ed8fe31a063f5c7f6502f83e205da816c1e7202540ae1948f9704e540a63c48734a04f1afc17482ed01320c3c811502585da408e11982c8a04313e42dc501f8f121d8280ec4dd00da07d406887050db21dd480dc59d0a2d4066392876f8f161c1a005c1cb0e4a1ca436e86e50e0e1dbc068800b0935405e1008309202b10441fd5013812e075a7e9c6990d1e01c4039839f1fa5404636c86ed00f9403e100900d881e0fea805c2071f95402608f817ca00f1c7c3c1873aa00b05dc03e90038e3640063c486ec9fff1e2c3894ffd87ba1b227fdc4af09353fbe04c8fee9ff313042544f8181363e027fbc721045a09cc7fac6e90e793fce2e586349fe31cf406886e90e193fbe18782c49fdb3d6c6854feb8712103c1fb4fe5812e3f92064c0cb01923fa611682729fcf16e46854fe5824e076a7f1c3291fc303447efc74b1fbb1e243824fdb81fa0ca43a586d90e0a034426d84dd1fa93f6602b80b29faf13a42728fd599ee3e7467e4fd381c603941ff4fd181ae3f3e06c83fe9f9b15340b54fcb812e076a1fcc4fd0b710fde1fc80e907ed3f2618b86611f8f03ac1fd423d847608f43504fc58a2616f27e1c1c103c13eee3548fba9f83043c1104fbf8a5e14fa7dec46b0ac53eee1ae83769f7315cc2df4fb781da16da7dac6ad0d461b441d886ba9f6708dc01b4fb182ea0e127d7cfab0d413eb633686c29f5700c401985d88a5718f422a84ce8a47148c06d852a9f5315b47d3c52f0a793e9600e803308bd3e8e04c82331f430c3c1614f9f89fa3dd2252c43309493e7604d84f7086612b27cdc6a907720dd27ccc32d1f2f1cd47cac7890e9516c606b80db0b613e4e27e8f91841a16c27c7c0db01d608727c6c07508e13e2e0378107034e022a7c4c7830e3d3e1e2398f858bf6180c3504f8381c2039c01b4237846a08dc3504f8189f212b27bfc6b91efb06dc2c54f7b80de043c7b54f79820e07fc0cd821a9eef14040774f75840616c27b9c4db0a353dc62cf85c09edf041c7b6c06f1ed706d40454f699eb63d7a7b3c11f02cd089606a80e30441087e11280d7043d3d9627985289ec71d843c48774894b026c27b84a49ec313cc29480d70b693d7e5f7858f17e93d5604d842d1ea93d7627885b380ea10ac23945af8b6603ac2d74f5b84063d6627985b49eaf01bc085808a9eab12f427784a49ea713c42384f5184d2095c01b4f4f892a164a160c23905813d3632086c283ab1a7c3488205040e0e72097c12f03a93d2e29a8537006d3d261ab83df07a93d1e11c830d05053d1657b857115a53d0e287851316b9) (ReplayFast.packedGroup 6 0x193c0828ff9129a03440e285ab1eb6319a4a6c0950122423438387090dba1b843b687392082322c6468c6b0846127402c9074923f02448468c8f19e2318c82084eb214e1ce215bd07d1795029e65281bd01221ebc846868f0d2a18541058fe51ffa1b9417b86bf0d7a029c629822d20821cd439b86d90dba1d2c3a182bb0c6231847fc868118c603f43329090814f1afc0de82af056e0b9c122825d194a02443d7908d0d1e1a5430a8ffd0dca0bdc35e894d0d02247c7b480a70cca323c11690410e6e1b743a186490575029e04a820b1fca0bdc8588bcb174a2b0c05390af0162194c82584a901da422a7b4c09119f242a464680fd0cca08b481a8ba5038a2b0a4a6c6bf037a0abc15b82e7048a097465280910f5e423434786950c2a082c7f28ffd0dca0bdc0828ff91ed2247c646822d20821cdc36e87430576192485890af1299247e3188b3f15822e8c5e081c10bc6247c22280b116c53da635f82af05ce0bdc3318629054625343188bcc929b32345f7904101f23e6215bcca5037a02443d7868f0d2a18541058fe50dca3ff435f86bd12f625344c89077056e18c43298681020a3fe46468c61038a070481a88db01f242bc7b44ca584161b947fe8feb194a138427684eb19e23d6c67a4feb80e203c407c80f517a6066c045801d02fd329681381bd01221ebc846868f0d2a18541058fe51ffa1b9417b8feb01b2036c65282cf0b6a42727f5d027037a1ebc34786950c2a082c7f286e51ffa1afc35e8feb0d02421c83b82cf181a2ffc6088665090642c48578bd2a0ef264432490769fd73fac048908d04163f9417b86bd0d1e1a2c7ad909d059e329485e86bb132942760488c0317fe304c8519040994b0bdc4bd894d1322192484541bd8f5e423434786950c2a082c7f28ffd0dca0bdc0de909b18fe315464f8be109d603e484e8c052156120c242847f1946329464e8f551942043c7ad90bd214a329c2c78820a17b082c7f28071033e088c10e83f1201207b285cc7050f121be284ed0b9037a1ebc84d8be1193e025484e848308fe328c64e8105099242ee02d80b6a1731b940de87af21362f8407c8ffd193e13ac63f908d05ee409c04a909d090611fc6518c9d020a132485280ed0a49426e04c830f058a426c81341bd80e206f404c830f058a0b24813801f20d303fc84441bd8f5e423434786950c2a082c7f28ffd0dca0bdc35f905118fe315464f84eb20d2042c85781bd05460b9c636822904ea1cd436c874b1232301485bc0f505a60cb248cc095009e02ca471c8db11c6092448c41bd85ee1afc15182e718da08a413a87390dc21c2485981bd216b192448f41bd837a0704068832512f542ce3248ac0a1632e9456181c1124142be0389089215b013c02881eca0d33ff464f84eb04163f9482887af211a1a3c34a861500e21b9417b86bf0d7a1a0465180fd0cca2e945618b412116120423d80d9194a32740d19068a15700ec829808104ea1bb400a86d90ec211ba7fcc4ef1ff142a627384eb19dd429e37081c5213d1bae3b480d10dd61c3a829c7350e7a1b6437486ed0ece414a84ec7af21360254846868f0d2a18541058fe51ffa1b9417b8c7f193e2f8427580f9213a041485280ed1ff23284211846f0ec21d9c36c86e90dda1cf4040800504e942961058fe518aa414403883ff01de0dfc2798277194e428e39c81f521431b8484fc70901a1427635f86bd0d02426284dc09504160c3c16283ff05b60e241565099a0960bdc8288c55193e328c5f084eb0cca2e9456181c5212f034438287090db21b84376876520a7414c04050958f0e1d92845c20b1fca0fec1ff840106fe0cc43a586d90e0a1cd406882772115424e16d82c4a11f1cf43be8766a10f0244846868f0d2a185417b86bf0d7a1a04843908f20821cd439c86d90dc21d2c38490910cca33c46318d0109d607d4068509197962b0c15a832ca11f024417b8c8f18a6324c270866503ea2f2c56180d1056a1c343a8832ca11b01ac0368c8aa10f024417b908709c219945e58ba515860ad4196874b0db21c1439a80d12082422e0e28c52a10f323c678904109d61cf4374876708de108c8108cf8a10709d4838c2270591413e7f58ccea08308b413a46e58f5e3ff4820904f01e21b94038907120ff013c844507b86fe060a838cc810416422c64b822d1fca315c03880f1017a0254180806b17c603ec65a8feb1eb60ab465c805920e21b7439b908104ea0dfc2f685f307fe32c40768476a0e3025483d87430eda41c47fc8cb30c62163c15d849f059641d625780b69ff302547fc46e5a09e03c405f90411ffa1ebc640830100d630e4100908b192e08b483f8be3205a41d462b827302321cec372871f02ee061c0c48cab183e103c0f5821aa0ff0aac655507d856a2b0a827c201208202543d78c811ffa421c8458c97211a0394076907d209e420a83ec22d20f60c040358fe518ae41f413a85ed0be632c47ce907f1966034431887070dba1db42dc8cb90b1e128420e8472a0fb3f9462b907b060201ac39c86e10e1241f4068508d8f5e32047fe90412116325c1168095210e41ec180806b0d321a5434783fb07fe0eb41bf8fd302020e7c13980ef1fca1ce462b86e10e1203440fa8cb909fa13e430a8cb1196617cc3188ac1038a2e8a845c0950d321a3c18782c505b60fec1ff82c9075a)) (q (ReplayFast.packedGroup 6 0x3d48258ff917a5329607583fe9803327c580c561194d25f604d8f9d095230342608cf08dbb3fac2078b01194a25f41168ffd0c623fac03580930dca0bdc1fb837f076a3fa439b86dd0e860aec1908b0696033ff44be8631210e3fac65284e701261b9417b8f6903de07c481982cd059e0a84628902d18012bfe57f864b160140ce116806b05761d043a186d90dba1d2c39b9033065141361e183b307ed3da603582f701a21c1438486d90dc21d2c39c90411ed23fa24becffd0dca029c04984e7194a3fac843897d213a42447f7906f00d60bdc100900f081e036407683f70766086c0ee904d205a3014169909aa09b024c8268c5501a21c1c36e87250396163c851c5b9194d42767f780f101f203d45f08c0500de06cc15b50919fde4274848904ca13b40d4114909b854231b2848cfef040e3f2c0908c1d2026077403582f7081e40b41fb8c0506fe010c05086f90df61b6436e87350e9a09dc325832c92fb3fac35f897d21170a84173497d814e1ebc4be50879fd632947fe80a70dca1ebc843897d186d421e04982f70c6208b415582a117b230cc07c82cd129a0aec325874320ca0cb27f5c0a7187a1ebc053878101da08047f581f90b6a333a7f5c7af014e1e0418780df0d1e1a641cf83f7080208047e88ca51ffa139c04986e505ee32640048c09205a316408c8feb1eb6333c2c7908701f22f9c0278f7b0ab63332843c22d00d640d406882cb059a1c1c63886dd00b21c9405981dd03953fae7fe87af014e1e041878c990c62329427380930dca0bdc35f86bd0d02332407e86651fd541fe1668c009f1701447c54ca58f5e32946425077807a01f283ac1f919cb16d46494ca59ffa1ebc37280a712fa31fc31886bf081e0fdc1da82a105ce31ac166899892fb0c3c3c0c6990d1e0804807839f07fd029e3d78781014d0c9664685f319dd029e053820b1fca3ff43d79051194a339482f8325191a19444be50498f161bea7f0cfe1065925f63d786e518ea3ff4325897c98eb03f407a8c8f1ff2300a4becffd0f5e3e7464584eb211a1b9417b86bf0d7a31d4196874b0db241244be8ba9204e3fe43404c75859a31ac1508c84864b3ff43d7820b1fca029c672905f194a41443728c751f3a0c941668c770542331263acffd0be608b403586e505ee33bc63a907505761d043a186d90dba1d2c39b8fe906fe0fdc200832b0652199407a8cf11ff2303283ac6511ff931d67fe85f30dca0bdc35f86bd059a0b3c63a8c0d05463fe43408cf12096138433286511fd708b40358ba9158e3fac0e286d901a21d2c38483310dc2100439c83f720d30dfc7f4505f98a631842f98f9d18bd3396652820b1fca029c2f687af1ffa1afc35e863119ca314c2f98c5f07f2319c325905f0d02169c5d4505f80e213c423b50498e0a1d0415d82bd0456071463580d1054603e45ef4ce587ba33943654feb8e0a1d0406881c5057d3e6667883f91a0133960538ffd194a18c42c7864b175218a45d54ca584163f9482880a71ffa1b9417b87af18fe315403585f3193e3e741fc8ca51942329c27381f50b1e034438287070e121b6436e86e10e961db439c8ce504e63da61bf83f70802192c1984ce58be6327c7ce8ca109ce005432884a0951304140dec0590165029e1058fe51ffa1b9417b87af014e3e741fc81bd0f0231fc6538c55194213b40498ca500d6082c1fc8ca703ea2a240688fe30e12100437083f70e720dfc13b4ca580e203c407c80f517c241fc6024a8984160fe4653858f03ea024c0358fe505962a2406880f101f203d45f08c05215e2462544c2cb012601ac38387090dba1b84392876d0e7209dc13a837f002200547e883ff0396126c06f81dd095e027c05c8c048f03026418782c52136409c038804f20d106f610580a707f23f947fe86e505ee1ebc0de83250c622534629878119252536048806b045a410441fc2bb0e6e208e3c587428f033ff43d786e5014e082c0de83250c62139c157809105ee1afc0fa858f104625f417382a105461e0406887090dc2321439c90408f0303e45f343258122082c1fc8f9d1fca01c46308c8d19f607d411684ed206a03c407c80f517de41fc60742b7809e022a0dec09107f23e747f282f705960b3416781bd0cc6199419282b718c2323467d81f500d641042768ff08c9f417c39c42b789ce18c4327878100d60adc411478189ce18c43278091213a1e0437087392082323c082883989e214a23c0c70901a216942d58b948c9f02446098c7b1926340404a805900d6041405b9041095e132439b8ceb0dba108482441bd87f23f9417b81bd09ce18c432b87810dc21ce43278c930eff01ac820464f8efe187c41c864f17451dfe41f8ba90c9f410415bc58f18a506f616782cd059602441fc8f9d1fca0bdc6078c61191a31dc67d806b2082016427681f50e6e1ce436e86e10e4a1c243c080d10cae03f415a8cf9012a3e747f28c61020a13c405985b903ba33ec0fa81c9022e3f6461340a784163f947fe86e505ee1ebc35f86bd0d2a1a3c30a81bd194a025405382cb059a193c15b86810c4a04147fc877f0c620ad46778c771512016415180b717de132423f8ce48eff42a4048908d167e195c5e0877f0f021b74370876d0e7241046458c8d0846127448fc4450bc5193e16682cb0122423417b866521660c9415a8ba3123e) (q (ReplayFast.packedGroup 6 0xc863f587ef155a1afc19c8349068e07f4563902d01de2adc2cf8ccf09e613e42698cc90a222a5a18ec2b10d321a3c87089a51fca43c418e8cad06b60c8453d435b85960f3464b8fe5187232b487883ad141207f41ec8383050e320218ed0f1063a29ec1e28ac8863b43c47f286990d1e0c74190c3e306b6282218ec321063a0b2c1e68fe50fda1fa461f8c9b21aa0b341678c8718e6302c116829f21b60afc5f48c230e8a43740c487870de201f2878cfe50d321a3c35e841b073a29ec877ca0921cf0f8c65e49a598b2315c8708c5b21ce03a407689a518a20b3462a831118d21b14876c5b518cd269615890e118ae439c3f782cb050e0a7c5ed80f9134a314c0768c5b18ae0bd43f687e918aa0c6411690eb857e1d143a187870f161ce43a68fe920820f8c2f690e98662198c32c50e785621fbc16582c518aa0b341508c50a1cb198c32d50e1a1a243848078c58a1c7082c1cf50e1a1a20b2c7f78207219e403465550df8b421b2a86ac287051a31cc1668cac9367335c2738cde879b025c1e649a584660b1a3b8d0d10d17081c1ff43cd858e0b1401880e91f950d6611382c685631a6434782b107ba0f341ed835906ae0d443b88fe507c226cc345828721aa0e8c50e468b9fca025c34586990d1e0e744d2837703fa04840ed49b38d321a3c4d990d51f360e744d249b38d161a644d98a1d074e0dd23b8c2cb18aa026416382c5003e00d4119823901b203b41778305062212b46288c5318ae31a463082d300d609cc04984e717fe1cf405b877d095e1c343b8849d084231742648c6301fa0fb406850d385220e6a1e6c3cd21a6435e1508c58a1a731441668c57147f0a9c62c43cd87d60f321ecc2af082a40b46218c0705a231ba1e6cfe5079a0f7434c868f07c20f641228a3f050e0e8c50e836b21a928fe7f286990d1e1af41ce8a1d0e270a7420d43d99fca025c34586990d1e1a5c1ec839d149607f40ed812114aa167c2ca85bf0a6215a42a88a3e87b31a641ec83a71f3628721eccfe507b226941b582cd05a20a9c60381fd20590f6634c868f06b70a541d142b187ae0f641ad835706a20ac4157871321ae434c5ed8c59054a0a7c62b82cd18a1435e1658c5b17d2435c60580ff03ce246286bc2d1059e31cc14d8cac8e27435c62d80971fca30fc0fe81db205a04846058c2301e606243894fe5840a3f92389d0dd00ce0b2c03e86ed0dde1e243c587350e263fa464390df18160b441678c73050a32b286fc09721b6308c0a181dd03ae076406b801d0165436e04b90daa1bb025c01d803d1816308c86dc12103d2076286bc2af21a2434c86b90d984020fea86bcc5921ab0eb41dc89a4a1a7434410390cf201a405c65550d1862e0c2405350cf840e3f9434c868f0636029c18b900d07fe0e7c816828b188543361ab83eb07ad432e0808fd8a1930c5c863c4f5218b19c432e507f8e261e2c377503f98aa18c46304f5f9ebe2f6a2d5c4d909f613d428085ab1fc603f46808cf90b1e318a2d5c1c50b56319a061c31b014e0c5c81f8fef20fe0cac18d80a7062e3f4c34c868f06fe0e7c10583fb0802030c27f87b38bfe1982061cfe520a231b484687b301e2030c07a80fd218a427407084fb09ea14048258c8f1822318c6808cf919e23fa402780b70846163c39e84af0efa1dc424d50c5980a328c04a90c389ea03ba636c2f105e631fa3d9d08d1fca0ca43a787870e721ecc6368fe9190931b68468c7f04e608a41518c6c8f670ca43a787870e721bc484690510f6609dc7f482730bda2f8464f80050cb60204338848319451ece8468c5319161ecc331865d09b214047f181f519251ece8618c8f021e19c427a87b301dd430e26e8fe103ea324c7e4c5010b690cae18d80a7062e3f24200820107fe0a041c9865b0cc2198c33884ff0a020a2c14b904b06560ccc3a787870dbe30041788069062e198428084ff09f6024484d905703f2402c67a8bf518f633ec089822b007e430621180168657412c61b82f106563124622874f18662f64241806d0f0e00fc37880809f930fdc1408fc88db313a427286d8a17f082c1c483fea17b03fc48c50b18242402a83fd07f214f0c5c80690a581d64276330861f0cb9426e32d86610cc61364197507f8636029a82dc35106d5195682d806b0e161cec068865504f11dbe15d80d10ede1d0a621cc4320fe3012848cca11f3a327a81ac099061e0b1416482cb044e40d283bc401066141d60358fe904ee17cc64f506f81a23fae3278fe89ed71e1c39c4ce5986e30745f08c75831205da625c0f901ea2f4a621c2d3059e31b2372c7870de11b8603590768dbb18c464646d9991a3e7464540a78f5e3ff437280a70dba1b846468c351f3a322c36c8201201e03b4374c56119c91b667ce8c8b09d630d40348c7505ee1a64347839f07ee08043c0840101da0c3c83a8c7f0012024460180d11ff21c1464786d90cca1d2c19846e1814e3ff437282f70f5e1a64347806b1fd63f4c1cf83f71fa21e0406f80ed061e41bc7ce84ad004200cc20e842d20161b846228c43186e13ac2f990410e7a1ba43b3846f08fe11f45ec8f6b18951b868288f9d080201ac17b8c991986316411684eb0be607c413a80090e7230243708ff90e123324843c0fd01a141be7f586dd1989413608782229fd74134100900f081e03641114f6981f2) (ReplayFast.packedGroup 6 0x284525ca4b0e7944b611683d105960ae2895c20318cd44161c185a722090cbe0b881fd01d21a643478c530f02080c1d18c8719260cbc894858f191a3e742b08c8aa2530f8c882432f8406324c36c80e902e21e0464386990d1e0e8c0fe8c53011e07bc07580dd00ce44a464a865d0cc644ac63f82c9058a00d416584ad191a163c50a8343190203e417a832e942b28541f58a72a257080c64980e902e21e0464381fd18a60f4489585a714e544ae07481710f02321c17d80eb2252325432e86630406324c36c82112256320420a8c84a25707f4629808f03de035c06e806701f20cbc16582cf059a300c0de8c6aa253080c64980e902e21e043628c86a247019c89143ef87a20fba893c6e50e9d16ae07480dd044e08b42d54471885611c2892c0670109448e01f807ca24317b4330511f99520b5463e511d80ce411a88dc2fb05e232b2808c067202118463088660a23318c467d50db807600f460190db1835445e1818ca8a22b335c889cf9d2223158466a510f98fa0a1c668510d88fe11ba885c0eb01d244263008660a00b019c835877d0e7a09cc0088005200941ae03386f50e4241aa883c4ed1fad193e3278276a20b0f845005011a0221c12881d0f717f9440627284e9188e3e7462250ff995a0e0c61c468b86121a2a87ec70d05721d263be8748a04731bc64b8099204543ee87d8c6885ab08cc16a50fb87a232a23acc7870eb143e611982e88ed31d543b450f7812a0b5c16250f5861643ce339865ca1e342e4068501987a2034480c81c8a1df325c1e88caca1cf026411c42d581320b5416350d580ce03cc86a50e18312308286ac0a100fe434e37286fca15f0f4415c50a78a6616742ca508b840e416618483faa07b2e6c24a8b5ea067024415c500b87c210127eec30505913e563c18746952f1dec3aa870294f71d24525c77d0e0126b604a810305be06f24abd01718ad08e611c830d059124f63a4801710f71df4373483f989a1b1462747e989061f360688fdd00fd1ec60d4841a8ee319d432e47418e1a0342195cc5b1fca30fa18ecc3d05633f9462c413d86a20db209ac2b1063a0cac09e813483af32f41558be8827b1dc409e8fe5187e01a465681fd03b6075c8168031006604840ee8c0b1846023407a804301421bec37c878b0f121c1c3a687410f620b2407682ef062212b41968cdf19ae19942738cd901a23d6c0fc8cdc8f63302c0468cad19360bc415d822d0456321c6398287197916ae1648c9a827b3f9435e86bf027a16ac3d887cd083607f481682a105d916ae3b886990d1e1afc1d1839d04fa40f414383ad05ce16aa09ec7710d321a3c35f84010b560f641d1839d04fa40f449e41358656316c09e813507b310043f483d8826b0ac41958c5b027a1ec418e8c5705ea1af435f87cd083604d462a905110f60b9c629829f045a2f6c15d80f90f9f1d047ca8328826b0c741958c5b027a04d462b82b1061a0c446298c6900d620fc17a83eb07da1b143e78c6720b21fde7ad8c62827b04d418e8c570656316c17a82b10d321a3c1bf827d18a60e6c03583ad027a0c446348c5705ea20fc1f083ed0d8a319c7ad8c630fee416241fcc6918ae1af435f86c518ce3d6c63186810ff3199456343db86a20f6a2d5c94f07c2255a09ec06b18aa4144116883f1fd104d61958c5b063a0ac435e87f918a604d409e841b075a16aa3fccc5b0ee21af481e887b0ff2253c1f08957134b0eb420d47f98d7e1fe243dcc5b0d7e1ec43fcc2e7050e31623e6c7e914f51ec64d2894e827b0ac418e877106561af413681350802106c1d683c302791dc635f8099012a0ba43d845ab83fe080c6188c670706292c2cf8a54827b01ac18e8c570656316c17a82b1027a1dc43e687cf1496403439a87890e960ca407880fd01de318c2d58f5b0fdb31a43f5c6c518cd1dc609e832b07d6316a09ec31d0656316c15886bf129e1fac5048383186205f401882c9211504d6629806b063a315c1958c5b05ea0ac435f900b0ee22ab44a787ef0fda29ec1f18a09201a316439e8739074e0ecc3be8787135a21ec3738745057a31541648035044e08cc1768101043607ac0588c1909562a5c09e813518c2124c00b4771a0160cac3b88c53063a315c62d82b10d321a3c3f4839b07661fe407880f9043642bc5ed47f98fd20dfc17a83e10ff14036035900c8ff301ac3fc83290e9e1e1c39c900d9fd209cc8388c54a0170cac0ff877198a6316c34c868f18620e8c1c187e914110cae86890d9063a0ac43b88c570656314c179806b0186409c04a80a721a210048538fd3020208041ff80ef06fe13ec27a8c6118c6024c07e9033065231543a782c90f0e089c39c82728657030c813809521a240f4195493d850e0b9a3b8d0d10d321a3c04b8fe50ee2081c805900d00620e7c164832b19550c862068c58863b0ac480b831d0d321a3c1908c5b127a0cf43f482a721a52876153839a927b0c8462d831d0d321a3c1f083eb12ae24f41d690d2934b0fac49e47e987d60f8450e4321854e3f9418e86990d1e0e74190833d0fd224f2190c6990d1e0e7418e8321143a1fa61f58cbc86430c741f08cbc863b1a64347894f067a29ec80b8a3f1fca0a9c1ce90ee85630ac480b831c85630c741588321147d0f661f18a0886b70a141cd43218d321a3c7f282a7073a282419090e714f5)))) (q (q (ReplayFast.packedGroup 6 0x439c89c893d22f245f41e88aad22fe18c48ba9172a2ff342c2b08c4ea2fb33748bdc561187d45e664d9105a20a329a49ed1390406080411880fb01e603e48a0917522e6163c49e8cb8a2eb45d4362917798263fe46805175982a3fe4681517399fa45c63628cfa927b0024873823101e603ec101916f040245041e881ff22e2046489c80c103fa4144211858f1a1618c449e828518f5450666e8cd91816163c8a05171a2d62ff47fc8c48a2df329c6028ca30b1e3fe465051018cea301c65c8ff9220124f6033803f045624f415f516d989e337c08c83d1039d446636291188e1f1c3c068422f87a218c42c8822ea2d731342c78c46a2d3342c2c78fd4a2cf459c17d82fd19aa184466f5167a1ce326c64f8611222d45963c386dea2bf445c8af516399aa33747ce858f19ad4586848858f194d457e64d82fd19bd443e256910f085a334a41fd05122be073c08c883ea2bf43ec1e89148a2bb03448adc7050f121bb40405159895e12a2118c009052208c28abc0672229455603380390101454e2b08c46a2a3002487381fd229f04d481f8c68a29b303c60a858f228f18c4250511785f6445a88ac0d1221f1c143c486ed00ce442e020847f0101440e2568ca0a07740ec66750978dca1de224cc2fb07a2004c00a81cf09320afa118c23100120a5465542318012442c1184fd780ce425a118c1fd0012439c82881ef00ce1ebc89d91150462002487387af22763f5c88184e72299440e10180090f5e439c89d82311fae07f482881ef00ce034438287890e961b146538ccf050e440c63d4fd783fa0024873905103de019c65482031a163f5c06887050f121d2c8879103859a0ca2118c00921ce1ebc89d81fd20a207bc0339147046231a487d81ff0406313c68581191fae0344383878b0e4a073c2c78cfd1f3a158467b423180ce07f400487af21ce44ec8a3905103de08c48a78631229a034438487870eca45343628651040603ac06e806719f63e742568cf5083a10b4881514d89da4532118d051026a08c48a7c20322931b14653423183de0f44362823122921d0c3c5870701a24536275820320e5452e7ce8cfaa2930af41918ac70c522b22118caad09ce164406887070f161d0c117c2bf046208bc3445147a1ce41440f791158406316c66f8c9b19ba07fc8958c3f01a20464383878b0e4a1db488a86310b1e128421381cf085245161e98688a15342a467b84e319f9450e38280d0a2833fe466b513f800a020289dd11b05ea326a89cd10b001144d67ef80d0801307fc0045133845a27e2836c4e509d241b27efcfdf066144be2ff8cb0a25713942748cd722273e7466a510da21a0c041818c86a21b325417f8cdea0e741cc67d5103a21a33aa880c58f196540c633f85288abf157c3444ff18d8a326a2d5c5f32081100e3188aad09420cbe1e9832e87030e0434441bd8c622ab2004c203001207f40f780e901ba019c6188c35189a023c0de9101080630dc16480350b56313c1808ff113f203e4079910318713fc607580e30bda17cc23c8c448b5700240fe8c310406313406e80eb01d2100c61b8c35058a44040de808f03de019c330865d0bda16ac4fc82f3068230e24fccff104e9100e0048203189a440461a81bd03fa30c404781ef01d603a403382f90806313c330865d0bda09d439e877d0e1a03442d5c0f901f630e433a8c48880700241018c4d01d21b143c08c3e865f109c2148688837b03a406e8227045a0b2461b40098d321a3c0b8832f080600241ee8383074616ac0de8203070627e41c19030a20b1b1465450318b42169c52249f9999e32e420a8a15225e27e20dec32f080600241c181710d321a3c1ee83a30b560bfc03380f9220a06f41018d0b011e0bfc8188ca707a244cc504503183de03ac07480dd05920b1401a82cb095a3f8c2738cfa837b019c17f838301f244142d5808f03fa07bc07480dd037a1b1481890fb05960b12882c0eb01d2198432e85ed0cc6403688282768b570bfc0fe80eb01d20374895900d0e6a1e243a586c518d21974331913d18ae03e419841bd8b4e2802004c1fd2272316c19785ab02e21a6434783a301d2080c89a840300ce44ec65e8009037a337c89e90ff01f2444a89ec0eb01d243ca0deccbd03fa316c04785ab02e207bc27681bd054e43fa89bc631193506f6180806701f2034438287090f121e1c3a58739066209d433186470bda2bfa004c1fd18b6023c2d581ef01ae03a406e80670422105487f80f905e6444c66f84ed1fc60b2c1628c9b00120b3460581bd18e5444e17980eb01d2198432e85ed0cc609d4882cf970661100e0b881fd01d2441410184030f02316a201c0e902e2441489a832f01d6037434c868f22720e8c89d840305e60be4180913721fd100e2d58067227a09d439e877d2226335c2728402a27b03ac07480e30bda198466f85f308ee3352201c08f03de019c38680d101f2100a89dc56119aa3e7466b858f0b42291289bcc9b19be44dc162513982e203a43c051378682197289ac78119b94416197817103fa019c34c868f07ba0bfc1c183a307b24414895808f040644c465c80f9226707bc07580e9226609dc39e877d0e1a0344329909d1a1544ce07580e90bda19443308d0aa2630a9c667512f811e0bfc07480dd00ce0f440e08ca705920b1487b82270596304c13980f30076) (q (ReplayFast.packedGroup 6 0x125c875518589ea4606033901b13f1458686381c3838e33ec2c88023011e019c68080fb09b6070c1778315062e0c446498cdd194e08b40f980d10e0e1c243c587870e861ce415f8fe90c660e020e1c1c321393e5e1988f971fd10af626d806708460af2850c067057b120c23741c3838e33ec68080e101b613fc67a84230906428466e81c3194e0af48c39054a22b3fa439a905321771e242f6874b2206196a15ec00907f6120c0e38cfb0846136c07d8023011e019c85d846f0bda196c33182bd05e232e4860c40d199d0af626d80d10e0a1c1c3c4878b0eea1d0c15e50bb99f6136c07d808f00ce1d943c3870901a20bc4837d0171971070e00483ff06fe0fec68080fb011e019c11c82c91926089c1198c7b007e020437687890dae005c0e1906ea143071c27f8cf50906108c06d80e109b603ec011808f00ce07cc80e8ca705f6034438287070e121e243c587870eea1d0c3b2846f0bda196c33182bd8a3212bc24a84b109660af46758c13059642ea80ec06704720b24649823305fe08c463d501b8bda16363388658838f163428281c706220c5418582ef01da037c2c781f5011e40747ce84a91ff212f4256841d218244e433880670cb217b4850901b1915428603384e92142445289cc0f901e6301a88ac0670eca1ce4237847f20823222860c58f03ea023c033916f21223274079803b09d2460280ec311062a0c2c17780ed00ce32846598c8d01f219c480dc22d0cb217b42d489f88b1b071c18b82ef01da037c2c7858d22c6335c66c84a9095e44e22c6c1c7062a0c2c17780ed01be16342c781f50046023c033901b203a3e7425484ad095e10b486085ed0cb2198c8b08cb519e2339c07c84e92229460623f915ca2c307d4047806701f6137c89c80d119c61c14244878922031dd428c50c183ea023c8608cb519e2339c07c84e908fe3f5a860c1f5011e019c07d84df227244cc645501d80ce33e464680fb09be08b406889f90e0e1c243c587870e861ce415f82730b9e0e0280dc1c7062203942c781f52039071e84e81c70b1e13fc27d8cef22c215848b541c7a18e071a33ac0990592009c8c241c7a31a071c17d86750b1e07d4011808f00ce45ac67c811901f6137c06887050e0e1c243c4878b0f0e1bb43ba87250e861ce40e4901b0cba198433185ed231e33bc3088c8d070608b413c501b99f203ec07080db09fe33bc241910120360ae20e3c58f03ea023c0e390c1013613ec01484ac8ceb163c01180090d7e01c48c084f50cba19d48c2918b194232cc08780ef012a303c17482cf0f51462e04d918b0951461635f8099058a0b24077823323094606038802321820bec8c6858f03ea023c0338cf901f6137c06887050e121e243c387750e72460432e86610cc617b48c78cef0c224104646518f89be03ec241859d0a394606047858f19f203ec0fa806709be0344383878b0e861c9438287890eea1bb4038800901c2036c27f8cef0906440415c901b0392044c001914180fe44fe0c3817ea203019c89f501b83ba1afc165901b016602e402d84cea03733e426f8c0f013e406a860c58f03ea023c0e39183203b440484841c799f2328426f809904720b2449e82272301008e0e281c7203a008c072831721823372011c02319ba403c66751038cc60cc2011c3d12182329c0138023059140760e081c5011e019c881901d0a0a463c177830b062e0c448a08c9b225632b4079803b059e43c4050515b805203ba80ed103011e1afc8ad809b09f612a425684af085a135c04e918f05de0c5c8a0901d22c5463e8ad918d89f642728add1030b1e335c18b900f1989440e2c783d122b6009c011802901ca039c1649102a30f42fc667506f9a02023c26d9187194e0be483751879a02136c0478099058a40d419e8cb8a183023c00486bf07a2329c04c823906220b148c182c9192633ec113823305fe31ec01f90c11a0213d48c350c180ce03ec26d89f901a217b438386610f1613fc36d90c119e9458666b831722c1462e29080eea31304040775161a17e33128adc58f038a023c00486bf07a2456c8b0809904720c4416282c9044e08cc8c18cef230213c48c3c65d01de19d48c2c10505d9460e04c8311059200d427d84aca303019c6778cf9191a13fc07d84df05fe19848bec5ed13f1456e1e8858f03820714047800900ce13a48808505021e13d48a88ca122de026c25480f3007603bc25780a305de43c2880c4e90b1e023c00486bf127a026c27d84a9095a12bc01a842d09ae4404080913901de0c44651493d80ce328467c809904720c4407d893ca2a313d418890c4a273023c80ec0fb09064072880c2ef05ea03bc1648103192d24f61648483191a08cc17f8c770463034401f915a801303a407581fd046203e407980fb0012315c5ff8c631ff21dc48a84009846203ec07980f9001203ac0748201040624f44be910122d245f489c8cdd19f6342c1e881bca273440489c8aa78b422a9a89cc20101d6002411880f901f645f41e88cd921ce44e4877517d81d203ac004823101f203ec49e9169040608048739178a2eb181423b51698cba1844658867519e1440611880f301f603ac49e897d0406080407c800901d2458c880916922e2163c11880fb0406340407c8cb901d644e606b9030a2031974308910119e124f6101820103fe08c407d80f30012) (ReplayFast.packedGroup 6 0x20fe3b190f5221a1374011808f0376002403386990d1e07cc06887070f161c940868c91013612b4014803301de0c1441f818502fe06741cd4c918e121e1c3b287070f161db423384dd0046023c64890a123660c942f9849b228e12cc8dacc7f0702300a8d9c0230906413c8b9c3d11505324621191728ec7120c26e84670046023c03386950d1e324466e8c8703ea1d8c66f910d0c2a46c62f980d117461c1432487890eea46b62d0851c8ec703b426e8023011e019c27d8cd708461d8c33982bc8ec71d8c3b2878b0f0e1db4384849b01a212cc17c91ab98160e0464d4c9189061374047800900ce07cc648910d01a21c1438487890f0e1bb43b291ab235a061c0c9807f000e00f48508c2f0be6306a8d5c08f03e6019c06887070f161c9407680e1004606ec41f917f203a0b242b08227158e30d2648c1f301da039c07084dd011e002403391ab01a20bec17f8c9318fe15842ac82c9186a324401891af833e05fa8d6c0db01ce1a643478183044610541cd51ab89f603b426e87070e121e2c3c387250eca44bc85086738bda19cc32d512f83e6008c04780130846073c1e881bea01b0024033831707f60ffc32e866108020dfc33185ed0bfe44bc8068c8aa3530bbc32e8671191e0bcc65a51a79eb633628d2c39307fd468e7ad901719b1468604d84ac9fa73f4c0774ac3a1662b0a644d19f011e019c6448cb30cca3f828cfc2f70602320284cc06700ee325c63f85f3213146761c186311411466e27984fd19e14666039830701dd465e7ad8cb4a32b3d6c8c9cc110702328a673cca9070230520cbc09b09f212b4216841d006600a47ad82fb011e00240338c8f19ce08b4020847f01021bb43c486d70e6a005c7f4811702320dfc6148c4902fa065c66451918912145a8b7c09b095a10b401484a90d7e0c1c8ad916f01dd184618a8610a31f0c1c879518d80ce45f28c5c4fd0a0233da8bbc067000e0202899c325226544c6280911f862a442287bc50121e943ae27985011a054306248909109ba3d6c65140238b5e008a849c0090b713f3600483f919153226047806701a2002421190931f6e1cb604c87070f161b6c38287890e5a1bb40478067058a0b24165801f0062089c1198c6b007e005c03e824b0102045c0c38369090a11fc60d8c911f9a3222849c09900ce00242f985b901da0b2411389f8958f019c56350838606023c0f9806701a21c243c387650012328463f908307f2327a841c0090be60af47ac8ca2a0df002483784831eb2340a837c0990012019c040803b007e16e460a8c7d01da424a827c7090f0e1ce438287890dda32a404c8239192a0f74886800900ce447c182822922460b241398187004e00c41bf838302fa313a81dc38320093f5e6758cef193e136c8a88cf099d7138c26e8ca122a233e2560c2f505fe32023d9c3110f65124e0338c8b193e02641889082845f00247e441bf9942454449e40238046169c0df8f9d19ea08bc56087e719ba124c82790548927342c24982fd09d6023c033822d158f17cc4fc47e79582023c0f983d10fcd2b0607980fb22ed1f9e68582fd15823e7467a84eb0136019c06887050f121be43f38cb91fae2b1c6808ff909de461c6094ac78d7a1afc28286650d02194456347e79f3a2b046858cf509d60bf403380d10e0a1e2437687090f0e1d9439c82911a160bf467a84eb0012019c34a868f1926185411685f304f21f9c237837f0706001c626807f030e060a117c0230b4e342c0df8f9d19ea13ac04d808f194e08e464983010be640ec1178cdd03e633aa81dc5a7194e06fc07c90eb060a32e2675cac11f3a3f5c67a4ac19f3a33d423f848319d63d5468041bf8b4e06fc07c9131197117be2f98ac087030c1487b41bf8b4e33ec0df838119b9124e649903b0f5d0e0601185a7014e002418490c107f508be0048067013208e41878fef19260b241ff83fb05960c04113837f080209cc39a87890e960ca483741bf8046169c68584e7011e019c0f9830301a21c1c3c58743037e439c1178ca6837f008c2d38d0b09ce023c0f9806706060344383878b0e86324c0df8ca70c620f4411682be837f169c64980231a16139c04781f300ce0c0c0688591037e32e41c086630cca340424980d901da149c25785ee8c5b18b434445ef89ce0344383878b0eda1924325849d002a27e2249c0990012019c1648675044e13c44fc85f319e90e0604c830301a21c243c387391fc20b2c163822713f209cc2f78380837f0264383878b0db61c143c486f90b4e023c033830521ee0b141648c130596089c01d8f630142124c0df8016a30f0b3c8ac8f62a2b7026c8ad5185885a45be08184d6a2b713bc088915b095945861538cd099bf3ff466f510b80ce33dc8858ceca1d7026c00480f101f203cc07d916f0592009c07784ef196a43dc6084f63807602920e3c0671fd1070e3628cfc8047023c00480670046071c0e1809b1f3a13ec2549183095a33d42578ca7083a10b4675804108fe3d8c6808ff9182603cc87582ef06160c5465c8c93059e08b415c80810e8b1b943a250eb813613ec2568029231619727b1c08f00ce03ec26e8f6305de0c5c66e81f322b93d8e26e80fb0cba198433185ed0a323d8c85041c3838e008c047806719f6070c27a916105de0c2c18a8317062232e46498cdd194e03e411681f3230a))) (q (ReplayFast.packedGroup 6 0x33528dcc82119ad463e87380230012459e2dc81bd99ea329c6858f9d07a206f467d432f811e019c3278279060e443c8b380d10e0e1e2c3b690e7004646e48df832ea21f193c13c90e70046023c0048067221e463c8af80d10e0e1e2c3b691c31936337c8b8916f19ad470e383878b0eda09e48738009238316e43f3c023011e342c65387e722e233ea8c7d18f04f1443e327827921ce008c04780672372457c06887070f161db48df8c9b19be45c466b809b221d46fe3278279060e439c03980230376002408680ef0fc21b1487d4811896620428dcc279060e43cc327d0170c9d46ce27f8cc2a2e3108c8a3512d8b422e52327d1710c9e07cc88984fd19a9193e8b8827921ce193c8af8023011e019c06887070f161db4896832f9936335466f8f9d19ae18c48d9832f155944b613c90e70c9e457c047806701a245c4011912d0d8a46e41e88aad0c621944555860519ea13e467751b9994e13f464f517184f245c40f991b8a2e309e4873864f22be008c047806701a245c4383878b0eda46fc66e8cdf09f2335c21191b2a37f09e4873864f22be023c03380d10e0e1e2c39287050f121bb48b88483004646ec1e891bd839e000c04051bba1ce16bc65351718c9e09e48b891b9851a32f28b8c08f00ce0344241802322e6413e362904e8c9f09e48738023011e019c28084fb09fe444c3278cd5193e33bc8a5c3d105f644de55680d10c661c1c3c5872522e2073a889c1f303ea3372327c08f00ce444c068864f226e0bec65e513784f2439c3278c98a227193c24184fb0a0209e41838705084e1e242f687750cb6198c28e85a1199d193e1468278884f1c243c387650e0e1e2c39282bd214244bc66b4279a02e09e2201c64f01a10cde17c8fe884f3008c004842704f23364088840309b21dc44d983372225100e213827919b200242018f5919b9100e213827919b20444011808f0012019c0fa914b0ee2443466f80d10e0e1e2c3b6833719aa01d47ce8cd7104203bc18284031935208604c9137104d0cde66f8c870d2a1a3c23385f30c2a20744108ba3155603bc3248305174a326c19b82b512f51dc61858770a297109c13c8cd9190e008c34a868f09e213d466a861519be33fe2f98ba30c9219fc5d24279801209e426c85b919fd45167ad8cf099ff33fc8838d0b09d6139c8a58c0c99ff136487a427984f2109c84980230d2a1a3c07080ed09e613f428084f921d6466c6478cf90c2a17cc5d18aab0c620f84324908315d62e941a182c484f309e487a91b103e6023c033842704f243d488680d1004633fc2338f9d228a46e41e89119155946e603a8009236f1b146808ca7022232428a2c1f3011e019c06887070f161db43a187250046340c8278fd502220f44116849909361f840e682b9095e027c0ee82cb0172305267fc02300121a543478615181a33fc2f9881d17462aac1e886c50c92329c8a28ba499ff1c1c3c5872503e6008c047904f07a2073c555811d023617c43444279884e33fc8868279181a13c4838cd010d8a340a13cc6950d1e119c30a91b103e6023c03380d10e121e1c39c80ed01c2008c8db85f315560f441f586c5194e41c413c51b783e6023c03380d10e0e1e2c39280231a16340c82784ef03860f448d7caad22fb073c3199171823a046c3444cff81da039c0f98427011e002403386990d1e13ec27a84ff19f234046478cf108460bfc06887090f0e1d94339856108de31242428cff033e0a9c1cd818299c71e2c3b64c9181320c140774763813612a2213c5af0046023c0338763084e34246488cdd190e33540fa80751f3a335c87a910d19be0344383878b0eda338c8d94d0989be136c8394c91884e1d8c87a910d181a46c47ce808f03e6019c06887070f161db40118c91091a45f48db917103e6023c01187070f161c941e881cf022601d4004916d235e34228bec075011e07cc0338ce3883a00548be847299233e74383878b0eda1c9438287890dda07cc011808f00ce338c8dc83d1039a073c0ee800300fe061c8b88009192233428dccf9d236f1c1c3c5876d0046023c8db904e992304346485145860a0d1241fc06701a21c143c486ed010200144fc434581320b141a280ee8853043410e44278ec6008c047806701c203b426c883f19ba33540fa8f9d09fe335c8868cdf01a21c1438387890f161be4392876d2366001c00984270852073c8dc9145193546e61c082c518160b2c25980a4a367451c24d8c9b09660e04605483f89b21d8c011808f00ce07cc41f910d01a21c1c3c5876d181a3e7489691b3236e45c68a39170a36f1b1467d8ca709360e042598c12a3671d8c0338023107e136404781f3221a034460691b10e121e1c39c80e7083a005423a85ed04e944b6383878b0e861c940f9808f1faa413c24c912ca363324c8bbc6c5192944b6383878b0eda1c940f984d901b60384011808f1faa413c24d83d1095e12c425981cd19da30540ee805b0169338e38287890dda45da648c4150435303667a86c519ed20fe0f984d901da038404784fb09fe33bc64582ff01a21c1438387890f161be439287430eda20fc24d80070932327c1c082c5181a0b2c052483f85fe036c070808f095e12c42598ce3181a0e0402d8c9f225a02da3b1c023011e019c34a868f08ce1374241876321ea443430a883f19ba321c66f81f52361) (q (ReplayFast.packedGroup 6 0x2438287090f121e1c37687390b7224f461f917f00e2021261fc665191102160048067192a45fc0408085000a061c83d8272927b32b43b2ccbb0de31b1465c4279838e120c0118279062e1974330861d165509e60e3911f0012443c0e384830236023c004806704f2446c06887050e0e1c243c4878b0f0e1bb4392873920460f44643883f1fd202142f6837f030e19840728175030630fa213c08f00ce046c88d80d10e0e1e2c39287050f121bb41578023001243bc3ee81cf0226000c08c807f227e30e213cc11b04f2109c56082f3190d109e13c81c70906023c03380d1084a460c1889121084d1096047806701a21c243c387390e0e1e2c39287050f121d2c376802318fe326c41f80810bda000c0028659039e09cc33183df066109e608d8cad192e460c49e41c78a0a046c01186bd0d7e071c87382790f5e1a0480e842503e6444c66f8c9b09f21994317ccd70c622ea2212c0230236071c87382790f5e141435e86bf0d0240748af8483011e019c06887050e0e1c243c4878b0f0e1bb439287650de2408c1e883d319be19945d4862f0ca242842128688a047008c0478067237940768778cbb155a209e3248aae8de3141435e86bf0d02326c64b8ca90cca2ea43628651194e0af427c8ca084f3071c07680090a0209e488991a520a909e627d8501038e439c076811b001209e41fd83ff08020e1c1c9832f0de20bc43b046f182361d8466786f122a51d8665c856118710cbe2338c01186d09e627d850101b603b407084830236008c047806704f2446c06887050e0e109c3c4878b0bda1bb43ba87250cb64554331851d0a3212bc2d08cfb19ba12cc1e88c13039a077405a427989f614040e390e701da120c08d808f00ce326c6538c9705ea0cba0e3c48308ce141408d80230d2a1a3c35e86bf038e1a0430a876104f207cc66f8c890cca209c6564c89975219445d2482780ce320441385f320a509e608d81c7014e046c0e3876104f20abc241901d191216bc649501d855e046c3b08c8922ee321a644c08f00ce0344383878b0e4a1c143c486ed004606ec41f80810be6000c66f90fb039d1d86886919f1ff909e635f811b01da03840dd85050906071c3b082c5059208cc17682cb006a119c047806701a21c143c486ed0eea09e480e8503191241ba80ec48308ce12ac25784c30a321994885476188ce1a3c34a86150d7a1afc3409099195109e66409023197608a456341c781da120c08d800900ce14040e380cb03ea444c6498cb907f60ffc200837f04624454653423181da038416482c5044e0b2c81541c78a0203b408d808f0012019c11883ff06fe071c6498cb905e603447f5901c838f046c13c82af038e31b4199c2f91901071e13c800901da08c41ff837f07f6100427d811b011e019c06887090f0e1ce419986f1038e3232378c08f00ce034438487870eca1c1c3c5876d0046108c15e84a10bda426c15a8aa6866703b46558561217e30e213cc0ed001208c41fd840109f60384241811b011e019c13c82c9058a00c411382330596407484082f3191a31ac01f80810dda1bc43c487870ec21d3c15e8333217717b4872508181da039c08d808f0012019c6599023084600fc04086ed0f121b5c00b85610ab2045c61c8cb7183e06640bf501d81da0384241800907f6100413c82c50596019c06887090f0e1ce47f18827801203b41ff837f01c24204640427980ce325c63f82f301a220fc85d87048463140407680e10906008c047823119ba40748b98ca6846313ec07680e10906046c0478067104e09e41648233127a321c6568c7305e608c249ec6450a0a046c011808f00ce2b0449e80d108461c1c213878b0eda12847ecc5cf0c6d209e27d80ed0906046c047806722360cbe0688705084e1e242f687750cb6198c8d6427981b603b408d808f00ce325c64d8c7f05ea034441f87050bda1e2432d86ed0e96198c040832d007600f41658c051fb2307208dc02300120c6c13c807321ce0c1c08d84d9065e45bc8b491a319be139c89b811101de194c41351a3a20e008c00481bd231f0fe48a2516f865e1364183846709c644dc8ad8771215144de8b78cf8865f136426e84e109b63f54308916f19dd046e197811b03e6405c8d191128237405c08d832f04f20c1c87380730636008c004919b22d246e48c79137237d46e666c8cdf0222456c8dc80eea37f3fc4654519ba336413c8a5915723771b140de515799b213c466a514ba09e340c2788cf6a1e7328c2788c9ea09f13d427f8cf08237405c08d411d81a2338c383411b865e09e418390e70046023c0048067023643cc8af80d10e0e1e2c3b6811d2386023c033827921ce0c1c197811b21e6457c068807300460024827913787a21f8436280ef0222340a08dc32f04f2439c04780670236070c8af80d1226e33642798cdca26f1c1c3c5876d065e070c13c90e70046023c8dd87e709e613e4875917119f1070e28084f51a01046e1978279060e439c011808f0012019c89b915f01a21c1c3c5876d0236047664d8cd919be456c8b88cd68237023c03380d10e0e1e2c392832f0046413c1e88aad22ae073c3628ced023a046c6818f55038618cc3445137811e13ec27a8cf919b2452c651464f87a244da197c0090c9e0cbc80b910f8b72444a197d0170c9e09e4004910f065e447c8c78cdd07f2) (ReplayFast.packedGroup 6 0x23c033910d01a21c1c3c5876d06b2038407684f30926109e16484270589124e6548ff10fcd11c6347869508ce185435e86bf191e1a0468181c78be6071c5d241bf810a109408d808f037e413c238911b092618cc643822d230118ce047806701a21c1c3c587430e4a0214827835900460f443f081cf039a00440ee82b905960b3c16686330c5f019c06887090f0e1ce438287890e963fa48c683e321d1124e0428425011e019c08d84712236034438487870e721c143c4874b037e413c1ac8023191e33641168fe9231a0dfc32c9129220511c60428425037e413c2388cd50f66326a238c471010a10940df904f06b2023c03382f501a21c243c387390926424463f8671011e019c06887070f161db4042904f0046197432c80d9231a149c00a8ffa884b07cc8d39112837f06fc212811b22360d64011808f00ce0344383878b0e4a1d0c3178c8707a21f840e781cd0022077415c82cb059e0b34319cc03151231aa317c7090f0e1ce427a806720364102212c11b22360d6404280230d321a3c35e8c8f19b208b40f983d118e60b3463c82a10736106c8948a72837f0d64042811b0046023c033847109ea45448d48c9b03e60344212870708fe1e2c64e87250eda19c47aa912f0cba06fc06c8499893612bc293447186b202146478ca319b20bfc04c831105920b140f98427844e0b2c639435982360d640538359010a046c8648cb486b3046c1ac8085196a24f4279909286b3046c0428cb509ea0d6418a90c486b3021408d8cb509ea32b40f98023011e019c56080d10e0e1e2c3928359196241e43d98c9721de46ba1acc11b195a07cc0428cb50046023c8a88c9721de109c0e781cd090a11fc08981170232077465b8caf183e30e40cc805f0a9a059a042c08509ba138426d8d09045e3f5213cc3d107062802042c11b04f2029c282811b0d7a1afc13c8681010a008c00486330de20d64873862f08e21b148b3447184f20d64873915f011e019c01180850a0a046c35e86bf0d0218cc31781f301a21c1c3c5876d0e861c9438287890dda06ec24c43598de200248878279221a18cc282811b0d7a1afc34080850046023c033847119be321c3178665187e02642f68fe113f20b2c1ac447184f24434047806701a21c143c4874b0c66141408d86bd0d7e1a0401184710cca2abc327c3e1066111c6636809904f24434047806701a21c143c486ed00460214282811b0d7a1afc34086330c9e01d43788fd5192a3fac040848908e233b27f5c08f00ce0344383878b0eda1c940118039000e000c002803b0936072c6398c15095e077416580ba98db09e488686f1001216e463646f18c66141408d86bd0d7e09e4340808500463fac873915f0c5e07cc378462f99be335464d86651f3a18ba378c08f00ce0344383878b0eda1d0c39287050f121bb4873850502361af435f82790d02021401181bb201a13f4378500d99ee327c33283d1155d3fae319850502361af435f82790d020214011864f09fa444c011808504f2141408d86bd0d7e1a04319864f1f3a443407680e1011e019c7f58cdf19ae19945d48fe10c620b2c1628c9a9fd7008c04282790a0a046c35e86bf0d02193c27e80ed01c231b416482c5044e0b2c63991b099131b146494c73811e019c06887090f0e1ce40118fe304e60dfc8944c6d811e019c06887070f161db43a187250e0a1e24376850502361af435f82790d02021401181bb0de306f436284999faa32a487d849920462abc287849a8c9f1a543478cf70c2a30fa319c11b04f202146568cb1197618cc84986f08c67046c27e86f084f302140048279062e0ffc319911f070e46ca319c11b066618cc8068c6d05e61ecc645463380120c5c1ff837f011e019c28084ff191633d417981f5206a03447f58c9e866732c427f87b30c2240341998c9684f3021408d8023011e019c13c863321ce447c89d850109f613fc8898cef19aa193c64f4633810a09e40048633221e021413c86330046023c0338c8919aa321c7ce87b305e6335c64d80d1045a1c1c8c6878b0cc21964392876d01be03643318fe105960b3c1668c0b18e6016405b80b3095e077424f82b50399322604282790c8a008c047806705ea0344383878b0e4a32241e88aad039e004480e8aab0b9e17d280ec5ff231a322a644c08f00ce021413c82f501a21c243c387390c66124c64f842500ea17fc244847308563272249c3110f6619842f684928c67008c047806701c203b428084ff2226322c66a82ff01a21c1438487890f0e1d2c39c86330bda196c3318fe106620b2c89482c506fe3fa464f46339916019c820849284f3191408d8023011e32b465881f31f3a13fc3d98cb30c22325c8778c81158208b4556918d0c6617d455540858a0a046c01186950d1e1af435f846704f21a0404287af1ffa185461f8c89190217cc0e3c649174502160e38009221e09e404290e722be008c08d85050d7a1afc340901d038e120c047806701a21c1438387890f161dd43b6905519be326c3329171105214648ac8cd6a0ab09e404290e722be023c03380d10e0e1e2c39287050f121bb40e38483001241541e89022a0ab32a436290a2810b141408d86bd0d7e09e434081c708ce008c04780670d2a1a3c8868615010a03440f98cdf187e32b2042c4670d1e1a5430a910d0a0a1af435f86810906))))) (q (q (q (ReplayFast.packedGroup 6 0x21407991ab0522021407991b501f646540608ce70012008c08d81bd181a01d48db41bf8672287421241bd8d2a1a3c23385f30c2a20748db411b8012008c04280f901e603ec06080cf0d2a1a3c278861519fe3032067c6950d1e32d466c8d0323260f443628aad1a0218c43288cf915563e7427c91370c29030608d84f50ee2021407c800901e244e404a802301f606fc65683d10fba03bc18a8c810d7a03042128a010836033c87f40c18012046c27a8771010a03ec07c81bf195a0f4401180f1227202543ee80ef062a320405f80c1011e019c34c868f06fe0e8c1cd8fe9075a067424c873c82370214066c0fb01f232d41538cc8810b046c04280cd014d065e0338f96819b06f404284d9062e4272042c1bd004608bc0669107047202141e88aad0ca63fb2042c1bd019a441c04289b319be33747ce84eb228903360cb80cd062a431a066c1bd09b20024066912b039b16e466e40cd832e3d6c2d58023045e0f443ee8197037a046c00486bd1926033450084250706106c62680cf8786060a066c3d10046324c06680cf011e002403386990d1e0dfc1cd8fe9075a0ecc39e877d0e56073408781dd043516ae2d681bc89331df410d872b03ba0732213c2cf1291065e11781bd010a002466c819719e23e7467c84e51f31065e0de84d9223e021427184e919f2065c6804425a2522852117c1bd010a0024117910704723fb427584e7231e41ca1acc3b3073508e60de9107010a340c68084eb09ce45147ce8cf8845f06f41188239212213941178ca6847313a467590c1194d08c626c91830f663f5a0dfccb5192e0c4433a41bd823606f40df80a6838f019c11841bf837a0214004831707fe071c11c84f50cc20a040de8317010a00241ff8359037e0bc40e3823909ea197433183fb0802023c0338f5b192607d489a4239991e0e4c88f8c49209e15840e141c786b206fc1788009037a0c5c1ff837f07f61004042808f00ce3fa439e87350efa1e24386874b01a20cc40fa8663038619720dfc1bd062e0d6404290c900120ffc1bf83fb0802019c651809904723fbc1648c8f0596089c179902a837b0d64042811b0046023c0048067084a06fc873913b01a21c1c3c587250e861db40e384270c9e06f466c8cdf19aa3e7466b88210c62451c24f8013002a12bc0e582bb03ba0b2c1678c0b020a02e20ded19b2276109404783d1155a1f840e781cd0b56004408b81dd05720b2c16782cd12fa12643628631037a0fe4677464f884e071c0428425011e019c1ac811b037e439c89d80d10e0e1e2c3b687050f121be4011864f19b2337c8b88cd701363fe427791871815193e21381c7010a1094047806706b2046c0df90e722760344383878b0eda1d0c392802300120f443f081cf039a004c008811703ba0ae416582cf059a16ac32784990d8a470224ccc2f182a31f402e84988c9f008c1e887e1011e036c27984ef0fce453436280b3185e017463e45ab955a1af435f8681104e340a213c085037e439c01184272336327c0399174884f109c0df81c70012439c2dc9178884f06fc87380851946326c0e38ca9084a023c0338359023644ec06887070f161db427986c50fcd071e0428425011e019c1ac811b037e439c89d80d10e0e1e2c3a18725062a109c2d581c719b116ae18a80850046023c1e887e1039e0734008811703ba0ae416582cf059a431c6148c1118f2447c02e80db0165109e18a90e71946071e27a9108837f021421283590046023c03381bf221a034438287070e121e243c587870dda1d2c39287430eda1ce40e384270b56336466a8c8719be3e7466b9041228e17b42108f5d19a516ae0118085055e466c8868425011e0f4455681cf00220ae4167897d0b5618ce36e8c948b570214212808f00460f440e7800302261f7400480671fd2410403e837f0c9e061c0be916c884f071c0428425011e019c0df910d06b2046c0118009084e336466a9157190e326c03a8f9d0cea335c06c847701320344383878b0eda17b44fc8227002a0b1c24d82cb095e3f843318526884f071c0df8427192a3f346444427838e0214212808f00ce06fc88680d10e0a1e243a58359004616ac213847101ca03b42f686330c9f1944325864f155918ce23b8cf68b57071c0df8023195242442489083237511c604c80d10e0a1e243a5840313f20dfc1139129058e0b2c19444278132109c1ac41c7810a10940478067037e443406887090f0e1ce4383878b0e861c9438287890dda0d6408d802308ce11c40e3863307a2321c2d58cde8c671a3c34a86150046023c55687e1039e07345558011022e077432882b9185e442c16582cf00be305424cc1050165071e34781bf0d2a119c30a910d010a10941ac8023011e019c0e38c871936337c04c85f3174627e4113864909270b1c1658fe0838f008c08d8085037e11c4212808f00ce443406881c7192a31fc24990931911124e07684ef0e5a108c64641c78046046c04281bf08e21a3c34a84670c2a10940478067221a034438487870e721c143c4874b06b200242498633013219d406c81c70cc63f8419882cb22520b1c1bf822704e5071e347869508ce185401181c70046046c042847108ce023c03380d10e0e1e2c3b687050f121bb48858f5519fa108c24c463388ce32a483a85f307d62aaa249c023023602140df8471084a) (ReplayFast.packedGroup 6 0x70c04281db00620b2409081131fca008c280811b09ea033426c806715821db404880d10e0a1e2437682390182323462381bd184d08e60668c8f189230a40dec1890dc1030626c81c31582008c280811b09ea033403380ed01c2002404281db00620b247f2811302421db404886990d1e0e8c09a8675037a03042f6912909661d8484d82b5205a2a9c60940858046140408d84f5019a13fc26c80db01da0384004806718ae31846318c6718be0bd404980c1010a120c06884af096212cc2f6870518ba2ffc32d878900b602dc33187750596147484d85bb0ac210046328c310446069462c41c3804604d40048067038608e462d832b19be025c0ed90dd0066048461181890952024417e863119ae3e742568cd509b213bc27c80cd19b2337424181f90f9912a611c81bf060a326a11cc1c300121afc11c87ed21ce0c1c36e86530fce141404d84a9095a46148cc47ed8472008c00487ed103a026c7ce84ad18be00cc0ed481d8fda070c88682390012207436e85b9127925f60338c4f195232540fb83831fee1dc249ec3050046046c3758825104f1b148394825812e00240ed812102263f94011813500ce024c273863118fe307461b8189070605dc38f87830e1603440798821a05a3012375c0230236025c00481db0242044c7f280671952342c3b88091220e1c7c3c1870b0dd6034240ec0230012317c3f3807501320c14162833f01dd1fb611c80090b72070c11c80230012207404d84ad00663f2c3f6481d838608e40118135001216ac36e8305220a44643f5cfe522fd1bae07986ea8fcf008c8a74239852208e2329c023026a00246318c6922b640fa11cc02304721cb408d80ed01c2070c09a8009221a194c8a587e71fca076c018811302420b2487986310fd63e748ad8cf08fd71f7406684f119dd1f9e63184f118bd1cb607680e1004604d400484f321d613e46318cf903b618c401882c91945194e0e1823901da0024329915b20e1194e011811b0386443407680e1026a00243298fe503b600c4089812105921f7407991050dd618c48168c0e8ca7136407680e1004604d46348c5318c240fc049838105922ffc11380f3158d08e614880230ca608e408d81c3221a1cb211cc0ed01c2008c09a800923160fe427c82390c6233ba396c0fb09b203b4070800900ce1cb47f281db0062044c09082c90fba12447ce90911916311461280910706062482e47dd89b2008c09a80670eda024406887090f0e1c743b88631191a311c3788c268ee3019c6278c2f0de232523b6c4d901da03840338077045e31fc61b8093070603448308ce48e5b03ec26c80ed01c2008c09a806718be31a47ce903f18c20b541c082c5012631445ff82cb01a200fc25990b9014919d624180fb09b203b40708067010a08bc6238c27012200f40c487cc8ca7070c32982910c6703b4070800903b600c4164812102263f9401181350cea13e4319870d83ee313c62386558c6230da319d11701f61364011813500ce1954339809101a21c243c3871d0c66019c2f98c4f185e1bc61c18c748cab03ec26c80ed01c2019c0428cfd191a08bc6238655184d19d67f2846701da038400481db00620b2488b8121022600cc24180fb0a0a136401180670236140c25584af0cea45e404880d10e0a1e243ba85a10a2d1bae8168c148ceb008c08d911700ce342c6538c93189a30b432ac091045a0e0c0c486548ce732a42f98c7e8ca70a440118c690606120c07d84d9026a314c2f98653207e13e43f546538046019c1c090ab17fd16ae01187ec8387008c004830b0cea070c87a432f8d7e025c04a809b17fe134c4088c608387102401185ab065e070a2d5c0230a02046c27f84d901c21024066830b00ce08e404882fb01a21c143c486ed0ca50cbe011850109f616ac33990e70046140408d84d901ce038420480cd061600243758fe503b600c437885ed010a0bec19746f18d321a3c141828d07391bae33990e70046140408d84d901b6038420480cd0616315417d80c1010a12bc25884b30bda31745ff865b00b60d0405b46738046140427d85ab0046140408d84d901c20c2c00486eb03b600c4164867305f60bfc63f46738812033418586728dd7008c280811b09b21024066830b18a60bfc339c673010919d662d809703b6009433a80230656140427f911119b91b7604b81db004a19d608680ee8ca7008c004806718be3f940ed8c4502423094327c03d0b5b062403e41bd8046140408d84fb09b206f42d5cc6119f63f948a94499a03e1bb2204c4f50ee106fe011800918b6326c04b81be8387318c0e18fe50ac2312211cc0230012317c0df8c9e845f008c0048c61194206fe84281da837b008c09a84950181046e0fb81fb189a3f9463340c18126120c033808501a217b4382865b0f12198c880408580ce024c37582bc8047002404280f101f203ec01180c1227232d404a80a7019f0c5c27a900f1fa5030680b8023810a03ec07c80c1037a0a4408d80090046021407c80f301f6030406780f1037e302c66f80951ff2335c3188825045e13c4077833908122bb2117cc8719be1a54347861519aa17cc5d141bf80120214078802302360f443f087dd01f6030407c80f3019e08bc07786990d1e06fa117caad0d2a1a3c2788615155619448b0411b810a03e407d80c1023606f68cb893c8237)) (q (ReplayFast.packedGroup 6 0x318404980850012019c06890350e121f9c62a8787062e1ce483483fe819b021401180090d321a3c18483fb07fe1034158839e810b008c00480670386021462d8cad0656025c7f281db037a00c401980cd19ae3e7425684ab19aa03b426c84fb09de13e425781bf0592457c66f8cdd012207e431780d0819b008c042832b18b6025c00481db0242308c0c481c3037a437409a8093019a321c8738c9b095218c466f81cd223a07e48988cdc839b1364271861119a903360498023010a0cac62d80970012076c0908c230312404c0ee81c3037a437437086ef0f161bec06681f919ba469c8168c0b0966028a066c1c3010a32b4011832b18b6025c00481db0242308c0c481bd0dc21bb43c4870505e6024c03380d109b213940e640858386008c0048085047201cc87384a909260fb47ce809b0922008c00480cd1faa317c0ed8033095a13e441340cd81360024033858d019a076c0de8033024212b425584d909de13e425787650b5618bc0688091011a2082317c7050f121dd43178c490ac23402317c4830b5b199428c45ab80ce32a46278c2f1a06024401e81890fd103360118009186203342b090ec8b1b008c00480671fca315c8288c6901f213ac06887050f121bb406691a1006610b462e804108fe4502249c4fb223d08e60428023001208e41f6d021023508e60e18ac1010a3e7404d84910046002411c907918be322c07c8fe503b6048433a42398386021456080c10136002411c81db006612b431984ef09f241c211ccac101821244011806718d2315c629905f09d603e406691a1085a317423f883f20a6003413a40cd89f216aa060cf9d0046002403384fb23064684019842d1f96317462b8c5f18a6414462a804108fe03e404086ed0f121c1439a80d1208213742f6858d18c502160118135010a030487387e71fca1c3404280c121ce1f9c04b800903b604840e181bd1fca445c03380cd188e309c650803d0312024480880d109b2441c2dc8cfa819b021406090e70fce025c00481db0242070c0de8fe5222e019c04980cd01a2136427284e71fcd0336011813521ce033403387050f121bb411c86310c9e307211cc7050f121bb4033864f185d030606080850386008c004910d04723f941f681f702360fe462243ed83860214060910d0472025c00481db024206f47f286e9010a44340e180c104723f9434c868f07460fb424984e509ce136c7f68d0289270f3404980970012076c0908113037a3f9403380d10e0a1c243c487870dda1c743b884930c5e436c61a85ad183518be049806701a21c243c387390e0a1e243a586f90596008c09a832d1fc6191c89489f904ee125400282290706029461982db17f9124e0338c39183e1bc464043ed812e00240ed812102263f94412897c8473008c0048c690fce315c6308c5f18a6024c273823907f2046a11cc0f90132008c09a806701a21c1438487890f0e1bb43a58739047230c41c1840304e6191c1138492847303e404c8023001208e4018811f058e0b2460c82cb01b21b8419481870802088a11cc0750132008c0338239224601f46288039008208cc01b842b18b908e60048075227d030604280c121ce16bc3f38fe5004604d436e80cd160218c48bf40cd8caa313a060c0850386008c88680c1019a046c32986330e5903360e18085221a030404b800903b6048408980311fca06f41f685b9010a44340e180c1012e3f940de800903b600c4089812107da08e404281c3221a03047f286eb037a119c85480cd0ec20f34165862e8dd7024c36ecc470db3158467d462f88ce1a3c34a861500ce1fac7f18fe10be642cc1ef8402819b030404b8fe5037a00240ed8031022604841f684672152019c06691050dd6024489943ed81da0b243ee40c188ce1a3c34a86152152008c35e86bf18d2318462985f30182046c7ad868107da2b0a060c5f30126008c62b80f900ce27e411490d718a10216042911f010a194c04280090b72070c04280c10c5e025c7f28009037a076c09087b306222b0403386dd18fe436c61a8c1b192602440c486d9208d1b760e18085018218bc04b8fe5001206f40ed802502421ecc188803315821db433a84790dba08b404880670bda463482084e50e7a3134616877d0706062483547b3958219842ff8c8b0ca619d6622867518491db660e8675186d18be56080230012318462985b90046317c3d98c55045a024c62b80f90236319c836862e8183021488f808501823f9432981c3037a025c00481db02422b0484e8311019a1ba664686dd988e309c33ac38303124012329c023001216e408d41bd801240b489c40cd8846138c0498ac100123f9403380d10e0a1c1c38487890f161e1c37686db0e7203340de82398dd230d20dec0970012076c09081131fca019c1168017007a305c1c18fe8819b025c00481db02423f9460e8c37037a31fa060c0850046318488f81c30046315c00485b90046314c84e831118aa08b4271809305ea03e4033811b01a227e438287090bda1e243c386590e961ce4331833107c609ca042c1c30046002403380e101da136427a850109fe033408d80851fca076c0188121059212a40608cef188a3094049803d0312411a060c1c301da0384004808503b600c47f280e70182180411c44a9a23644ec64b42398d321a3c14182950739030607680e10012) (q (ReplayFast.packedGroup 6 0x2a9a190c107011e32e407e80d10e0e1e2c392874305720c76165891921960774616811703910ace653822f8b1e0aac13c41bd8d7e0ba426981bd07a20ac41178cb51a020b3c2c7894885631afc1748c071826163c4a48c43053e09e634c868f0d7a0e6c20d8424845f12cc4a38a93059e163c65c41bd8d7e0ba434c868f192e30146538ca30b1e12cc4b68a9318860fac14f839b1465031e56081f3011e00245ef8bf117c22f8c03580fd09b60f4411680d10e0e1e2c392874305720b2c16782cd17a62f7404a8059219604045ea80b3022e07740e440c1818e030410181bd0552070a0ded13d018104465048a01092a27f2063c009017d030651f8009017e023c06380c101320c141648027058a0b2c1c082d503e608bc08882a9001206f45f74111822213c407741bd80122fdc2738bdf00d606f211cc5331e9d08be0608099060a0b2401382d507020b1416580c7011e07cc15490a9211a00245f781bd038604440e6c4f301dd070e0048bf7037f1b145fa40c78182026418282c90012070c28084ff018e319c62f8bdb037e158461840c78182070c27f850101320c141648009018e2fa466e8cd5037e45ea0e1c099060a0b2401383450cb9031e04780c70812030404c8305058a0b2c164838105aa0abc84690f71fae07340df822f0386311a117d0f70d1e1a641d1908d011e0e042048099060a0b2411382c505960b5411781190472163c19e84248473340467a8c7b1826108c02284b301ee029400b91650df908be35f84d322d631245fe84b315260fac51941cd801206f45f741bf8062009c34c868f054a0e6c0c241bd80122f7c5f88bdd17a60bfc02284b301ee032e87880a4818f031c62d90f70235031e87b91128183002406080c7229e032c0df80bf037a33f436283f919f506f634c868f0379071e2c7916b0706324a0dfc009017e1a3c06386950c2a032c8a7869901820e8c1e881bf191a311c67e83250706281a0dfc0cb018e453c34c868f018206f61d183d1055200245ef8bd9233a2fda065c0c7229e1a6434780c10746326c6508c7f186e32a41c180cb07f24522065cca90d2a1a3c64f86150ce6281c5248a63079e164431640c78d321a3c06083a300121afc1858409018e04d462d8c6117b6314c6188c6300de04241c181bd09fe03bc04a80cb065d06f661890f718be158463340c78182031c0de807508ce13fc1fc840906161a6434783a30d7e033c08480ef012a134c0df8cd722c633644088c0a837f0f443df87e10fde1f6c8b58495070632320dec6990d1e0e8c87b80cf037a0a9465e41bda1ee10241e881bd22d606fc0e1c6d919dd06fe35f916b0b1e324c67a8383141212542ae89fd1a0e134c0278f6e837b28045538c9307063132067c6990d1e0e8c0048bdf17b22fa47af8278818f102418586990d1e0e8c00486bf17c2326c6508c7f186e01bc0848383018e13fc07780950fa21f14065c4d3092a1f0a063cc3721ee3002060c0c1018e032c8a740cd867203ba065c2a900121a543478bdf17d22fbc5fb83d10c622ab47af83f90c2a17bc5f640c7a1ea002406380cb17b5031e2808009019a031c0658bf4819b00240658bee818f030406380cb833601c434c868f03060a941cd40c78b1e00245f483d1154d030e3a187250b1e00245ef8be9045a0f448be82be818300245f082a5193102fe1548be8810b163c66740238572004411681cf191a163c6494009810a405c0048023019e0212004c0850046002487380bf064240b481380c30046021419087af001202fc04b831300e6404c1fd83ff042e03bc2808393018230e40fc8cb8817f0214011800906260ffc1c990e70182415c89887e68047021400480c70136008c7f281db006612b407687808047031c04d80cd018202fc0658085004600246298c57037a315418783fb07fe0b24200837f006a071c25641bd819a008c62b8c53018e021405380c1017e032c0428009062e13ec1fd83ff0cba10041bf8663032d031e06380cd010a073405340c98f061c5a063c0cd018202fc0658085004600240338c5318ae031c04c8fef061e0b2416583fb07fe089c81b40c78046318406080bf0196021400487e718aa0c5c1fd83ff08020dfc0cb80c90cc61cf432e865b0efa13d427f85ed0ece318c15e8c5e8183021406380c10642033e24987ae8183031c04d80090182076c01984ad01da070a060c0c7019a02140118c5318ae0bcc06080a6818f02140638239202e06f2063c085037e002418983ff07260fec873822f0562025c80990b103ba0c843d7902d042e409c067831d018e030e86780c2818f031c0428023026a307c64b8c07066632d401e81890566120c86a431d98720bc461b42b1810a008c62a82f112ad08be04281bf00120c4c1fd807300ce0ac404b901303b642c4089821701de136418e80d10122024c117431d810a002418983ff070e0dfc03387090f0e1c7418e90e102ed0c76042800906260ffc1c3802306390c8680b8084856302140df800906260ffc1c3802318b106fe04286990d1e06fc11c8fe5037a422c345840d073d08e607c80850046255a0dfc085037e0bbc11c8fe50f0108e6042800905de0fec0118c5305e60c8462b41cd810a3f9418b8780837f02140df90d103873f943c08084837f03340118c5718c2314c0df84e509b61fdc63341bf8046) (ReplayFast.packedGroup 6 0x1547b7440980e63d1a1fcc00917ed0fbe0048bf487db00245f943d980122fc21e7c00917d90f360048bea870300245f1434580122f7a199c00917b10cbe0048bda865700245f44325862e430a190c7cf05750c76038819320110ae608f818180e2060215bc0f90dc10ace0ff818380e2060a158c10104390a9603881ff033605f213cc64105cd076e832874283af190426741bf804a00cc23940c3811e030a09ac6710a51046e101821c822301d423c40c3839e030c15f40d18d721622065cf8f0b6d030e7ca872881831d543b940bf8f121c8a011c1d7198a008c0eb8cbc8047008c0fe901303ca40b404981bb0d321a3c7f281d7073a04d435e80bf0836030c2128497092a030487384a9187a01a40fb80d10512310c6388c211812012407a80ca81a302fc0eb8caa8183008c0dd86990d1e3f940eb839d026a1af405f841b084a125c061809703fa076c089801d205a024c35f80c102222b040df84d309aa3d6c7bd808b0236061c61e81770e3e1e0c38580d104f203d460442799972156c65b41d7817e008c7f2800903ae2fbc66b8cb3188e0a4c14f8ac100d2323463b8383045209cc39e877d0e0207f48169013181e077413ac08d01ea0b4c02280a083af0aac0eb4231802e21ec39e41d780122fa4061c09303fa404c0f281dd205a3f940048be317b2312c5e98bd505ea01a40fb80430186028437d878b0e0e0acc0688bf109ca3d6c5fa40c380120b2c16783cd17c102fe00480bf051a0a3c5f340bf80463f9400486990d1e0e8c05f809703fa076c0188fdd205a06ec09a8fe501860aa40e340c3882a0a9406141bf837e1092088c1111879071e0048be68187109400486bf17be2fbc5ec8be10706125431880c317ee102426941bf892a030a088c3831909030e0888a10818301a40358c348047002401180c117b60a4c62c40c1804600240608023052e071c1e880c30046439c00481bf03ae08c41438be6846300245f186bf17ba0b9c15841d7801244c47af41bf80122f8c5f786bd0d7e2fdc0df8f5b0d0208c20e3c02321ce4112061c023051e030a0e1c1ff01dd030e004828d17cd03065f482931979008e0118c5900120aac5ed408b80aa3d5a011c0230012075a011c08f018200240f98ac10046030c1018f5b03862fbc6468cb319fa33e403584e101fa199406887050f121d2c13a81c7020e01bc0454275a0ee32ca0e1c02301821af435f80c31eb61a04101859b158207cc04786990d1e070c15c84e7056e09d41cd8279063a0f646428cc9092a01ac07e866505661c143c487751ee614642df85b5090213f4661431d863a29f41f58a1e863b199466442758182008c06182030386002413a8bdf00de041c0d9808b843642b40454275811e07cc0608ac10046030c7ad86bd0d7e1a040e182b909ce0adc13a82ab1eb6002434c868f17e2199418e810106420e8c5ec838307c2282a190c203033a088a18ec00917e21afc5e984d309660f8454c42b7856e32aa088c3e102210ae615c8cd083871af47ad8ac103e6023c200841b0386139c15b8275855600245ef904b17e201ac06886651fbd08c60048be117e20f4431887f8838710047ad820300122fdc65d8c951a060a7c26d80fd18fa09d41668ca9046216d2061c0090186070c01180c100120c743628bf50556333a0dfc009037d0c7656081f3011e002434c868f17ee3254685806f00d6163c13c842503660a7c1bf83a318fa07fc7bc822903ba09cc39e877d0e56072c089817e83871af406081c308350ae600482ab17ed0ade00482ab17c5070e01182ab03850ac6166894884eb32540358fe2846301ac04c80ed21d60b141658fda837b01ac13a408581321afc81282c480470024011808501872fbc1558cc48047008c18890a4810b1afc060802301320c4416282c904660bb40808027055e2b040f9808f046203bc27a850109fe423406181bd0556021413c41bd8622026416282cb00122f7c7af904b08e242ec7f040c3801206f45f14023804603ac074909c8047030456081f3011e008c6468ca100d608b41e880c300122fbc02780cf038f06cc66240cf820e031e037808a8187328465986bf05d2303c16780f512920ae43a1878b0e0e03442d48cfb1eb633e426989470a0e2512011c0c1018e3d6c0878321056e0ac4061806f009e008c13c81b30115008e02783d1021e3d6c56081f30b1e324c03580230f161cdc3a980cf07c63fa2067c06f021e3d6c0f983ef2112071a011c08f0e4a1d0c18e802281873d6c0608ac103e6023c0048bdf019e3d7c5fa806b045a09e4061819d0f161cdc3a9832520d21092192c07107a207cc047800908020fbc1bf817d0226073c39487830e8e0ae416682a117b90ac61e880c1158207cc04786bf05d20c9415882cf01ea25243d3894f0b1e125c64980d1045a43f2192c0091ebe109c5e942b787a2043c7ad80090d7e2f8c65c806f0b1e09e40d9829f05ce31bc4a482d1056e301a190c10f1eb62b040f9800917c2325c63f8ca700de01ac272858f04f206cc15b800917c206cc087808f180a03d406887050e0e1e243c586f90e4a087407a808f03ba072c14f800318860282117c70b01a106f61178cb8818f031c7e48c7f07a20c9464940c78182031c7e481bc8567136c84341bd80d62b040f981bd05660f4411683251a02136c19043258b1e)))) (q (q (ReplayFast.packedGroup 6 0x1e463e287c9188e1e7410a859d1f721e42623c1c1214e1f22622c3eb1559310e22485dc8f4b0f143d24c3f827e0db261cc34f186130de1a7836c986b025404b81ec986304e41b64c198492416a415c57918311ef6297856f0a7d1e963fa8c310f7a1e940e0882a8fab05041b647bd8faa0d5c04a809707721ef40f6813306d930c661a8c310f6a105404a8099012e30dc42082b51b320b4c71d4c37812a026404b8d971c6a0b3c71b4c3587721ef4619c24520b530c604a8099082a0b92617c33d05c917e62fc86a0984b0d5c6124c2d8b96177a614c6a90d85309e1168550984b07041eb4c238a52134a60fc35706d930761ef8406983700ac06e8184983314c429f4c1780b602da60ac6510d91304e15a83d4848308fc12086a0982301ac1148550981f024c27285ee981b0bfc0fd909e981708a41254c098776301e0ab837c980b040c16b80b69807081c0e94c01821a2ffe10180ee97fb3b9c2448efc97ef15342c14bf589fe109a5f9c053018d2fc622385e297df14c42ca4bed8b9617825f5c0610ed52fa60c4818f1c152f9e08781011b112f8e01d84b301452f862c7849a94f70b3c0508a7b20652f7e0f8811903911bc637886fc97bb434c050478581e600ec7e0852503ba1e1238fc04b0e3d2f6e04c830f01dd2f6607c807c97ab04b47e54bd384560b448194b018baa1abc3504ac781b6036432e41db85e20ca40ed9032958708140938184941313dc5044ac1840e0c3c1fa44bb8d5a0eac239409f813e12ea170c2e1020602da556c2b50c923ad2553c3eb0d952a66297856b0a7d2a262e485de94fb054c1bb4a3f84b20dd250fc15b07760dda418c6d10d8505be09081d282d305bc00e8168903f19243644597903e023c04985971061287604780930b2d28563688a11878e11ca504c43302211b3e2238fa888cb1b3c361445d88ba00842324a018982148a4fec69d092d27e62cf85be93670eec1be497d84c20de24b6c26106f9255e22a8496929f0d341b645978b3e165a4a6c5910eed251e36986c2927b057c23a45d38ba6174401b491982c20dea43dc1550951078e0a081e2904f1a9c361482584660b0a410c33d0835207604984e70bdd204604a91888ff3016c05a449988de126404041cd8406043c0e647f7809e02d2152c12705491fb6102812703a51fae0cd817e8fd3190426a47e7825a074a3f0c1f7070605da15dc0f905f208b415d47dd81ee011c25b80a48fb707fc208822285bf0b7c0f5821e8fa30804111460d841605fa303c6070c1a1a823b9c5d90d410b7e20a90cb03d6015c17082df0ee61a9c3df4437886e10d435047cf81220bec80c47cda00206f23e1c383022a0cdc80381768f7f106436147b38452448c80082728f4f0d741ba478b8076122425b807f0f13434c0514787833a086a38bc2f9045a0244035909f1ed61c5a0e1c07103851e1625780a28f0717242f0478181e600ec03e477d85fa427a3bdc6390d851dd61e881f303911d7e107875e8ee7059c0b7812306e90c96105807106491dc60bf876d80663e323b5c6e308c51d96280871c8ec313f4088475f862e3dda3abc4fd084d1d5605081430c221bf23a9c42b0e8f13f47c647258e4a050a3a2c4f10e591d0e25b80a28e7b06740c147398e6a040429447358cf619dc361473386a20f52398c0d901ae0fea397c2e30d851cb62158f8c8e5300d423047258e361c42391c5ef22011c7e29d81448e3b0c5c32f471784e60dfc1fa42bb859e00ec15d47158416060a386c23704d51c2e37280808e1304040c3804f018d1c1e20f846e8e0b17a423146fb88020fd2378c6e500f91bae08284c9016d1ba6215846285770aec3a2807c86430244166822b06411b9e087821c8dc710c421786a08dc3016417184cd016d1b7e03e90030a9d1b761a7836a8db70bcc35dc0f5008a0b4c35d46d9821e14921d0c11f02fd0ac60f582b087330e6434983a08daf09dc847846e8017024c005432185e20c8235dc08d20cd1a5603589f8880701ac201468b80ea3e1a0cbc2f3032d19d603690528ce70244857465581f64642329c08d21a9193e26e90a08c6702347b1462f85f22532040c067010101f6033807c8107019c041407f80ce01fa0e4c08f039109ce0358272814b023405242bb81220aea0e5c08f0395073e04781ce88df01b423740a1811a028224ec093093909de035827682ef01a40bb449b8126126a24fc093093d028e04680a2857f024415f44a1812612822aac7870aa918b63c387308c231e1c38a45ef8f12450a2a8c7890aa117ae3c4876a8b6b1d543c245ab8eaa1dea2d4c7550ebd166e3be87328aa71e2c2a945918f161d5a2c6c78b0e5d005e37380168aaf1b8c00b45558dbe005a2a9c6db002d154636b8016866f01ac19b454f823201a4817450781323e82256c0751ea502ee04a80ba816f025405b43798d520de21bdc6a906f5129e04d84a68957026c255428380e60a0a164c09905910b0e04c82c2858b026416242c181320b02163c099058d12a6353855082fb01c40be418580e2061205ac095016902ce04a80b28173025405c417f80e205fa24bc6a50bd5124e353855688f31a9c2a944778d4e153a23ac6a70aa90dde354837686fb1aa41be43758d520dd2239c6a30d7504be04b812e83a7025c0e941d9812e0762238c07508e9109e03a8476884b) (q (ReplayFast.packedGroup 6 0x6f2655c02900321a9c35284629077153441d854d19a106a607180d500ea06a410e822303ba07ac20086db1b8132a603a80731d2e32f474a4ca39ce6123473841cb839632261378832990f34742408d1a9077009400c8c2902d520d617f903a905f251c111482d928e1ff20e5c1cb102f15c42de47fd81c603543fe47979dde1c1623f8ee48a1300a400c8704839709bc03a806f0f821e5c6a4848d19aa3bc40e58dd90a9a16020e5c79700ea1f040378d49091a3bc466a80711c2201cc74085090a1a1454289826f01c6062401e8115102e1bb437786f50e3641247ff87510fc23b5c4168dad105e072c0ee81450a721602417c07100ea38440398e8101aa019400c8ebf05e60cb416580b70166130c77680930bde07c40f38e40905b01bc03a8d49007a038c01380a30c660774165850703963a8c1678ebe902f01bc03a8d49007a01c4708818900f9202e37880a28f2f202c3cb81b7091a32b23cbc797101612343e0826f00ea01c42c48e2b1bd2204e0c487988f2f039c071880b091a204c0d88796902b189423048139016123413780e701c616243cbc5b70f2d20362f386c290171f040378075195e35aa404c6410162135a402c22918f920060d8854d0b151f06241848104de039c071806f0b6e1f023fec1b704451f066b88d510f6f06dc2c4479f836216222a8c2490bc509be07180d5194632ac13786b90aa21e7c2bf82228f3f01d4037802900321e7c6a48c8719a91e7e03780290032120c23d87fc8f2733546a44499802a001424c426f878a1eb46558ca304de15fc3c9426f8c4e09ba3cac3dd21bd09be3108cab0ad209bc402883519022052137c795101609bc09987950f3e18a440b479f995615a42a04795994632ac13781330ad21e544018813105a1506223852f0a811e56099851315322002137c26f195615a46518029003215443e584630c32188c3cf85130f2a205a3cfc075105e11ac6ec4795990220ea2a8ccab0ad216fc401446d89123882137c621195200f43ca880d00e2085465180fb0f5a01d40328caf1de6385c24181150f1e200403f879f10121bb423681410aa21edc1378c890f811c4e389837c901b039c07180730b6e3a223cac7ad19461e4e31487950f251ff66438d468f9701d43e58483091237923e5c07500de346423d8d168f5b01c465586b900e61eb41cc87c787ba1b2a3d6ccab0d72328c66287c70f5a120c244807500e2384477081890a9a37623d6c7c7001232ac66286b90da2328c35188030f8205d431388050d861f2c3d687fd0a22202e314880c8f5b1edc0388c950c8237cc12487ac8f97202c0b087ca9017061c3e9c0e301aa08723e5c0e500e2009c1be82590fae1eb4161880b056a380a3e3c7c719ae1f023e3ccab0d72328c03a806f0f8e144c66b87d30c3a1f2c2358d4899af05d465586b900e201bc69247c78f8e01c403781751a49335624184891dc1334601480190bce118a662ccab196f061c2c14cb58c7e1b0a659c13f0a8932ae6598ca3195632b6657879780ea01bc6b884831e691e563ca85130f2d32ae65580e301aa1e4c64e8cac995732cc1e48caa84e3448c37682710bdd32ce6518cbb00e201bc1e48caf037232dc65984730da208940aa8cb5091a2002659c0e701ca1aac314865f196a32cc246880d0c962022644c6ad0756322265ec07500e601bc240848d1a7932de2b5856d1005328e65183c9196e038c06a8222997732ec2b98575100532ee3ca85710f2532e62c8844a996f0f146514cb580ea01c40378d711a5e15746b54ca380de32bc6514cb380ea01c47a08f390aba38ca658c64b0d8d32be07380e30b6d32b607380e300e232a4655818d0b6e385a655c0e701c616dc7814ca981ce038c03785b71aa1329e0c48e1299470fbc35180e701aa3bfc29484650f3b039c06a879c994303540738c9f8e6a14a264ec3c50445326e6a88e170312377a64bc3e30d95325600c80270c7a19041354c93828a323e83f807c991b18fc1328c8b93fa0dd2644c07300e20d741cf4c878c4e118a640c52f1f7931fe07380d5026931f617986948ceb19d40de42438d361a7c1214c7b845231e618081bc98ef145c385c70b0ef131d602780ff018d31ce7c1811098df13fc0884c6d8626469253dc0db01b2198237fc4c30ce710b425341cb821a104411041c9822e077c0e5400387a20b3c33981c90006004453d46738e56410c3a486ff0ce6001405041cf8b1e073a53dc2f114f531ae08081e7016531a621d86a08327064c0bf4c67825606122cac1c10b29319635683b508e5318e2238c618b96177262fc3a91f75317622285dc98b708045ed45938b261a0c31a4c598b92177262bc36102a20dea2c9c59f0b2531561f1840698a7016c05d4c518836313e18d8668985f3bac6a9847f1de91fbe69c8e7f08fe3a023f2c791185e091412e87e5185a1fba617c791012a026461747e38fc61e423f8c095013218fc13282ea8fc7025404c833d0fb3096417247cd84b20df23d2c6d10afe11ca3c8c7910f4a1fd23d4c7cd01011e963c887a50c521ea43f887e301c2034c3ec85290a26025404c8db11d4a0b3c1688ec1053a3982626c13b0f79312e1ab8c4987d6304a623c2d31b411f2628786668f231f243c887a501c2037c06e83ff0b6e0fac76e47c98b4e168440d47c58a26199a3cec6770a51) (ReplayFast.packedGroup 6 0x108c6088cf91cc23a9428485e90a7211840a2814703ba0da467d8c9509a50b6e66881b0856f3c1c77d86311d51086e0e38ca0836301ec23f80731cfe120c77286f50ea21bb481480e701ca035403a806f004e14a463f86630cfe30bc75e85f305ee0cb43bf82cb05863a8203dc0e701aa01d403783cf036201ec660821b19aa327c777421b836201ec03a81a9007a01c4708818908da3bbc07d811500e63a040378065004e32bc77981f909be18b410d8ebf05e60adc37685ef012202347518dad055a0b6c283421b80f606c40d4807100ea38440c48115007a086c2368eef01f632bc77981f909be18b407180d5082208840ee867b0a72324a33dc0290032118c31385808c5b01c403a8e1100e63a0403283991dae0bfc1c1878d20b911b603a806f079e039c07180d50a1614a463f8dad0cc619fc77a80f300fa3afc17b86ef0dea41243a8833108021e1210dc1b100ea01ec660806f079e3284674407b836206a407380d500ea01c40148019054e11b403d821b17d23b3c2468ecd102a01d403783cf0a16369c079803d095e18b4377807c8c5b03cc03a80711c0e01cc73d803d004a412405182a103ba077c72b8e3d19fa1ecc60183831d91086e03d846d195606a40d8803d00ea01bc1e78029003203e43168189022a19ec2858ca905e60adc37686ef0dea40a47ff858d0ea20a846518229037a17b437f84cd0436118c2ed824d0d86105c35b86250ff5086e37f80e301aa006429c8455028a077405982cb06520cb4200866304360f2431546ff81aa00a400c80b508be077467f467b8c5a062407c803d00ea1bfc65482b70dda1bbc38d90490b1a0a84651867b1b7e12346e0467b845200a400c867b05a612bc12685db08c11bfe07380d50052006440a84bd095e062407c8cab007a01d403783cf00fa1bb4377871b20920a8466b82f30cf61bfc39a8f608cf701d401380a5197e0b2c167867b0a0e394a37fc07500ca370c6de81f9181d18b607c803d00ea01bc1e780711c5612340c78e2900fa1bbc37a90490ea2142c6c8862d095e029416982a11be918b6038807500e637f417980e701aa00a400c852708c2198c2f4832d05a637d2285ccab01ce1ce203dc46d195606a40d882a700ea01bc1e78071036e20b435c82a10f32062403d8e291c0e37d46818e1b0c5a36443e9850b03ce045c6f8462d80e201d403981891bfa06dc01e80d500ca023416983cb03ba04e408d8c0b1c5a18b426f8c0c87970b4c11482f30d76204c20086fd0c5a3dac605827306d20dfc1e5450b80e201d40398dfd05e601bc1e78cab105a38a40db80d500ca00643e981e70dfe37c43959043011e07cc3a8822f0a16136c1968e270596130c05b46ff80e201d40398dfd05e6039c0728065004e07740f38df1011e07cc3ba8e050dfe0b0c71382cb09b63f8c20087fc9a07103c3fe4d01899a1182409c2d301411e6635c81b70f3105de0fc81768cf701d40388df51cd204543f0446d836201d40d4867b1a021ae40db881308d93386191840a88db01d4038846d1c5119ee03a8ce101ce03543ce85290cf6340a416c0e701aa1e74416852899c31a9c7bf8ce09a0701d403783cf0d853406680848d09163caa680cf2d09123cc267fc539028933f603a802505e60bfc6018ec899f7035400c82db016533e6048822d0aa532ee02181df02893276308872699131904059483b8d3611d20d8c06f00ea35240d880711a521e7c0db8d688f3f156c0e5c571191106c6037807501c6035465d8d69193a16220d4c1a90f6e039c06a81cb0a5206c403781c717ca1cd20e5c1b1107601d403781cb1a92351c23d8d4c839720ec0d8879f039606a23e5c07100de349c23d8d2a8f3f01bc3e58d1a83631e7c0d487b70362002403a8cc119411e7e3cf8489036206a403a8eef0396379a65fc2d301491e7e0d4883b036201d47708de503971ae43cf41b18362061c241847f107606a4068800900ea1e5c65f8ca0836311fc0e5883b035215840388e0f1b921ae40d8879899eb0dfc201483b907606a43dbc6b90f6d33ce114827299e30ad47a44cef8c9617d2676c64b19b30f8c364483b9076334603781c71956328241dc1a900ea01bc41d854d1a2a37642418dda907701bc0e381a919a220ec6ed4cd199a201bc0e381a9090620ec68a4cd180de071c0d480751bb220ee0d5883b0d6a162a643c47f1dcd06a60e5807100de33b466c8c870352334467a855919a301d4037807119de35a20d4ccd100ea01c467881a9091a156c71441a980ea32a476782a10352328a678c071090a120c2b08e2e99b333c467c800901ce035403a852919f63364679873499b333ec07380d50a52002423f8cd90e6933ee65d8571079220ca67cccf1039601d40388cf9090a156c7084cf980ea01c467bcef10ac23852678c1cb00ea01c40378cf11ad233d62b08d2c99e3072c03a807100de1564677c55b1a51321e03a8c8719de37a42468de699df12142418dec990f01d40378c871a3133b61538cd101ce03548184cd180ea3344674cce9090a33ae2418efc99d33bc4673c48d1ddd3386679848b19c13396116869499bb09241b84cd9995633a2421c2f90efd205640a85268ff7210c19187fa99af03e403a80731c9e367c01f82d30de218ca668c07500de35246a784811a9933162c6874c997b18ec3614cad9ed6))) (q (ReplayFast.packedGroup 6 0x38860f68101016d382e00f803508bd382622884969c0f29642bb8a2e9c0b2e3460a8b889bff27144f4857713a531f62f98c7c9847025404d80d301c2308a6fecdfd1bfd03466ff856b01a222ba6ffcdff16f538062d38f349bff15b459a4dfd8ad615c45914df982fe0e626fbc5cf0c8e18da6fac5710ae621726f8c589092537a606980dd0445379e0f681010445325664a84d49bcb162423b4ddf892a164a6e4c5a1102d370e28988169b7f14443334dbd8c921b1a66bc49519ad369e32486669b43192c3334d9f859a19a26ccc6491a0d365e2d386c69a5315fc6944d95864619a26c9c249151136462888d3d8b4216f2697c46b19dd12ae21684aa9a57192c6834d2982aa124a693c50d013d348e5278ce91301175e35785d70d41348628685bc9a3f10fc23a4d1d888a318268dc133186d078609c81e08b871abc2e14d1780c2017423a4d0f8892111c5894d0b8ca21b1a298c5310aee14fa684c1010165341e2d086c6905b173c328882c9a070d2420d4d0187c6437a5ecc52f0b422f6267fc6af073d142e1a4850a99fb18a44fa478384921e0a67dc059017533e61248c2c99d3092436e4c69887231a266bc5cf0ca218d2668c05901693306122831b05cd32fe0a087ca997710ec2ec47cb8f96150a657c50d0b8932ae2b58ca6995314bc224853c994f16842df48d391a615d45a34ca38c2a18aa650c4ef0a51327e2d386ca98f31ad43614c7798ee31e264ad1a109de135a649c0db01d6088263fc0eb07f931e65d589f9177931de5a38571177924f622b893c98db0eb41cc4c5f8032203a620c03100660b2407691a098770c3c103c20707f50f6e0dd83da982300cc010816a973719445cd466b8a0a19aa606c5a7154d302e2b4853e9807050409e40658b9201925f2cbe517152ff6087852897d32ec45f88b7697cb192c5c24b418c9219445a04bb78c9219445db4bdd8c9219445c34bd98a7a158c23d85bc97af01842314b638b3e1b2a525c0fd0e4525b65fe8d4e88cb1a8c232494d8da60d0c150841a81cb147c27d850a804f009c07282c890631a8c418483381d2088a417c3dd0e6520b623585f4902b0cf417648138cb62d12406c3e121bd200e0a08c3688b3116413384968ffb1a141b647fb924e05045c747f78c961b223f5c01910051f6e2238bec8fa7144c2e247cf8282151219fc33f05d91f2e343836c8f8703ec63b400385ea000a3e0c1f30f9d1ef62228c588f6707fc3f547ad83ee1f0a0cbc0f9032d1e9608687da8f3f045c65d479d808a32fa2c9c6490b25073e0fa81ce8e8703dc3a1478b81ee1e2a329c03b0ca5142626d850884130824810419383fe064a1e3c3c70f491e661058c6c8f2f0ee44b6463381e618ca3c6c15318bd0b0618682c08f0b0164135477f8c3e0442395c5f309311bfe047809107b51a26280831101dd1a0609f87bc8cfb11dc34884728ceb1a7c1cf4499893219d233dca890bbe172c5b1465b8c96192459f44178076105a32cc22905fe09ca316c0ff0fed170e35086e30bae00da285c6d30d01142621084b1093511b62ff8c6e882f03cc5ee807c882b09041644333807a2f62112c20b07f9072e32c80ed0cb506a602d80b281cf137420f8487096e011c07b856f0ae6112c4a6851681a315bc2b98b7a80f701540634065869e1a22014c5f318f1006607380d500e601c403781a900f601940688333003200a4242803d08fe120c7008e251c5e142c1538d951c1603cc2928c7f095e38c42f982a11bf232fc5258c7a805301c40378d2d0ab2072a00cc07100de0344199806500f6038c06a8073005200642368bd71a4206dc41684170ffa08741128401082a077469182a11a3e1b0c36d85e71a02343a236c07100de0ccc07380d50052006423f850908da14941128461082e2032236c47f0a1201c4037833301ce035464f847f0b861424038806f06660894266846c8b8711fc284807100de0ccc07380d5193e120c03880e301aa01cc6ff8d93036e0a843fe821d054e37dc20081dd0db63822284c07119563102112c0710f9611fc2418e228437079c05a40d1844a086c068806488db1b0c20bc4170ff90b6e1bf8ac0844b086c0db8064843701ec2b0807b044a086c24284830b850896419856104dd086e3cf806f01c6039c10d85b71ae1086e2b0807a836315846b84065835201bc03281b1043606240c58d4e843706c403d807100de34942428e14836306a4032818700de071c03d80710436349461d84830362329a10dc065030e01ec07180d50ac2088c3d685888363039c07180d50f3a20bc294406580f601c403780651a4a1584032806f00f606c43e08d4c836301bc0328be50435019603280f901e601ec241847f00de071c0d88ec11d7a142c6d241b181ce0354818807b090601bc0e38cc7036219e433e86c2836301d403d84830f2e01940798db1035201c4709811500e63a14663803d00de071c07280d5053a398411481b1099a1efc1a580b1044906c606a80290032118405b86ff0bb60b2c38c859b049901960d4803d00fa1bbc0d882db00ca06a403d848300e2384c08a8fff209200f40718029004a0064284845f0dfe14e46d8814519760774236450981c6009425784c31b62028c0ee81df08db074c7214065835201ec24180711c2604540398e850dde3ffc376803d00ca00a400c8ef70126) (q (ReplayFast.packedGroup 6 0x281a499c933126a0fac4a14a17942e0fac53a48ff95ca23fc0a089b69bd744546f584b51b11445625b84b11b0d41fe17a906a8e1703ec385907ea22307fc0bf510f822a411217dc09105f541fe258907ea21b03ec246851d212e01fa54bca970a31442e222809e94070f841f18a02a213042c81d49fb87c627ea883c01f220b00d4231510382c230d2880c15318690e8e31e845507450bee17d90449b9b0b441678dcc9bab06246ea50ff81be03741fd50fd8c7a308a87dc2b5188d43de01a803306cd43d612c8fd688cb18ec2324c9185d60bb4013c0271921040e175810301690d5612c82e6826f0d5409b836ca1e7434c31950ef820e2fca876d127066143ae148841aa1d30bcc0de50e589921fe2870c2830559410607d9040a1bb12cc3e150db922e05045bd48e7921204fc47350d782fa00c414150d587d61b22867c1fd085143261dc8d02a18f0f14410500387360e7c105900302fd1ca600f8728a18b03e489150b1820e0872818c45508ed404628090308b873fac2e14cc58d4a1b0c266863f182d0d4e1a9836c845703e4178822b007e0b341948cc504952a0e858912281ff013c07f4a81a02210b401145cd80be11da220c2d3002a001c39b90490b1a1e7412685cd0882177253cc3a70f4d286e53c83eb14351cae275872a892b0ad4540849515051a1e07980808acf13c42134385870a1a1c2b350c380760282860c12302c942fe0c3817ea1770b3c1788328a17317a483d50b38482141a858d127065142be17f85eea157108c271846ea15300ec03f50a3803a428a852c20d0305076e11582cd03b5428e0198460a14300d401983670dc5427604882f1059a3f8a84dc2f10661426674083831dad424e2d48702a123041c0ff8222a11f07fc6f35023824e408a846c1070445422e2168e24a1130f0c19e841b0d820b9a843cc750559421631d82e6a1070f0c681508182b60df283fc4db0a3141ee030826a82933fc401b814906ed2c063548b00a0ef189c321504ba096207a47ed07711f941e63258c510fed412e1ee904aa0ef41e448a89170c42244c3258c4f20ed41e6314891698a30f746285077922e18841e286d11226106c1ee86290fee245283ac3a51f7541ce1d287a6a0a3172c82885dea0e301846d1506f8b1e38e22d6c0fd0b5941b6210804d0aad40561009014a0d7019c8ae50698c0a16ca209c4130d85419e74383831db541961ab8384a0c303e4040505f87660e6282ec1c1214d317e297856284df1fac62f85a104dd415e1228a88a0ab3a04829c5611d1141467388245055e0b9a827c0b505d9412e18d841a907718fc41d8496846308a411886588fd302c43f444598c8211624abc63d12ad1e7607a879c8327047c0c943cb81e60f2a138c06b04e14116034905ca0831224020807e9f67014c7d9503f8b0e332a81dc051018d40de0c2903586c20dda819c13b0a7d40c61858c00a05f37746a781891c2940b607480eb0cb91b6e7618e631b661b6c74343a3812a026c26a439d873a0a1c1d14c5782f20e7a07fc0ff016d000e07a80028c1f183c350445b88b6315a815c5371f9540760fe8fca9fd3017c0b54e9f86ca3f2a74ec2691fd12c061ae8b009cb3114c29a84749ca308043988222988f3a746238e509cab3a9c76182cf1b6536a676a8ee90d8a3baa6d1c09b2039366e6cd8e9f1b520b4472c4d9b9b360b341698da29b37366c1678e5492670f8c1f0893287af0f841eb502582a6088a71bc0d71c6d408e102817e8e87011c3a1502184660b1a80ec42d006d406e1a182eca0330c3c1645011a342008a306c39f0c1a0e6a807c5a70b422e62769c3170cc107460e881ff02613aee1f084069d3735c475d8ed3032e3a6a806cf030d8a3c127f4cf511fe240327e0cfc11fd140360a6837693f70f844fd50098b422aea803cae507c22a92801c39f200304ac3504ffb9d86398c1668ea693eb26bc15a89f49fef053401b4ff186be0d8401b4c5788a6315a7f5c3631fd51bae02d86ea9fdb25a44c5857712ed3fae1b2803698af058462b4fe994fe0fac5104b6b8b422daa62bcc5706f60d7c01b4fe7959219445624fe59e021b1476c4fdf82c20df27eecf4b006e053c2544fdb9a9e105c6d94fd782a60df2703ce0714852dae2d38b6a9fab16842d388b09c9f15ac7274fd396f215b45994fcd94e20fac5094fc187c60f8450641258d5a3ef2091c123024a1a8271dc0db1c753ef61b2839a9f430f843fb4f878a1a110c2bb8f2e8adf15bc7c34f99848a3e5e21f85e29f2b1a7c23b456f8ade15b444a4f87915615d458f4f8385a6105a7bfc42b08e13de67ab83749ebf11247af477799c61dda7bbc62116dd3d8e3108a489ebf111c58b45d78bae00da7aec44f08e9340e3698d029eaf094412f80369ea718e426b4f4f8bd61be27a4c25f06f52c56224844716293d1e224844716193d061f18a449d930f1c3488ec89e7316742b14efb8ad632a276ec59d1f713b3609f83709d93055475ec57f09513a8606c88329d2f18e42324e95876e11ca73dc24906d70dac34285de9ce3172c31b4e69827e30da72bc6e308c1394e32186c29c9f15c42b9888c9c7b15b42b788909c7703ac1114e3781d6149271ac12b030138ce27c87629c6314442868b209c5b3884715c05b03d938a63248cd89c4f192c3344e2589f2129a711c5111b4d) (ReplayFast.packedGroup 6 0x30603980ed024e35d40fa8f911b1901ce095812900662fec5fc80c100e61a2c6c241a1895a3622061cd870bda2822039c0c31b1e00ac0128135018203bc0398d79051a03c42fe8be722361cac68640c3818206846c0812b02522fec5fc85f91da503060398d790c12139c6bd822d09b206846c0806b024e35d4047828d022604d41178d8509fa13dc27f8d8d1b0e363c0fa858f0c621d0438780c30e2e3fd4060833709421e5c60f89da845f0c946c480731af218242738d7b045a136403581271aea023c146811308de363c28084fb1b1a361c0fa822f0d2a410c2f881cf07a6157a237c22d09b2049c6ba828d003a00a42f9873f19ca1da40fa846f1b1a108c27c8d86864b18242738d7b09b2036c0d08d8100e635e40938d75051a00ac278832509e636146c78d8d0be607d467246098bfa343407c912e88df136406d846f0c9e12046868767018d128626c8033003a128424f8421095e11846c144e780620b220d0c1271aea044c01881a10c16410c273850109f6184c6c644e7834218240938d7500e635e4095812900622fec5fc8a750bda181c6c284e719eb07cc146803319ca31be2718a83a342361a53ac6610341184e6c381cf07a2139a307cc6f1b09182e0d08609024e35d40f980731af201ac047812b02520a345fd8bf9045e182c26e84db1b0a361c3038a088c1706840938d7503e6023c14680731af201ac304822f0056009409a84d917ce03ba304c025005604d4078915101de13d46c441a1804a00ac09a8d8f034203c48a880ef1b1213cc8a044e7859235ea0d0cd8f0c12450427380330ec236146bf80731af217cc03581271aea023c14681f3213e1b9484a860b214a061c0d08a75229a3432305c0731af217cc0938d75011e0a340f98cf489cf13ac2738a828c1317b46c781271aea07cc0398d79051a00c41648d7b19ca00cc149c4e109d636242568d8480e701cc1494601852e183c6864293825604a40188bfb17f20a0c1498d85070f182c30986a085272fe45fd812b025200c414186091b1e049c6ba828d0c020a4c6869131070e07d46c684f31b12183e1489116870f2fe45fd8609052634346c784eb00da023c1c3860e8c0344ec0158025026a03bc0788bf917f604ac0948031050618246c784eb00da049c6ba808f051a0e1c300860f9b16411a300c02b004a04d407781f51b1a2f9c6009116870f04d40c38182851b0bbc3078d8f00624054146860105050a3680a828d1afa0bd41c3460fa2724052304c6090c1d40566bc82f31afa0bfc6c082ef2029129625784a4a2a707e40fa8d731aea049c8a7c135181f303c0bf514389c20c0c84f483f833e413209ad145107e04d46c491431b0a03ac2449136907f04d46c4883f09be080c6c6483f826a36248a8914f1aca35e40f785fd03fa08046868d751b02023c17f883ea2a303ec8a2514f8bda450c6c280eb084d453603f800708dd450e8a18203229715846c6514383fe35ca09ac0eb01ae450c09a8d8ea29303e48a251478e5a36121c3c3871b0145162fe8d0ca287080c1008d8d0d8a36028a0c6c51b1944fe21a8474a27b13ac2738d851f3a361a89dc2931a1944c607c9130a2730bdc898428d851a35fa89bc72d1b0544d607d906aa267082c0c24d8b807e3dba0dbc55d036e362a898c2911af90a4e1498d7ea25f35f4894c2a71afd292e3328a4aa00304a48004a839b0e28246c246fb82fa35ca166c2f1059a1bec54150d78ac244a283fc66506593dbe6bf82871aed08961128d76834b06946c54c0f833a35fa0d2c1a51afd286e5f384dd09b613846c28d871b1e17fc50442a584520bcc07e850109f636341528d868ecf068c6c542a581261374036911b1ede1d9c84a8ff5213e09cc0fc81f506fe35cc1528d74801f446c0368d7d01fa00fc04086ed2052003c6bc82f304521c8c1398d8f06fe140427d8d8d1b0e303c0fc81f5143635ca007d11b1afa03f401f80810dee16ac376901f09b2003c2f691171b1e140427d8d8d1b0e024c2b085591ae6362c0cf90d720460e4c6ba8d8103e641fa007c4d901fa0af46c384fb1b1e1994007851ca257041c5f38d0d223600fc88f5129830a35ca893c01104e53dbe21184e308de3dbc6c785f3052e35e27b7cf6f224635cc890c1ff2241448e2b08f751b1944860cd817f003a033a7b7c0eb0a0236342ac85611b1635cc0da817f003a3dba88fc0fb0101446e241848108f634346c584251b050e2e166832c80e70e2c6bf400f8906193c15e800f1b0e168c0398d8c870f0e1c6bf4fe19f3a3612672c09119c93e065608d748f533d646c6473d8e460a7a00ac5f309d642547b5846f002a00a2391c0fd0602120c395422785e601ac34a8fe1044e08b416585071af50a7e6868225853e35fa000c001001a1ea2039c4f9013601cc0f784dd0e4611bc84a87790b5a12bc7128209006635d40f981f11b0235cc189839301de089410c817c8e4710747c044b98e7a35fa007c00f05ee199407e84dd00da1c8c211841f097144661438d7ea22f35f417b80fd09061cac88acd791acb0a546bf4a77830635fc53ac1a1034a34342428d8a8e7b07bc39e4a1b958635d250cc0291b0917f61558d7e8bf317f42fc4a07940e35942418f2e940f11ec23f8d6c86ab18ec1a083549287250c50c83eb14ed250e1f183e1140924d650d83e307c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35e417985fd1a1a005409a818506fe03043769029066e09cc13b8d7b000a17b404c8a090b6603bc6c38d83062208ec6c740c1804a36240078d850bfa34340df9136800300946c482a5001e36148978d651af20bcc2fe8d0d229203046c18041091241ac0008093018503060078d850856003c6c28f8d004a3624152800f1b0a44bc6b28d79229213fc27b8d8f1b0e199404984710bda03041138d80837f0104244911e804b06dc0078d8503f60c1c6c38d8f001e3614278813500ea076c0df8bdb1af618c46b28d79045a0a9489782f3002a210c39b873f1046338c2da82bf0cae198c29384af093e071401241db860e361c049800f1b0a13c41528075225e35946bc82f3229204d41868ce50182076a186c00f1b0a07ee2f6856681830a948978d651af20bcc2fe8d0d2292019c00a81350d2a100c002837f0706411c0608d72837f3604278813503f606fa183c00f1fc10a9689e8d8f001e361414fc5ff17e90a6600a914e801f005409a8c0f001d05ce1bf8015026a061c0b986fa839b067c0bf400f9ae6003c6c481350ac21ea2007c467225e35946bc82f30bfa34348a481350e46003c24184dd1b1e12642f681cd1af6026418880ef00e235cc14c878f00ce17bc84f906b0dda3dac002912502ea09ca14cc1f7053236020e6cd651af217f4686912f05e613748a48483093217b43918d8f08ce003c0e68ed31b010a665fd8bf903f236343b282938cde3eb20e6cd651af208b404884dd0bfa3434241912f05e645240338015026a0a4c2f7909f0dda3dac8928273030e0e0c0e642938bfa3434241912f1aca35e41799149002a04d40fb8d73052609cc81486ed217e4492149c1f71ae60dfc25c428d85960cb213fc483223d08ee28284891bd61c2c210911f0c8e1bb42f5849c845f08a401f911f049a166c37a40c1830e05f2040c4dd08f61c1a007cd851af202046bb800f1b1e1c8c8a2408185e601b48a884d9002a04d439e8d8f09f614046c38d8d0126446c06087410bde3fd437690d706fe020414f40c183f203046b9400f863603b409a82a5001e3432112c23b07220a0a0e6c17f1ae506de0878671034b13d429441a1885611b2060c015026a15640d2817e804b3f2c6ba40158182361400a84e909ba36347ad8d88802b0a646c68135002a3edc18340158182361400a8d7304fe35e414c8d8d004a00ac0d081f71b0217f41178d0d1b1e08940e68d890e4635f460084111c7606dc6bf422581da3dd20d0c27f1af203046c282931b020684184830f062e35f46bd8d8f012208b463e41a1861a00546b9822502ea0dfc1498d8101823614034828d213e1b9418a827f1af206846ba80151ae601a4146803119ca1a546bd82290a0e2b046bb82d5059610047f18d7c862b11ac8929144844b0a646c68225045e363a149c0c11b0a00546b9827f1af201a41468383044a363c149909f0dca3dac18a846b0cb2020414f8d76862b0a3413f84031af10896112827f1af203046c2828d0be6100c186c2991b1a009401581350126361c27c85b101dd09fe14c8d8d04fe03b409a85b884ff0c340608d8504fe18046c7430d85323634012802b039a3622183c025005604d4078915101de13cc6c442938066024c1498d86853300546b980c10ac23612149c4fb234106860d08d8f04ff00546b980c11b0a15846c6822f8a023dd20d0c1a1044b03b40608d85002a448c6b941bf8b7236320d0c1a1018236142758d651af200546b981f1011e01a414687411fea06fc1178d7d044a00a4686800502ea411a117c0151ae635946bc8d7f0182361427581f1051a023c03487411fea17cc14c8c7b1aed06fe0608d8509d600546b981f1051a023c6b28d790be6100a0d0c0c11b0a00546b98025005604d4078915101de3624279914a818306fc06086051af1030600a8d73006603040fc87471b19030600a8d7301820e0c6c0828d037e17b4117827f06fe04d46bf81a11afa10341fe41a1806611b41469149045e06fc2f68ce51af600546b980c1070636041bf81a1044e0a4c04784011f0106866c780330cca0682149d149044e0cc40068cad0e9d09fe184830f1afa35ec8a48ce4845f00cc26c8f8c83b736045ed8d7a837f00cc23840c1806611c43b684fd1b1a00546b984d903f213c46c49151051a13dc6c3809300d21d047fa85ed0c0a09dc6bc4081818202020ced061018300141394073870609ca00ac033002a363c0df860f1afe067403980151b1e0c546bc80c1062235ec19b837f026a060a060c073002a363c18a8d7900d6049c6ba830b1afa452406080ed011e0a340198f6b18de427a0dfc073002a363c18a8d79062235ec1858d7d22920c5c6c080ed024e35d4095812917f62fe42f6860719ea361200ac073002a35f418283071af635e40ed8737037e17b442141bf83b61cdc03980151afa0c1c6bc83051af608b450c807301da06fa0edc1271aea01cc00a8d7d061236041828d7b07a20c1c6bc822d01da0a340198823057e18c4541401583b6361400a8d7900e603b4019827f0221076e00a8d790bfa343403381271aea01cc1898d81061a35ec1e8914901b2044c09a84eb0f8207740ed84010f0e35fa0edd14903b63dba112d1490be62014112401580660a4c8a480c100d6049c6ba808f051a427c03980ed006604d47c68d850be60054201837f14ed) (ReplayFast.packedGroup 6 0x36c27e8075047e158c2b4861b0a56119c0a5452b8afe2eac5958ba10c3e2eb428987970a563cec79f86311d711e5e68e8b5a8ac715fc5de85630f1f186c5da45638afe2cd434f85cb0bba317421f8b5d0f1e11d203ac0750afe158a3bdc6a70ef5158e2b484670a66403c2b141598b4e158a0a5c5331e7101d62bf8b2b0afe2e647ce8f8d09fa01d42bf84ad08da03840a5879701da1a7c5d5879f02b20c345ad850d1e7618c41648eb882b32eac07680e11fd605641648ab1149e0fac78e86311d651e7e070869f1e7e14345ad830d1fd605645588a4f07d63ca23cbc57f201d1e4e289850f16ad170e5c8844516ad056607580ed01c23fac1ff414b8296056401b452b8d3e14ac3c78475087e16845c88c61172905e60bc85c28f1f15340ac815509a2322426747878ada2f623b7c0f521751db610182228b5b13842d6400383e6000a36bc6d10dad1da60d7903a8ecf07fc41f41cd83fe07323b2c3bf21e91d7e07990a88e7f0d0c842468780761a1a39bc19b2121165e31d901a87a307ac1e8412183ca0482082c10521c901be0378fb281cb18e40724553885644fa15ec5a116490a3608087f88393072464e879e8437040410d41ad835a442213fd0631ed6449c3f04045859e430a003c045000e36ca022c229005240a4376804504fe353c12582a91d85001e11480290e7e1da42f980811dce3dac3a78301048a09b415e8ef90986001c76182ad01fa199414680fe857b08a4014873f0ed217cc2cb873700da108c15e8d4f0aa631d22cbc22900521cfc3b485f3011a024c2cb8db31df2186c30f8a011dfa0204773864f80b610b426184608aa73e2c0cd8ddd1c2a012408a8552800f17cc63d90290dda193c003827f0ebd193e2f98c7b0e7e1da4327875f8552353a39ec3111049183e180860e8ceb1a4433a417382e6281c242848108fa358a0b9c1730e7a122c2438d668e7b3cac2468d6082e705cc796472b8f263bba2f8c6d10be10c7e18f864d0cd119ae18d866a8e2f18ec413470f8afe3a5237dc9e50b421bea385c1751c5d032e10180ca8e0f0fac86f46fb938633f44f989e50a26205c4f2431d98ce0c7425446f5850231b236bc6ab14211a563528cb48d1714bc819465982ea419232bc641104d05ce0b98f30833b1b4c0ce4613a20a09aa220ceab1b6a0b3c763427584ea2f3c3288bd084eb19243258bcc849708a403582d3008a023439b8441209216342a98275026e092a307c4eb0be61b5a1d4c3a90292055c7dd460b8622197a304ce4f1c7a2c642ba88a68c0f1534279460181221dba2fcc10d044516e62fc89370b72346c494419182ea06422fcc5f912a60ec436889630b421f1c20d819305220e622fec5a11f710c4e156831305050eae1d587a68b7316e44a985f9928a0f8486f89628b7316e44af852f02661b4460585f1877a175e1ba869308e516e60b088d7026625147e189608b6b15ac2b8895e8b37137428c455f808e112c84980a28a4f393472d83831be5140658a8b21088a2d4a279c05f1822118a273c4371f1912e600f803102cd12864df89b9089226ea24fc05f0ed502e608080b8893313945f0446f81a60374110440d856a37da201c3c1147d0f4e1ae8b010bad048609081d887a304041c8c0570169064609c819087170eac7dd4379886e11c21adc035058d0cc60d79108865b0efc7eb432597362e7218acff106f50c3622b8474860f0d741d4815706f10b6e12c8a78859b190417642bf86ba41cc1d2835b08350a963338ff30962318214cc03300420592143c09b09f22ffa138c6c1083508ee7098ddb03123532118c5a11725089e2d08b9683f711d42c241dba05e076c6e3818f1a49076e0c6818b1a29071615a846b1d4506f617b86ba833b0d0c20d4173940e12246b441359a0618aa062d0d107f5030e31f849681831b4c61440798c220512039c43f09221fa2012c20f0b6d005601b8f4b1eb9003e36084cf09aa0414059400da01e1b1a002c115070608c2000d1151afe000417982a71af900060008a1b222a00146bf840f0bfa343409a80151aee08a400080f101b2001401286ed205209cc1bf800d225235f41668d7b037a0a646b9800f158209c40f88d74801b00546bb8229004a1bb481482731afe001400080f10bfa343403381730bde103c0064025802a35dc2fe8d0d007e000406d8be7037e09fc8a38d82802b0a846bf400d8122023c0068d7b1aea0b6c139400f853235cc00080f10bfa3434048808f018a35ec6ba82db200900160008005000203c42fe8d0d00ce0a646b98d8103ee005484f8f6b0bde1bb406d80c31b06003c6bc8383106a100c0ce80250bda01e413f85b31b09003e14c8d731b0207dc2fe8d0d00ce000407880150bde1bb40618d831afe0a1c0078d76802b360414c8d730002035400a8091012600346bd8d87018235dc11990711b06030c376902900e644646bc40c3800217f468681bf17cd03060498d87053235cc6c080011aca35e41c1865920521bb48958fe0801f000406d800e804b2f9c000400fa25641a46c24005821a35f2000c00f1b0a000400284fd22a63632002c00f1b0a44bc6b28d79000200146b981f71b0204d40f88d75012e01d40fc8d8d0ebe363c0128d890cca2f6c6bd82f32292030437a8751071635fc1508d76800b00946c482a5001e361403a912f1aca)) (q (ReplayFast.packedGroup 6 0x64c1cc4ad3823e0e7a1c4c05108e9047e1ae838902fe047c1bb459582c616522e6c5cd0951139e27884e68b2b054401b43d38a66169c2ca43b38d5e0a041d98ac10d520c1c1e94ac186ca315a54ac11f073d2a0e1f980ee860f097c18342d585aa3bf2457c8af16151c965178725151d29de61982cc94eb0fac5b14a6f968e312c4b44a4b951e2b4c60e8a2e946f08047e7821c944b429470a42bd8b4e0af241ac161220620d232cc3eb0cb120d641a84a880df01bc0588a18941f0ee43e649fb93f6283c4fd83eb14dd090612082c68ae7416c54741918ae6064200cc15b0031287e4b184a8826304c4186803694373e5c1374a19895214dc5034a119422286425984b11b55286677184b71b5d28466d88ef7096a3b92503d01d03d901be25484930a6e14d480e806e8cd719ac4044a01a1421182037c06f08c11fa6811908e89731a6c34f87e8868f395c137431189720dea066c347019909be137831083b309bc0ec483584de20d20bcc26f02f10ea613783a8862b09bc18a428784de0a1a1e9c26f07a527ce1379070802b09bc00a45d384de174a066c26f01990526137814893cb09bc80849db84de368a4eac26f1d3927361378fdc938f09bc7f8445b84de116a4e1c26f1fd526fe1378f56937709bc62d481184de20424d9c26f1ea103be13780ee806f09bc01b496384de3d2a4b0c63918512466224888a914f2d2458b88a712322cd24abcfd70b05252e0a08fbe9283364c4d84937856a18da48fc641106124662888f2e91eb06ac3e648e78d523d3246bc64101620baa457ce311631229e5918f5f1679213e1378f78906f113c23b480f84de05747fb47eba00205fa3f2c41f08951f5e20883988eeb099417647559de23a1c2f98f048e4f0584393468982c21a2448c472792321a7c23a47118c7e209a387c16109250bee17d8e1e859b02c416645bfa0ce38522d1c16108ea1a7c1bb41c98b92111c2ee40e38d5611ca06ac2fb1c3901be02f8e2a80330f0c0c386a70a72287c4d986f30e1e097c3e6869f0d321a4c1b082450ad215fc00c8f5700de01d406a80e3042a1fac05987e7101e20dc2e285bf0bc611ec24485a30b3a34cc68c81c91a2100661e187cd143e1a7c7ae82150de615fc00c8bb516c2263c59e891d1a3e349a00cca1f0d3e3d741e187cd042a1bcc2bf8fbb0032250452c8a3711e61c44517401980321bcc2bf89b3143e1a7c7ae82450e4e247c3838b5c8e4f1bcc2bf80190e4b1c1c59a47118a1a442a387c15b07763eec3f146f382b6287c344c69f095118b61458ca2861f0c3c295409f81da0ffa00cca1f0d3e056c23a83bb02b61f340ad89b300c21a241dd8fbb0fca287c1b0862d0de6027c01b80190e1d027e0ad843f143e1a7c7ae8453152a08544a58a870a1a027c47a470f8fae00da379c15b1f3226ca344ca1f0d260f1c55d462d86be287a2abc6ad0e1d1556259863289d7169c48544a58c5a075c85e44a18942273422189c6866716842d389d481eb03d46d880fd1b4903d607a80f71d810a1608a828486233d2c23a42fb85f615842ad8f1485f73c5c2ae8f2485ab3c143328ec285370804110428583ee0bea11ac10d08220d2a0f9cdd51a89076604c868882fb2c445a7844716bd050e512846b14a502f606b80eb0a5102862708a4a80e33734000405985463532001cddb017a02843f68e4300e20da47dd837d06ee306c1b080031d8226b416a82851b623a94742804303be08b40358059083a3d5a02cc117011e15542ab872701921dd40a18ed9030e082c0be400386fa09647dd837706c202840018ed9041605f40c386930d3e0df46ed80bd0fda390c08b8369198e332402c90b31b623a9402181df01ea0b3c3aa400386ee0d841be8fbb1bb602f405087ed1c86045c047836905ea07cc3e680591b62010c0ef80f500063a9416088251d0a03a4188806b02fa3c040c381430e2218442f7881d0dfa13ac77b80a3094a3bba050c0a106fa096402c40a186fa09646ed8e1301423b0416a82851d4a3a140ec90170f5a3b620ecc29b047502866ed8db10086384c05e8369014208cc16088250a0e3a1406c80e91db20e0c0ec8e4303be08d40c3821c846b0454392854e83b302f43f38376814336c46ed80bd06d23a9405081df1c860764096837681430b3c07a8ddb0086384c08a80a10dfa18440a1818721de08ea02cc0bd00b2342205ec37d05460ddc1b0837d03ba376c1b48d4d00ce00f411a8e13047604540a1871101921bcc03e8083066602f407980191d8236c416a8285012a3a9474288a71ead08d67dd8ac306ee0d847dd8235030e060211acfbb183601c46ed8e43022e023c01e806706ee0d841be823503ba0da40a18711109e03cc07c8db11d82016414282d5006e3a1475288a7883a309a427cddb06d200f40ee8e43022e323c0a14843966a15cc44c40079e0a398c77e8ef1000e3a1a41fc3a71f7520d634f85350a6e3d5c48c48238ab2156c70d481789a606a426748058162190464a47f984ba030a3f4c4e70c291f86818869b12ad1f3e0e090cc82db00cc010816c8f5301842f486e883c307040f0413b8f52239c09d813913a51ea6457884f0282219a3cfc351187d1e5e22387ce8d1b0a4487382e48ac71cc4110452b8d261a3434c869f0829056609681d8829714cc0ac40759f3a12b423684711f1a) (q (ReplayFast.packedGroup 6 0x643ec8713084e07160e282270d17230c43e8a751171165634e843c8a8716541bb4227838a05d47018e1108d6089a0e2ca0b14ca071449f4227a0fa264a001c003044d100e2018ee6844f0ee430486d70a86089c36b85430b0618247c78bfd1dfa144c46289170d162dea2a1c6090b061b4423985d70d261aac1bb81cb0a86196c78246d78dae23544938c4d171d1b5e30485830da211cc2eb86930d560ddc0e5854316823c12113c90316461a2c44c41a5856a25da001c3bb000637f42c082270b6a069459a86490b423c14781902d1f9106960d28b7b18c61e3a0d2c5b50b0237f42898efd034a192478245b596922efc3c38b8e888314345b44227877616046fe83d680070eec36880030dae072c1138bb71e0a2f6c7e9422787761b4400185f1142a1a4c1bb81a70dae072c34782270de6196c78281570776086412c829d016616d43d88fa308811bce2f885130ae219662838efd0a46131c4184227877617c450a869306ee069c0ab86d7044e2c845a0856b1e09089e1dd81870ae2086412c829d051602cc107cf051a9e3b0c7438db3060203e487687808007000c0d5907480071b441dd8003041e18645ed86591201083e00186d10776083c5ed8914841f072c00185690776083c11386490b423c1a113c5a111a5000e310800282df169c113409f951a28b453a8b2880071b441dd81cb013e2edc00182130356106c1be8de1135a05bc6da81df1c91000e04f81cb07762edc38984271dea050c00190d51509000e1dd8213035606d410c88e91aa6120c001409f8da20eec483809f0e26109c1dd820f03962b843f18219154614a401986f32266144c32d8e191dea158478349078c4e241a4feccd508f6351a483c3bb11ea06ac1be8245185a297c55e8c4b13191c4e0768ca4841f1b441dd8025013f06ac3894025841e027c01248d39202248464089068de706ac00146599236318c483456f85761bea29ec37506ee01747b343d784ea30fa15dc3d70ade006415d8019062b0c5458f856b16610c562b6857116ed0aee1dd86f3057619645c6852f168e2f445de85131dfa148c31e853d0a7e10fc09983148de70aec2c0465985762f245c686cf168d0aee15d857f0de50aee32c82ba8a0f3b9c4b682a30ace100e6a7847f1de10aee1dd8a150d260ddc0ab85f10da2061c10c8403053a0a2c151825101663b0c3d88e871a9e36cc15d85071d4d196632c8b31163e3efc099838b15161c1c51546598c4e1b441dd8621043206ac1c5837d048a0a7420d821311d2000c32c88d291d3027c29448d397962f1c0e48b8a8cb3144c5f4456f87ae19644698569077a1b44239856f0fcf1a3c3f3465987ae1964474497d9f2a0dd2474cbbd168e1f4c5e846598cb2329c5dd48c19f1e2ff232cc659194e2cc232cc659057f1ab41ae90730da20ef415f83f305162b4a32cc7d31182295432c8ab68fe3111c29e86830bb91f9e1de86d108e61a4c1bb86910be23ed423b8151185217a43f1852b04a226fc22786428a8701740b3803308e23bc431382a308c62e6a1ebc3d715a215c457a43d795a22c1457a85130b8a2bd20e0ca1311d227fc51c81c107ad0c5613089fd12f9099618a87f104ca32341ba815718cd11662ee86830a850c56132864106f60c5434e8e08862b09943f8837b062a1a7422c416f8fce05ba4bec3bf12f9319e22889c698030c341bb45d398023f7a229c5a32206114c4ea414f82be053c2e9466b8cd60b3262ecbc719da2f0262dcb8b19da2e1262bcb8516a21ef458f4c3f83963c12619c3410c76309a12bc26104ad309e17382ed0812421a0e8c181030604a40e8445b88e210d423b430d8d3e0c32022c0f30089095e22d910304ad26ce88189b2846b0c2411a4c1f8da2431a3b6c10f0ed9306e29a8f5c800b01ac00243cb80760f2a050c2f7014130460808cc4981f024c83649d593aa05725cdcc871a9d00661dc8b9b00311f6615c9035030114ae1dc87cd02c60cf43ec852a88b7440c22d4a0f8d2212e219fc2a7059902ae32080ab067d14ae19e8a0f077209647ef81630a561a3408080b485d70bb419a82ea97c3235c1668335866a0b223ecc25904f2439c29543738d3e0dcc5f0452b947e09641568c75018e1f6406c852a9817111c222889a9523111c2228a90981302bc031449f8d52127c7a4876a98033e642d1426984d229025ffc28107360e7c105811e97f705444274bf98a5213425f3c25f00be0df25f0cf5d061926fe2ca89bf06f90c361af8595061a271a5edc649209619a2551c3bf138e2a8a5bfc3b90d3e14dc29a884e95470524018884e84d32e2c4ba8c4b1545095e0b0872708ea09a412b4b1183020ae429b84a895c3097c604488590de0f8c4424a9f9c1a06346a24a718b422c4251dc01f049e413a4b9ca9f14762dfc4b98cf115b908c62d3823082df05bc1bb480f82ba097c128880e82bb0dd41be815d138d203e40789c706ed25564aa8a7118962b82188c35f0621148629082e697b30404174425784ae258a4d9c1611cb21a24254853713650cb6130832c973b114c1af8594973709848404b95856a14f4341863696bf312c55e42538a6e094a131c26114f1094e1318253006d1dd631f8774834b2b1c0d2452199a20ba228fc5210a3e03ba5a9c24304dd2d3e81e8bc0962b23244598cd711412c462d38b909603) (ReplayFast.packedGroup 6 0xd438786051bfa176c3ba82610c36322c18982c705c20a446a78efd1cc63a9c6d98e8705a208ba3bac0030772181438788e88e1718f461446f3945e14443854605844e0ee405985230c7a098464542278006085405983b90c56089c36081630c0a1bcc2678f9d02e61c92379c0b3044e18141dc80030e1e37f447486888c0b18ac1dc800302c61f8c40785d50fb21c3c6fe8605051621d42df8a4314c21b3c39246058a461b047cd869f0946135421e80a91071128e29184a317f9089e00186050e1e085406883ed1852239c059862b0772058c3c88725101e25b431585d507722ff411384f109ea1a4434f862d06e91a2629188a68c0b02cc29186a900061c3c10a80d107da1b0c31583b902c6181412c86428c0b02cc31583b90e4a05cc30282ad067a190a288cb49162e144459a40b38006085405985b78c521622059c0b3000616dc36983bd08e6188c34786931d2e0ddc0b0845c8b6f02cc36980030c4a1bcc0b086890b6e12a2379c0030c4a02cc369821501a211741f68960816702cc00182150b120ef433cc5a30b0502ce3698003042a0ee42d1860907da30a433c841b01661bcc30e84bb0e451bce05986d30772000c2d182150c120fb4614867908361bcc7dd861f0e451bce0598f9d0da60ee400185a3042a18241f68c2904221aa431c8735056225b446a40b38772000c2d182150c120fb435487350006168c30480b280070ee400145b78d2e14d4030877b08c1150e44b888b0a222242060cd5708f63562001c0030032030408386f28a5712342418dc0857f0afc18843cf9146230c287889e85771ec46a4416782ce34e20e2c1891c21058e14087868183000c00c81c520e60dd434c816301821b4c33c83ce82c7000c0e2837506be0df40b1852b20e61e442a182c70d32006435482bb0a9a2e7422785f10c8602ec1ce85b70f7e366a2dbc98112a2262c82e88de8577071415d897d0005089e2918bfd097e13c421e41c58006071400c90c90eea1b4c1138589073a0fb43bd8f8f0db216dc392801904020874069825104be150c21583108b6f0a2c0e2800304a2097c00c90c90402087406985430eea10ac36982270b120e741f6877b1f1e1b642958fa30692198c200837f062216da3bac003038a00648648201043a034c5bf82271bc902ce2d781730165089e31481c5844e071448142278006006415d80e3073a089c3ba439d873a210a295c003003214aa15dc003003216240e2c0030802071415d48139682204a2a1c9c70a85228e28685131145038e36880e28f2705bc2d38792844f100411382ba9207098431547b18ac23492373ce87031a37ea336d13520d603cc6d845879cca0b4475441b18166161c3368d69036234b2336c4831de1161e7178f310ac23cf21ffc3ff1a7e122c74843ff891a121c69d43bb9e862da45c78f87177d0c467788ceb1a9d059e74084831d0902ce15e8f028007059c00183b90dad000e0598167062241cc00186d307720d2430f8312841f34dc73a84831ce5017e02f846282cf02cc87783b907fe02cc00182590c5203441dd86d30cc61ec420d82011f461b9c312861f04be0a2c2c386390cda02e40b381db041d059e22e820101a210040b3803308e205cc392837f0b6d23565088b168b6f3e3c2db82bd1d35161e00180b301a20fb406043ff8166000c314858687770d2400140b3877602cc15181a706f902ce1dd80030da60d2430f86290b02084c46a80b320e60dd41af83128167000c0c98ae10432096405990831f460a2c31485811bfa084c30f83490776061c3318401041e2fd418b83ff1f920dfc67b8e9a841f0d243318401041d24064808d4091ab3eec46a49019d26122474c48e99bfa25b2464ce4d1b3a0b4473b47238e26109a2b7c63f0e45000e2008369000615ba455c89511562fc446448d5a06e06e2469c925159230945d544d789ae1d8a427c0d9109d21d638980bd1f9e14a2427c0e904391f9e31e84511915000e20080028f631f641ae853c8f1f1abc1ac478786ba1abc1cd83f306ba1abc5694775994e2cd2395c97718c6263a391c37d02ae1aa4132877505ce02d406c84148e0b21fc42d8c4b10e90c4e189841a879f28dc20d42278006071411343cd87b20f3423d83ce8de72fcc063816306f91b5e7c5837c8cb31cac4fe87051a9917fe2a68507889e3002113c019044e0e762b8857511890ce67808ef70c623a92186cb7f08ee12a42278151061a213a15fc2bf1a9a12046a442bf890a339a113c3b9003216241eb85ed00320afc77882271a9e31d41518297055236cc7318e871d8608a412590e8844f120c23f82271dfa3b9c36085231846113c5bf830d17f612a215fc0190a5633347ce85ff0c063be478286311d4e02643548b7f0481089e666848308fe3bf47738523098e209a0e2c019077a1b440e285690fce11ca0e2c1c50c42072c00c82bf013e196c1de87d91c323e3c0658f07084e158477a409f813e2cca0e2c6d1077a07142f88473199a1aac0e582a31e0a0a2c14e8d4f0a0e19647438ec30e463dfc77841c5838a18840e58019077a0afc31086d10672106c7c784270c420ef41134339803228da113c29d05520df42a68c2f0fa62eda0e2c0190a56188436883bd044e106c7c7810d0672109c10e82c503fe0714839835d0d5a0e72113c0190a5618841de82bf1fde)))) (q (q (ReplayFast.packedGroup 6 0x1b641324269813e026c407842d0b461602132c70f1495040e04f809b101e040c21685a300061824110825f803219c4291422187ee1c8a00cc01902e5040e04f809b101e10b433c40e9966e2cec5138ced159d030658e8b21159a33b451140ab88ba1a2204fc775013e02ac12f825904ca18fc0818a3f06be1a4c34c869f066a15ba055c775013e0964840800307ee09a431480e901561e440e5854108b21f8c00187cd08b20fdc3f381a708b20fdc18a85af044203ac05e8427018217746308a708fcf000c0d3822101d602f421387868fb7111c1c847918c4209a22eecd5d1e2e120c79043919286316449a40e98eea027c12c8269147e0d7c3e6825f0a82175c36081030592036407480ed072232422a0c77511ea027a298cd5f1e22122479144d78d6a30a222cc943017627ec0e4893486fb19245c7410382060b9a134c09f0eea0964840824180060fdc0e080031f8107062c08dfd0b5e403c79241578292055c5c14159985a178c2ef84d7088e17245c240bb9f9a0f841f189fe813f02ec31480030176189c310809f12861f6c0ac80bb0c4e027c1b48003128609a431081cb07ee070481083b90a2625cc2bb8f270b7a167c19241c187ee1aa41be837502661a7c34c869304820ee4289866712e614c4192409f8176000c31081cb07ee07044fd8813013e09142a0409f99be1aa41be83750b7239bc34f86930482027c6cf8eb48383056400180bb0c4217741be837502660d340e0844708b1097e12f8c0684d302ec00186210c4e09a44a187910fb72cdc60a8b388f2302ec313826906d2000c31081cb0ad20fdc3ed90210f211f6e05d862704d20da40018621039615a41fb86a906ea1a7c34c869304821e461dc851314e216f2134c0bb0006188413485dd848a1772341c2bd10263ca22eeca89126a2052134c0bb00060564310856906fa0dd4099834d1f7e070613481c112aa38a462d4541985a135a1efc3df13f508be34185dd0a021fdc2f88c4302f908ae13a8b0319b2299a05dc0bb04c20914001815914963f04115822f0fb62dec5218b7314ea2a92168ca8917da2f3205dc375069a0df4099800302b202ec3128a4b1f821e4411588390a823fb4703857718962aea0abc443088e2d820a4c445088e2d5205dc84306ea0d7c1a6877506fa055c0ac800307ee3f04168852b058e225c05d861b0fce08ac13a81cb02923ad43da82b50fe9225e5178a6f151d0b460018fc114961e441158c63045d02ee29180bb1e8639ac78f8db71d5e0b447f6487598962f22421c1590b0120e655f8c13131d1e463c8897688df3d0c288415980060fdc3ba815b21020ddc128869f06c23af47e0846f137e306c67d8159201e16bc7258de31b76077c64f891090572a7c76d48158d96177c2e482308d071a0c2e4853f0be120060688eda8fff16845dc47e390263b7a3ecc2a306e91f3e43987f710e11ec678d8eb10c623c9a3c8cb8d18262a921efc943126a17242ee87bd088e2a4451883df15a91e1e78f8d5b09063c523bac003043d05760ae8d5a8e571aa42838c750212036420a472393f63b6a387c2a302e51c2e07480d706951c161a590e08cf730b42f1867b151211245c246f383f2391a2ffc5af0bfd1b5e0e5829d014d18160f584d48bff403c78145f196ea2d8c5b7452b93362f445658c4b14d9141e5f980c700a20df220ac41505c9135e59f87f71689114e04d809514221ffa1ffc1f31c190ef67a38b1886d30da44c643b994a22acc5d88c4513050da61b48a5e86f71114223896a86e711142238b4c86d32d7c5e343118d7e008c54084d6861b025404d80d301c22fe2117c91d17422afc3e78a608457234c535422787fe2402107c8010b160dcc1bd41b19196111c456415d9e3e122478740b381660306060847f09123c4a059cf0d1aaa120c78440258066118a00cd0ef0dad000e01283b90032000c1be821521dd00967c580198006009400c83bd042a02cc2c191030bfe168a059c00300321b4410a83bd004a160c0b085a31fbe114c1bb90a30d3230a410b86e1140d0066012858100321622012c00302ba0ef410a86d108e61a4c1bb81610c1212ec3ec85f101c602cc14e841b10ea1c8c01281b082c7440c0b0850682bb089c05980030772083c0b185e908a243f40ae4163841e000c10a83b9073a089c5f3843f016618ac0b187d90fc60c3440786e9086208ac1228259045e1c14455422f8166000c113843f077208541ce820f0c56058c3ec8be70fc60c34374880f086208ac14583ed0d52076c0998725045e131c188422f882616fc5278a4310562962115c3ed06ea1a4c1be87250fc6203c01a830d0c5607ac1178641058e08ac6cd8291082218542df8645141a29ac5ca8a42845f1aa43df881506b6366c115c72b1331083e001821507720e741138be701661aa429182631366179c2f4845f06fa10ac099861b0456083c7df888c841f0fb40ee820f079e35b41e887bf1b8a3e0c117422b844e2f9c00189b308be10ac10a90731f4a06041be8e0b0166148c1ce83ed03ba1004354836907a21efc156828308120bbc379820f045e08ac35d852b1a25098e41a845c845f350c76884831d9d08ae6b6822b1d6d089e1138263044e000c1dc8c8d0f2227542e8822f0d82098424b422f80061c3c6fe83ed044e1c2c1138003077232343c889d50042) (q (ReplayFast.packedGroup 6 0x1b541fb8a4b043e07746148fc11d1e3b2c7368d5b079636e426584cd02b9026610f8727106a0b3404c820e815700641e083bf0a460524068858b08ba02ac1dd81571e5d052600c83c1077e052400c8003077e087a0a4c5891069040e44689191125037e0ff831c8133037c070809881d3324c5fe40b399421352054c1eb05d9026632e8098813f03b463f4019813e000c00c8264813302641fb88410f6a1fd44228fc11559006600c810300060fdc04f86a90c52187c3128a4b01d2054c0a48639016610fc216842b04d2008c39a84d3015205640b08fe718b226545e68c4b14cd05661518fd700f502ce00c81490c72027c01a81530006040c16380e90c4a18a4525861f07ee1aa42d1826902c606942238cd30e6a133c2198f09016605642f982971d1906965c686511711058e7888eb5088e06920a4c09f0032054c001810301d218943148a4b0c3e0fdc3548149085a10ac22e80231fbe1cd415181610ba62f143288bc882c33c6479184831abd05262d18269029231640accc611799054e30f824081d3000c3148fc0818338ec7ba40198182027c01a810302b20d6c0a9800307ee006422880e90206030404f801902a6058c21f816100060fdc76f88130302178c3f8824506c106965c681a51549006604f80c1006a040c0ac835b02a6000c1fb82570c4e0064074c369077203a428986670c922bec62e8a5c8033058400183f71daa006404f810302a6168c0b0800307ee1d5c0e084470d0507061af818197ba2f9200cc00307ee027c2d1816102a600cc00c833506ea29f4151828b0302160c30483148033054c0b084a30206000c1fb809f0b5e1a0c2d180b305463f5c2c1801882c3054c0018fc10c4e058421f839082c3000c04f8fc113f6189c4a181530b461f6c05d415984b22f820a9c003013e040c06086211f82292c36a83f70d52054c0b1842d004630a47a684c706b614ac6fe85810f623c7c2898bbc82a718842d181c08183027c08181590856168c0b0800307ee10d412b862701820f7c113815300461d9412c8a3f0d261cac31385230b46160c131853102ba0c94117825f0af62c52131cb2d16722c3c59d8ddf164d097e5a78bc11786164c5d7422f96fa192c5c042278006027c0ac84350856168c081815302c2095c31380c10eca1f3409983df07ee008c12c8a3f0d261cac1658035045e175c3608c2705d60a4416b87e30a4610ac1fb8531044e097c2238c631d5a3164317425f98ae19442f8422f87be15a411740c1813e05640a9842b0b46058401a82c704c6000c1fb809f0206095c31385a307be148c0608245054619ec0748369077225cc2bb815c81830fdc2d1852306ea3f5c1a680c104be0da41dc85131e3e15dc4b9425f84be3c447868f0f1e163ab41e7857d0c6215ec5bb4263813e040c0ac81530856168c0b0800304ae189c32183f70046135a12fc447152211141bd8c1316a10586215800307ee18842918dfd0b02292c7e083bb1e3d056600183f70872008c081809f0d52097c12b862702b2117413181610d6a1f347294159813e040c12f82570c4e148c21c80030b460cd451f8375065a0914151817313f6056219ac69f0b290cb604f810304be095c2d186270a46000c01a83f7058e0f7c0608335016503061fb8523102610ec7918f111d6a03040748d0f096212544ae425780060fdc7e0862b04ea095c196858b01a23c9a12fc6210baa097c30d845d087a0a2c7ef443b93f6141a21cc523020610ec310809f085a168c21c800307ee116451f82590eca1a64349872b0c12160c0b989fb10263c9a22cc523020610ec3108627013e10b42d18491006a000c1fb82c708b2131428380b305463f5c00c450787ee204c06080e91fe63c442248b12898b027c2d18003126627ec0b982a9054603fc1b08d9a88b310ec31380350a46188404f842d0b46000c1fb876307be0cd407680db01661c14122815982b203a221dc42d0876027c08180031f820fdc291825f04ea3c647918f1108f6144221ec25f0c2a098c3498a7d0b110d867eb8608866b027c151895684bf148c2d180030c36292c12f862d0c2a3f5c14b858b02e5097e34983750b02097a081c09f0006040c132c80f220237a2120c2590eca30ca081c103048213fc31084268483027c081842b0b4609020a9c09b0866203a081c00307ee040c132802302a618e419a4269957e298443a898e82a709a40a9435f96d61b320a9c00307ee0994011809f02061b546148ac7205a3f041af84cd087a29f40a98361140d10f6001822286bf027c1af8a7d02a61a7c34e8c35087a203a1afc09f0b461614400426582060994314809f02060994354835f14fa1a64149435f813e000c081809b101e10b42d18fc104ca18e41fb858b01a2336c19ac66f1851099604f80030136203c01981cb158e40b419a862100060fdc7e086d504ca30a219ac4c5204a281a132c6990fb20caa081c1030c5209a4081422181b2036c32f41038006040c11083f700461aa4149425f8006148c13182648443027c11080030daa1d9419683f70206008c3548e528443027c2c48221000620d4312845d04be292a185c30b06950c562df882b0f9d0886001809f0b1220d4068852304420c545638506862b000c1fb8fc10f0d040e081862904d318840e54103813e040c7eb809b101e10b427d800304d2) (ReplayFast.packedGroup 6 0x3d40ea413181720e742c483ad026207541f98589073a3e3c10e8427021e06620eacedb109e3e3c0658f030d8a19847824131875a1abc01880f507e204c41648ea6826303d41f983ad05023a1c200837f066e3dac3a78429043a0404761876f1b6503d61d6831481730eb435680310c5218843688fb50d46160c05c83f107e6098c1ba8131104e085c077826f039640641c8839f06ca0754165833d074e0ab412282e30a4603d41a681cb09b216bc5ea8241140e0b5c09982e50cb22824116836f066508b67448ea9056e01ac11642e58b5e072c40982bd1e0d07561d68fb50b06085c13781d506f504c605c83f307e20f747da8583075a1ab4018901902620cf47c7881107720c74172426f818e01ec1c4426381720fcc1f88fb50b060eb435680310c52188436886a3071a0a5c14582910736085c07781cb063209bc1d382e504c602b41a3426f8632072c41383790802190c2d7826f0d4232ec28185050716354476280f906410e6e7c786ad01720e34148828b07e60fc41d680310632204417281318c5202e435686a30c420eb401883f31f6a160c36890130262394a05cc3ad01720a5c10740b987820eb405c820e819b11d432c85b910260af42c38db481730eb41cd8c1f1f6a160c314862108020b041458291039603347c780cb17fa02e421380f506420af432c843f06b629c2190c2b706410f061d6839b1f6a160c7c780cd0ec50c867628ea90642399217cc5810daa1c42116c22d05f218021dfcbd90a410ef62d08d0a87772cb42358bae8187115406142418b5e09021dcca710d950ece50485671efe133a129c2690fc2094c818414f8bca053a0eac6ad006209ac3c2823681cb0754815407398c201cc31a40b38166148a038c51f01ca1342000c00100e20b4c6e9420f841e04921d5c2990aa50ea646f813910b50e9e60f815d123d0e463f58fab02fd04c6007839103960fcc1f886a708223e3c5fe8811014e468426883a708ae151c30389c302610e9e0e68fab0fd503361cd800f07220e6c60f86d10c523e3c5fe91a1019a035c0ff881707320a4413840cd819a106a1cdc6d1042243ac09243918532306a092c1251bf109be29b85470a9209ba1c5c2311b4205ba137c26f015e281a1bdc7d705590dd635686a306e71a6c34f900286d3111c14a436184d2273422b815f09250cb600e85cd0d3e183214ac5771f4d05f600782950a0205f42e4832d077a177c713836112be3bec4ae436184920c8c4d8432d9a560dca14ac00f05290c2e110830a852b19ec630832c82fb176c0be844905290d7e2bf8fb486bb11bc5df844116910cb637d8249065a265a1adcc610bc6316437d824913210d5e5b287ff1a422d0a1aac45718110cd62898da080bb0174135432d932234ac4c3431d8d4e096c12285df063a171c8604325815a08da18ec245049e096c50d4319a032439c1cd431785520a8c166431585021abc37a8fbd22210c1e61686fa84c707ac131403180620d8c13d860c85d70b9c87382ac85b7434c34342d785ae1bcc6f742d783e207d470b42d181fa03e46a642a18e5241ea14ac44516390a3e2e48d2e8513228445484431125040e605810284ff11c432c411f8416047a130c38304c109a629a883684cb031407583f705023b4c3d7828f2072071a098cc1b02610126007870c800b0124002411f823e1c52131c28b0d19098617f827e80c711d40318b5284b31964229425181da3f1a0a7c69b029e11d2125c3ad033909067bf84ab0a0508de00e815f140d083e0ff83988383066c63641998b5e3c0c7788efd1a9e120c15e417b8f6631b20aec33d014d030e061814f1075042608482ec82b743cc3c0415193f611ac49a414d8452092c01441498462192c0b740998dc608dc3b9401996ba2d542bc88a4801f052400780030d52006404c835d0d5e0a0467f878f02f643fc06283fb076603b418b84b880330524007809906ba1abc5ff400f84820f04007809906ba1ab43c6883f07560534107400f813209640a880190382090435683070c520d7416d83c10c4e057400186a90f4e0e7c1cd8251033243fc36b83a9093e12ec634800e8033026412c8151003209020a8c2410d5a0d741e0815102b6183414583aa80331ab41e081c100310966120838b013109061308003048204cc6fe8fbf04b10986120815b01320e9c12fc39d0b1217fa113c289044e031a12cd0071c09034e06980c683830a2c53c401980320d7429e839e82bb09640a4801902ba189c356835d03820914145867b073629c43e34259829200640ae86ad04820d740a8815b0c1a0a2c0e0415d83820984122825902ba097c2228b65105a2d9a12fc15704ad0966168815c84af365c595424182923eec00c422f879e150a115c0711b95089e398839a83870c640e1420f851618320e0ca790131069621885d882a7192c6ca4149874e0266001809900320f047e04099880e026400c83c10006288453f83570292054c1aa4149800600641e0814882c7280c50b41619e822b9a0aecbc916c22f1466b8ba082af2d1c3288b428133026400c83c10006055c5848a6d04ea33620abc00300320f047e0815682b30abc7ec415781321fdc11540998c3602620a9c2af07a905265838a2112b6312c53f40ab81da0a0a04cc019055600641e08003077e0a9c150829501560264068858b07da))) (q (ReplayFast.packedGroup 6 0x8fe27084df1d162794744410f896e157a078c2bf1d05029637b86868143028406d80d701b220440868d9d1cf2029416582cf1cee08fc16140a585b61bf406b80d901b620446ce81071a7200ec0878e8501e21f742aa80a51cfe3a0c257867285b70b6c6e880d701b2036c4088d9d020e34e405083110dca1d7c0c4818f1bf604a474342db8b623a240908e3903ea028406b80d901b620446ce808d020e34e401d810d1cf2043c74285b11d12137c188866d05ea0bc473e830f1ced04a609481cc820310b474140a18b62036c6418c8502020284740829f084e283c7c240a181ae036406d8e89102236741968e830652035c06c80db021e3a144088d9d011a041c69c8067021a39e418882db05960b4c1678e4d1cee1cf474585a501410b6e06b80d901b620446ce81071a720c4416d8632865b043c742810d1cf2035c06c80db102236740838d3909be108c259832d0aaa1be42f5859d09350cb606c82cb05a60c5e1678e4d104a39da080ce8902023674083832d062e3a0a196c1071a7200ec0878e8509be0c443e18329821e3a1406d84af096e19cc73f43218dca1a1a18bcd390076043c74284df21ba0c4618880db062e1cb473f4317821e3a1424481071a710c46087810702cd097e12f8e7685f31cf473b40738b9601ca153c62116e905763108629183e072c0ae426583da0abc1ed413187c2207a062c6990d1e057405380c507ee099415390e28187189c0988317018504c612e833e81870c4431290fd0642061c09880b103ba0b2c19480c3038e0be46fe8fda865317a4402432188a217443fc43118c4a04c471d80b10d4a189c36a8f4d1ca2098c188431d8d8a170218ac57113f1092e1258ac485af416c12284050e660c6c15790848583402c18d8a768497092c75d8b0284972b145dc824b14ce0fac5b18ba684eb09d4363424b849608544688bb91dba2e9a125c24b17722d0c2b8835684972b145e68315132a0ad4160800f13e2092c16b83ad1a06072c755431592460b0400789f1158a0d4416b836d20b604e4122908911a1092e13a83150496265218acac520b609243128bc485830b0413a8ffc85830fc41f982d7107a18e428f82c10a1629ec76984fb102d0b06562873f048a416c16042d7958a0abc17289f1105e0b5c5e786d3062a0cec4d2431585ae2f3c12582c485f720442cb42e5a1ce41d41d290730466406458042d785ae2f32171c7fd0c6d0b5e6cc8bb88583003c4f840d58bd2117205cc0b901a90afe21084b509323d3c05142bd8a9a3fa2115c54708c50006000822a812302443be42b78a463bfa0afc15f12c5099e5a48b331a0e188440940d38036034a12ac26704aa00da0bbc11502ed0a661798cf284ef352c6a8858f1a61097e119800f04d509060ea87770a11075626d84b10ca905f623d859a82cb17ac28440e59c760884419865e8173208c17d4025803a0092019c1db03fe05fc00e8033025612a423140a9875611c200ac17d002a1884054401582fa005405c80a902fa005409a83751f16039431486ad006205943048ef109e63b9c20f8e8706fe100c3078c3e82cb1ab4196847702ca0d847c5852304820b920b2c29902ca270c54a40b981520dd425480b882fb162431080150b120dd409a817d04be01440ea425f8b06109423a41d5818e035c398812482fb04d400a858901ca18a42c181d504be181c0be86b50cae148c13b425f8d5a1fa41cc839f04023a7c6f3417d8d5a00c4314805d055a1c2c82c812481cb109c07680eb07f60492054c39d0bfd005600a862904bd005600a80e5050218ac3568135052e0a44145821f02fa0adc2c184730d8202a215bc135050218ac072829705220a2c10f817d0d5a1a8c13d815f12c609f41e8841484ef196417240b98c1202e20bec7e90a4616bc116823b19361e4c15e40e5826a0a4414582cd043d00560728523026a0a0414b80150b0618240be845d1dfa3b9c4b6822f115e1a0425040e5850218ac356829705220a2c00a85830c1211cc36083b3017213cc20185b905823fea05cc0b91bb90056140862b0d5a0a2c14b86a704f604d400a869f12c60de40ea815f04ee08b429185af01ca38b432c82bd0fd2326a13bc15f06a9098e05e904c845b16bc291822f03333f5477f40cd89ea197a00ac01505021a9c31586ad03aa08b40e5852304fa09ec16182970b5e0b94066813302be00dc1208659141210dc4a7819884833dfc30382be819b1a9c315864318f212a200ac27d04f60b0c140862b0d5a0a2c14b86a7026a075449e822d006e005422785af039638ec0f58bfd084e0332116c3651f5d075609a821e83331bec19982b6826b011431383ad0b120e7430d862507ad04c619e825d059902e62d780b91e0503d6348837281733f54199813f16d5011605c83ad0b120e7409881dd01ea011431585ed0d5e0a0401883ad1d0e0fc4200837f08223b0c17982771ed61d3c09a8c7521de1b6a09ace871d860bcc6a782ad01f20ca416588250f0a3952022c3f307e207741d684010692085c76180ef008a353c63a90ef1b66398c2cb86bb1fde0bc4753404589b23b0c3698663199610040228ea7197a3fba022c0f900ce07741bf8091032e0bc484d8e870e9a1d2c3cc90490bde385402281f11b66079c72240f5875a03d409a4131817204c40cc83f3216106661d6839d0b12) (q (ReplayFast.packedGroup 6 0x12bc0238dd11c72077c0058c850a1a047c69c86530596060c0cf8e870b763894744418383fe011c050817f043a0074710411f83fe066c08f873682d712bc259845f00b63672090d041212e075207cc55d1d0d02de05b8dfa817f07c4005871b017e17bc2a78bdf05de0fa41bf83f51cf902f63af80f30f11015e331867f0ce239e474582f7216d011e02380570b5e02f2078c4f91ee902f67448e87032602f2073c5591d11015e0d58582808f015c74380f11d0203e46fd8047085602de2ad87471d11011e7c58d39008e3a1402b8e8701e23a0473f80b70016410437b85ab03aa039a07cc0571d0e011c74280a101f2121c2468e7f1a72152c0ca826e81f3015c74380471d0a03c47408f931d1216ec005889102aa3e747418e89164a1fb483740f180ae3a1c2ae81931bf502de2dd8f9f1d11015e05b84af00ad02de0238e850a9a39fc05b8539001603e40d780f081f3011c742854d1cfe02dc29c800b014240ec078cd390082410437785910fca112c740842101cf3e7474140b7814212243b48d3880af153473f80471d0a14e400580a100ae3a043b48f9d1a723a0c2448041208212c421080b680af153473f80471d0a11ec0d58056816f32e4377405780160284642888b0b1208bc25b8d9d00ae119405b408d801616bc0464047823a011c7438f5b03263a2405ec55b1bf5011e02384af0a72002c64283310a9a34e473f8041035602f474087ef0fca16a437b875f00fe367407c82df1cf102f6278877b17f9011e02381ab1d0e09a42568e810aba15646fd8e89041a3d62052c55902d502367ea8e88808f002c023854d097a3a1c741808d1d12048471c858f116215c4447408d8eda1b4c7b040478d82320c64280470e6a2ff2023c4ef0c0a3e3a005c0a51a72039c0528d390142061c0238e8501e20874100821f109e002c6ce8c83190a38dc05e84af0c7206743df8e79011a18cc3ce8316811b02840c380471d0a03c410e82011cfa320c10f8c85014a34e405e8e370c721efc73c82f502363a240f7800b1b3a03cc033808d0df217bc27681b71d1503c60ee80471d0a061c6418c850306079471c8bf71cfe1cd40058d9d014a34e401d80f3008e3a140508f650a523a2427780f08307011c74280a51a72320c6428dd1031237ec3b381830db22ff431c89468307029469c8dd1031237ec0ff8187190a038408fc00f026a060a052c00b008e3a140c380a1011602941988f7b0233007408c811f031737c42c5411f8c5202f47e581ec823308742db80bc814b3a1c0238e85030e028488480c71ba200740c591111bf5002e0c38119008e3a1408f84c11d06132c25780a503ce38e40f58dd1022e07746418c850312063c6fd8e870ece07642d784130f7e3a2473e8e7909ca163c17a80f90015047e0238e85023b320c64287350a45046663a8d38814b061c050821d0e1234e403380471d0a041473f8187190a07bc0fe8203040207fc71c8e891cfa37ec04781891ba20b7c1e88e79095e130407c82f51d061084272811d0931011e0528e810142061c023821d03fe37ec1019052808f029474084dd00da011c28281870142320c64281eb03ce374471c81191a72059c0c4818f007a37ec74381ff04460764092811f030603d410781fa823f07fc04a81870306047c09a41d983ea05ae2d78e88824b100469c80fb011e320c642812508261efc73e8e7905ea44d2092c05b01421b842668e4d182e0b8416e8e79213a39da08cc709008d0296023818718ea011c2828d39014a04646e88f9d2196075c1e841199a72029473f8187031237ec0ff90231c723e743b88e8309fa3a242c785a10481029602381870142320c64280a51ba206240c78dfb1d0e07fc094818301ea3e147bf40a5830e07ac10e80eb0e59011e0238e7f014a03ac39681251bf602941019054814b02940c385f9014a10640928dfb190602840c380471cfe05ac03d8d390312374411a8e7d03ee01a46ce80f7190a08740ee81e50d8638e408c81d91d12137c3e08e77060a0b6416241d981ee023405087531d0213743e08e77060a07641438e8b1d060c0c8788be2846b0c240dfc41107f905ae1cc8187082217e2092c0a5008e39fc0c381931ba205ac69c818f1d0e16240ff81830f4a04920b5c187014201ea052c0471cfe061c050807b0149040607b8a970145029669c80a501cf3a1c373818f03263742052c0471cfe0ab42f480611a7202940078d9d030e02843038dd1031237ec0ff80e7095e12cc080846081cf00ec88f86ef209203dc05181dd0439029628281870142320c642807b1a72059c156848d08561ea474385470a9a37440c48dfb02520afa023cd9d01ee061c05084b7008e11ec2448e811a720a8c06382a91c9a008473c82d30f3a11b43808e8b0ea20bdc83f40479b3a12dc023843f0a0a039c16180a5037e026c74184d10842112c00785390056006c0c387b902d604fc6e841bf863634e403384b701ee02340c3823f037e1bbc37b86e5209216ac3a186330a3207741658663085208d40f78e7d228619a2052c0e71a7236742d480a48587039c69c8e791b3a0c8425b86fd0ef218cc3ce85ad05960b3c72682f91d150afe7c2847081cf367415f802100a6393425b8047030e0aa473c879d0dfa1c0c3ac85ab0b5a3a2c2368e8101ce1f9474385390b050afe0c380a1018d) (ReplayFast.packedGroup 6 0x3a0c00580a108561d147bf8f8d08da3a1407684d909fa3a2c07d8e8900963a1c24685bb00fe020488688910dee198c33282150b5639e428b834b0c3601bc0b5404b80da10ac7c6846d1efe320c642804b0252067c15980f51f09012e03684fd1d12004c69c87451d0a03ec74584d9008e374401e80111d06024c0058dfb03f2012c73c82f72239012e03684fd1d1237ec0fc80131a7203ec74580eb01da019c0088e830126011c6e8800b00961bb4372871b228605dc73e837f037d012e0098d3901f6011c6e8803d001601f2009c0131d0e01b4025842b01420154063819b016d012e0238dd11cfe012c0088e830842015c74284b100263a1c29d848708961d6c064800b00d22234585819b09a237ec08a804f0e3d01a600980470925004e02b8011008e374400580a1036a109463a8d9d14221344007801310be07740ef81411c72226c0fe812f04dd015e02380a100ae06d42128c75012d015e036874500da13c402b8dfb03fe066c3b840579d0e39fc03684f1190632141518e4d00ae1ce46ce4057808e374408a806900223a0c210804b0126023402b8016811b00447418421096a011c6e8853b0096023422681150016091c0a380570e3102363ae80578ea2156c74480571ec102060088e83008e3744005803d01f6048403f8e7f0dee16ac28b84af09660a346ce406d80da02040cf808c81033a040528e8680db3a040508dfb00da15842ae8e891d0e06d408d81dd18ea109402380a11b3a025c009406d9a7201b46fd8e810ac23a2410180811eb2059a040c203008e374401e80111d063a0421184e300163d6c74280fb00fe1bb437b901f0bd616ac855849d0a32191c7e48e8a80f33d6c744406d9bf601b403ace85095e0472036c4af00223a0c74084b30962367473f805b051a086c0ee8e3900da03ec69c842501f101b60f88505008e37440088e831d02138c0368093001615842ae8e891d0e080c2128d3902ce00f403f8125017e1bb2027c1dd0949010e30e8580802301e46ce8ff91d0a043c00580111cfe013c69c90410dee16ac376901f0dca03ec03380791b3a010c040809d1bf6073403a81ff003a38e4047809103ea03c4744409189ba004473f809b0142427c17780ef09f63a2c048864d05ee39dc0be8e79095e301204ec4dd0016004473f804f1a72410437280fb00ce02842b08e8904120a1c71c82ef011e07c484f404f80f2367402180a1009e3db203cc09d0022010c0238dd1014201e471c81df0026025c05a8f9d0fdd02d605080470086004404e8dd100f238e40ef8013012e34e473f804b001602f42578182812f3dec0da811880f3010c03a8dfb04123a242b0810e8023010c0238dd1002236747ce8e811eaa004c0ef8e3900ea37ec2b082091d1101d609381cc8023028426180111d0a13bc29240118142130c60b805b016a10b422f864f0bb614e40238dd100ea34e401e81dd1f3a3a04165809b0016120c07d807f0dde3ffc2c681450226004412a824d1c9901d621280438b5e3a247438559021d009e079880a802701e473c80431a72004c0138061008e374403a81171c7204546fd800b0bd2025c32982cb059e097a04bcd3900c2025c7428c83190a059c246842b0f523a1c23890231586151c0bc4079853a009e0138043808e374403a81151bf6004c050819b00f5009e0138d390016105a013c1951a72011c6e88075022a37ec08b8e39040a044c74280f70086027400580a11192009c03e86ef20922f8c74184f709f23a047448559039a3a1a03ac0791f3a004c03a8e8700f23a0408084af2116039a080ce851d02137403a8e8700f2047c07b80471ba2010c00580a30dfa1c0c30885ab0202051208fc481021f3e74740407980ea3a1c0098e8501ee011c6e8804300163a0c25980a30dfa1c0c30885ab028a01e469c810f090215dc7408f730552068473c86651d15043e0238dd100863a147438e83096603dc05187030b56136c080c56b0a2d01e624680bc80eb3a1407b80471ba2010c00580751a7201e474186f117c501e603a8d390026011c6e8804300163e740b380bd095e12aa03ac425002701d4742809d001639fc3c58d39002611ec2438e811d0e3e7426881b5079d004e7428e7f00161e2c69c80471ba201e474380130a7206d42c140138e861bf430880f70086043c009814480f31d0c37e861101ee14ec38f8013021d01d674280f7008e3744021800b00ea3a1c0808e7f090e14ec3a1810f0dfa004c03c410180ea3a1c3318e8501ee011c6e88043020210ac08f8e830966136c05187030b56146c30f85bb0ec23a2208fc1010c3e2822080c0751d0e198c74280471ba2010c740848109ba040425784b31d06422c74080e71d0d01d603a86631d0a03dc0238dd10086047c7408f9d1d0612cc26d80a30df21c0c2f585ab0a3610947ce8e831d0a39fc0dbc5090b5e1674744411f8cc63a140238dd10086137408f8e7f096e11ec080411f884a01d63318e85008e3744021800b1a721e2c73f80750ebe02f437b84af096616ac7418f9d1d02047c8458e88823f03dc26e851d0ac237ec0e68127023d01d6742800b1a721e2c73f8c83190a059c7bf86030bf6187421585810b12151c03a86a0832b34e4726800b1f0639e20c1c0471ba238e40ef8d39001639fc3c58e8509de1b6208fc4b31d06026c25b8e7f085a))))) (q (q (q (ReplayFast.packedGroup 6 0x152c09a837904b1007635081a508ed006613d81c70a9a15243508cbb025a284432c8b168003014414b800b030e31d415186290692041c03d80c700421dfc0008f53073a19c42c48db31cc63bc4761814d1e090006151818718ea165c08380c7003e0b1c010807b1f1601443148625003a1c9414b8349094e006402a8001126225bc4c783a9088a375a000cc47000204e44fa4055924a237c87d88f880333e2c63a859701a60d2420081dd0db2062c0af801880a3061c31482a318ea165c06982970692100407680db058a01ec81d805103ba062c0af80d10db5014607590b0803b31d4069829705460d240678055003a03b40758071010e19c427d8c7500aa284402885970692100407f81dd046e062c00c40879a06034c1a480a7026900761518c750b2e0d24067801f058e021c0698297003a05ec1f88a8282f7070c1cc401d8c3e033c00e82971da605ea093c1270149065605880b31011060e212823a82fb18ec1a183be82f343e41764081810222ea0b8c6d30e2d014e02981c6825b10dc11e83870bb1042663a8109018d03fe0968904803303fc50880190db5057e24984770486057a0a3c49300aa287a050c3c5014104be03590ae81c717a45f540a1801e028437d812f077a0292050c629014204bc0a2812f02e218a413381c902e218a407140a181421b4433e40a18c5202840b880e3825e189c5d983bd178d02860b880a11f6a051c31480e319ba24fa071c12f0b92176c21f80e3048a1782071c6d108e61a3c48f833d0da211cc34880e31f6a117439483131f1612a20b8c171025e192c6274171825e192c7fe86d1083505ae263852282cf31443644147814230da055c471084e00d4055412f8c4e1b4407180a1025e18a40b3816b02e2051c4c941718da2038c09786291f6a02840b3816b023a30dc514416b930a20841ee8c9f1725059e0b38cdd175d059e66e8bc30b4236f45e041478f2a2082097c0e3001e02940978571138104be007810f994e0292050c6d108e61a4c0998377021e038c05089c1021e1b44239869302660ddc07181470142273c2b686270fe227aa050c12f028e043c071821502ce02844894167825e085408780e30c52059c0a08921216a341a0b3c0e3021e051c3148b87023a2c720b2c5711e0504be0a3810f025e038c0b288bf0e0e21e20b2c13f00861c1c550410f8da218a4087813308e61a442548145808634ac1de8b8a821f05140b28141027e043c3148627042a099c48a83691235043e29c810f0c52189c46181b10529059609786d108e61a4c09983771f6a02942b585a102ca01e40ba8a251e0505962d0856b0a5e04bc099856502e206e43658383052e3a1a0a2c6d108e61a4c0998377028a34ac0524145828204fc0a282150c4e043c3678d2b117905162008d2b11f904be7da8629028a05940978167028223c469588ec82cf05940a386291f6a059a097c165028e18a47da812f02cf29046958042825f18a410a8165028a3ed409f812f10d905960a3814501c63ed451e8141027e23bc10a8870828f1b442398691026612a20a2c6d108e604cc34884a91f6a1b44239869302660ddc4cf8fb50da211cc3498377133a1b3c31389a2825f04fc7da8d2b042a21ca096c8a513922d6c0f08a9a8253003c4fb4127827a026a092c0610091048609f87ca823f3664092811f024104966cc83d31755047e6cc811f0d56168409283c71f720f4c45b4125901a0f4c5764121824232ac5c641218c42047e406811f1a56092c33185a10d8e1c1c3248a630bfa2bfc1af88cc823f198c2d086c71956060208ec5a11b85046643f862110fe21e408c8d2b0135046e35683b50c4e005435e8472823318a443e4117876a003c00a41138c52099a087c8951132043c36883c50c522f6c133410f9102043c13386490d920f8443b410f8c522262080c42f045503e6096836681eb0e8c129405380a6089a078c03f223903be05f80e78c4e18941338b470193192412b40bf817e2c6c6558b2c817f2c9c2d78b3d0192289c05f8acf0006201c1af83b1165a167c6678014819303242d08b2c81932a9c54340bf950e203459640b7875a2082052c9e90c4e26f405b89e313c2029414789e6817b1b3c02140b78c4227a205ac7f10085029631489e881430504021409d9bb61ae46f6409b9576189c048cabb0c42024204bc5690fe102465598a850c522ae41478ab4811b1a04021408387c22c22040cc31122101fe09c891680f3217403c886510c6144c6fa8d3c80fb072c77a40798c52219a03ac8610dba21a2039c95107c2256a037c64900e501b615c8e3503a101a600789a680af02c413288d6809f00d4010826a80872dec0218adb0c52013a021c40100ae010c5ba40578c422dea027cb790da20a9c1e290788097080485840478b9e194449b404380862de43148b7a80872b6c7d08a9c80270e840bf812b08f100461b583068017015c7428011001601e2008c0571d0a01b40278f8d086a109c0258e7f002634e402380a109163a1c29484750085002e0238dd1002634e401e800b0106004474184e500d2012c73f84210dda17ac2d3849a80d301d402bc0111d06012c73f80131a72002c82081210dda17ac0db404f809639fc0098d3900da0044741800b09e213f47428e8920820484376859d02c9012e0238dd1002634e401e806d0022) (ReplayFast.packedGroup 6 0x2ac40968a4f0162307457840b1956204b452783eb025e2eb40408bab0162312c4c040b181de1b4c31c86c30162165c1a1902705460caa096c0ef025e2eb431c8081025a1b4c36181a1130202c41a19027016d0686077812d025e2eb45d586d30c721b0c55882b519f2277c17283a5193104be0d08ba1036e11540978054836f2eac324808103422e840618981036e171c49b8ab0836f2ac40d08ba10c7a06da0dec61b00aa0cd412541b7892e09140db412f973204bc3e941a59f5201520d0c081034a06820dbc00f20b6277a0d2c06f1755065e22180548317143c02a417b8ada01520afc44700a902d62228c6117550206040862901690206040812d95e23aec55840b5816a2abc0408ebb15dd02d6040812d016a29cc08f88fa825b02d420380550a2604b205ac08101363aec57340818102003c0af804f00aa02d447089ab014a062c0bd40b582be013c02a80a10ad202d40cb85db0c5206920cbc15f016a065c0db813d0282243c311890c836f2aa43118aae816b057c0278055014215a405a8197036e242c601809a836f015428980a10ad217120cbc04f032e010a05ac7f1016a2dac7e241a5921e2dc43cb8b9e82db160c050415f8c5205b402a81a5014215a41d88627036e16bc0df81c30f42057c0de41c3801e04e43e98126837f16bc414816f037b333c08b41b7917222c408c811f108d069600788e113560294314817b823e2772040c00f13be2ac41a8808102f605b400789df12222ac45cc811f175a18ec36983af18062dcc2d7900f199e209a0bdc17b175a2ac40d281b18c4a2e820d2c981001e30644ef417b9302003c4ef817b17422eac30d824b081a2ac20bdc24920b62ac20b6c16d02f62eac324800c8343003c4ef8e7b130105ee0b68bad034205ec0b68ba1034a0d0c31d816d1756187c8288651049506960b68d22834305b43128bac82f7003c4ef816d80aa003c0b6804f02f6272c367862713ad062e4e5862306d2275a0bdc16d02f6062c0cb80a10ad2189c4a5890c832f013c5b686230c322dc46958b6e831705ec0b6804f00aa025c314811d16e1025e02a8097014105ee0b6804f001e02944858a451006010a0b6c5af001e05b42d0817b1342065c03c417b82da16842d7817b031604e4475819782ea0f141598e168317168402a80a10ad23f1431488b882f717f461b886a82db003c052890b148a30e44584167890e01520acc48100a904d60f4816c81df16bc07781350d461a9c0ac8dfd1a0904d635186a71bfa1a8c353813482b31a8c3538f7c82af0df45c641539b42092a09ac5811995044e23f805481e32b2c3248ac881df1a8c80740c98ca20322073cbc10c922f0a064c64b178d02fe007813480ab05ec133816700aa196c683405580aa059c597405580aa02fc2f680c90c52307c4098ffc817f17b40bd8267102602fc1578fd901cd02fe02a85ed1026099c07780c90c4e02fc5448cc10cd1039e5688fa11515015607380bf02a61eac0ab80c918aa18a413381130c9619a43fb831f064e03c41f38ff500a9054e05f8d9302ae003c49480c90c52054c13341578192055c36883c50c5241e4133415792a6039c05f800f1281044e2e4864b0bea13a465840ef8192044c007815902ae03bc4d8864119c224a20acc0ef1372062c31f86fb02b202fa0c5c66320ee0322077c0ef0316055c0cb80c90226062c67080c90c4225947d08944832f39ec4a9418b8d7e0324232864104ce062c5898b310c42196c6df418b81921afc23282670c82062c6cc8b0c8317032435f846504ce056632482a482af1afc064815702b211943208b1304ce032405085691b222cc20acc15700061bec07380bf02b2055c5158ce912cd059e31080c882af059c0ab417b8c5203220b3c6c101920f145ed41598192055c310865b07621b040b34157822603265a381570192099a0abc00f138a05640ab896882b3003c4e28625017e09242b94157968e2a3c31d905b048a0d0430f82e70496055c0ac407f8136245c03f8fc3173101fe03f80a482bf1684275412f8aee2dca096c31d0ccd03fe1e28000819f0edc56040a795ca029c3108ade814f2b9405380cf159903c632585c915120a642fb40cf819e0a3c57140cf8c522b92053c62715b9014e34c805318e1024e3e280428027004c097408f8026443a043c01301e10016009800480e3004c88e405d8026411202bc013213d01560098740802f004c00b405180263f8a027c57f0141011631388b2806b18844ec40338a46384a010c00f008900662068018803f22ec462839d13f1007609980568033186c12540138026003c50e87bb0dfe1f7a009c8190a66023c049859880030d242008663030e18a43128001003200741bf8d03002637f42c581db1d86353c1c78393072e002c15681971d4e08cc18c4013838e061c09a85890066037400981da803b061c31480010032071c30f862506921b4c15981db0b16062c3bd81710e520a8418940198032007431287251a06071c30f83490da6104c39a86390c76007c18980350e5209fa00fc04f054209fa00cc1c706921b4c00e801904e21b0a00ec6a71bfa40fa00cc1c70c4a0064209863b00ba00b409a401984020ac41a482ad071a0e540e3861f0c4a100420982930e6a18e400c816903ba37f42c58db31cc63b0c0de8f04803309ec0e38019003a)) (q (ReplayFast.packedGroup 6 0x172c06440c380de020c3248936815b31dc206824a80e7069403980ad0d9101be0d2808300de25440788d9514fd01be0618165010601bc63b4083834a2c245658083080d06960fa800f034a274c0f3897703922a920f3c1a5001e274c312816503ce15420d2c1e7034907d60538cab15ed079e0fa81e7014d07ae31281ea83eb079c75d8aa483cf18940af8164838b169c2d78f34838703fc02a418983ca070c01941019a6a37cc0c48dce81b305e40e28dd8816f1334327805b03ce00cc23085af08560182058c16102e209da030c1c304ee05e402fcef31c82163c776404f8bd2017c310804e80bf018400786c10c82155c309404f8bd20edc0e386ad009e1a6c34e8098809f013c2f4828b016e0d8c4f986ad076e071c34f80ef05d20b2406c80ed0a5207d2027c28b0bd201841db81c70d5a01140588359073e017c080804f041628642b141f58c82134a0f8c99b0276262a0efcdb11c86077c6ed418d9c263bf40c68f8b1a9901b603682ac83df3b946a681131ddd07ae60c816483d323e40a08aa483c3085400f41db8086169c5f741c383863bda0ecc17b1f7d075e81d81c6811b023414441d582be3e9a0e8c64916d107361d689a883873bfc2c78e42837f2ebc6808af8836306c401941b7814a37fc65341b1814a03444fc4055891e01520d0c46900a9067623d805482fb145402a4179890601520b9c48500a905c6244805482df122c02a41698af6015209dc51300a9047623e80548213123402a41038aea015207fc46b00a903462b88054819f15dc02a405f885e017a062c00f01fd02de35680ce812318a4000408d8bb6040a03fd05702c901464d7805113ee000403f405180aa198c046805102ca31dc7f984910f9231846d389c9087e14140eb407f9d7626da028c6250047029405a89f680031b4c31d80010046011a000c00300a20004068858b0da618ec09d81691856011a028c63b0da600041e18dfd0b023334023400180060d0c369863b00a201fc80785af075a02dc0008ccf003e195c10c817d1476406203fc07f0da618ec048862502ca0d0c31d864520a231da048c0c5008d01fe028819d00fe0f0c427819d078625347c782fa80ff084c00f80510066000c312809100fe29d44d481e111e5024600189af012228340c888f881cf372402a40c98c36059205ac11d00a902b64cd86491331023604689f6810b0324073405182e2008e10a80850d7e0cf417680ad0212021435f833d05ce439c17680ad059a0b2c1c081c7068a01ac1798401081e086c011832f0ec638cc7b4911300a1021615181c704ba103c0118f9d00aa02147fc864f0799021619e80230d7e05e41748085188203b44f98763129a02d2028c4d900a105960198055062a2ed202fc54b00bd05867748ee30b1e38fa09ec17300a9049662c8856803b416c09e8245003903be0778124829303bc50040e381de038a04cc0ef013104b607784e6824703bc1bc40bd81de3d32058c0ef0ed50206077812280db03bc11e405381de1cba024c0ef0e69011e07786c2808b03bc350403581de345c02440338162189c0198035008a04b45774045806600d457480b1008a18845754045851e0152019c08100a601140c380b100da011c0018055017a29140ba80330a1e03fc5cb4033808a011c25780b100060f1407f8032817b16bc0228047095e000c02a80b10a1a16841e280ff056d01160408215008e02c402a8621116a1ef402240938cb20152023c0810162011c05082150b05011e05880811d9202f43138621078a085c3148149123e05840498aaf17522e94023897e8127072c0018053012605946588a4912f62e8c555834f18910596040805301623b24036912d0462191c5448e19049206fa0a4c0810d2e24f42d781cb018e0fbc0a483f882c305845c8409380a6024c4d0416180a62aa43838a46817b014c5198a930e0e2d5a029c0530162188405e8629174a02842b480550fa62e4a05ec0ef0162014c3148627014215a4368800f00aa02f45cf89dd02c205747a68b59195e2e5a0b0cd9312fd02f602980b10c4e18841d8800f00aa02042358d2b017a05847648c59103600542e186bf0766330a05ec0551a5602f40b0c0b10c4e2e42029c035016218a457781b115d634ac5734035801e014c058803500a602c431489dd0fee014c1f089aa812724ac37d8c4b1355023632486fa80a7315405886290162014c0468093076e06dc02a80b1172e16bc0b785711e0615fc1b48b708127014c04681b702c2102c191836b048a015404981651f523ddc0584165810210fc2228447169619ac4b840938c963164223809282c302c41db80810afe34a42d7843f0c42015462c8b9304620592046c0b1011a18a4526408d81623d8c6958a4480a706dc73d81d1038610040b081a1080202040e68de9038602c40298245011a0ed408b86bf038e0c94084405381621ab42008de903420ed4029811682c329140b0834f1f6107462fe81c2839b25e44068948838702c402281c31cf6214a0e1c0810596070c44e82c10231070e42981c3023207261f082d6838722dc45c86490f9201520dfc93902ea214a0dbc1a11d762aa20d8c6210161068631380b0825b18a405840b5842e0652058c05501622d6c09680b5174104be2228054825b18945d680b116b60154287861b02a502c60978bad0362) (q (ReplayFast.packedGroup 6 0x24fc4c4892f03222372017c001005a188401786270002008421f80a10afe15a4018885710aa03fc09d80548063000405080210a9a006c001857f0062260c496893b03222362018c43f006231644c2403182760acc0c1402f800200b4310801b014215fc2008063005e00d409c88fd1a56236a017c8571a562152016c0010c42008421f801b0142000c2bf8569005a1ab431380310c5242e4031802f00a201e408c8c19009100be02f804b005e01e2031c001014200843108f7f0a9a15fc6ed8c211bb202fc0bc80d31a29017e48d88e5183223da028c0010c4e028401086211efe153400d80030ad2100401a805100be04ec47e405f8002189c05080210a9a006c2bf85691992027473080bf027209243d1403580020284010854d0036000c2bf80a5027633240c180bf2046077c3cd402d8002189c000802d018a028400180210c423dfc00d857f006a017c031806913de03fc0ba82b31c21018e0318a5f0322246a031cce919ba04e4478405f814a295c6748bb2806b0004050802d0d62000c01086211efe15342a3801b0ad2100402888fd0276332477780351cc203fc471405180a204e46ed8dd919ba04ec1dd4051814a013609d85c4809704e4087402d800218a40008021005a1154050857f000601e4310843f005e0004050857f004210fc001807908aa1544024c05f117900be2a888ca805b0004050857f00361884010854d0a8e213c212800d045e00b41ec86b10c4e03bc3948283055a433c0ef402d9096213469588488047189c0004021800202842bf802105521ae400d86d10096106a010c0010142006c2bf86291182000431080a10d72006c001857f0152024a00dc001014215fc10b801b04de031c108902b2159006e00086d101421ae410b86290046209c3108021009200cc017801b005a159c2918529099602f425f80ed0e260b1420d8291053a018c0f2801980320582016c0010142008435c86210c52085c0248033012611c42a980931f3a079405881888037000431080a10d720084016801a805f000405086b10d7218a40118621004215fc05f80310037006c015802f01c20c346398bfd04b101267b287570125008e0008021014215fc34b8475042e075a010c001014215fc01088310d72085c03d81c68043000431480010bce188405086b10d721afc2a68c350a8e10fc001857f042e02fc03d82b3004201e4011804d067a0a44208804900a222f4465805f9a56231a028c24902490126293886f151221c2011c001014215fc35f854d186a02fc2f386b10a8e000c368803504b6195c0a44021800202842bf86b90d7e153461a80bf0566085c03d85e70c423dfc35885470006008c01080491a2a35240288101006a093c07c809880a3000405086b10d7209140268411052207cc00581a10009013600086d100da0c4a024c0010142153436881c7104e07b460880b70cee05aa011c0011a4a008c707811302e2384470986210acd008e6928c3d00430004050854d0c423dfc06c823b009205aa00fc5a114a5007600e801f1aae05bc78a401f823a044c6ad401d9e1e35540b98f08803309dc089805e802f188400040119e663cf40b98d6e801b18a4000c0330002005c2d38274800300042d38d97001a31dc11c861703a10006006861b0002003412580ff01ea15a40a5400d801a004475d809b01a20062006c00d1e8a004400cc14b00650046006801115ee3d1465340119d7631dc07f824b02ca31840ce861f1b4e2b2a006c00d002200cc00b8019181a296200cc5a7003e04ec53a8a6c802300cc2d380171596026c09d801e801b004400e8c770c82003400b861b02ca0d74630812f0031007600680170c3600740b2401f81a216f2008c01700220d74019801700220eb429185a70b5e3bfa008c00d0c36005c61183ad002200842c4839d19990046006801705020eb400f8c77001e0cf402881650022091413c82eb055e070473883dd0e6603c200fc165002e007600e898b03e2039a00ec017001e39ec011401981ce2d7200bc61f001b092c63b86510019000600781b7002e000404d81e915322a92000c35100020db400b90da8003005c6558001023e242200bc001003a026c0de801703c2059400e8aa500322a6c224809b0af232ca00cc019003a2a9400b833d059a091410a8ecd003d007600c801d002e08540008663003e1e7c02181571b7e2d5200cc04d00e631dc03780010cc6013400c81f080e7186c0a9800080df0004552809b019e04ec80485bc809b01340b2824912ee32ac4c54001802e16d4000807300de25dc0f58aa480e701cc00b800f039a003c4d780170b6a00044988c4b18ed01ce2da861f0106092c03f8072810718942da4073802e16d43128165001e01bc4e9800112ee09246fe85811cc501be6fe85b50c4a07540b24017834a01bc00b8b8f02521fec0ec404d86d6059200bc073002e003c03788ff03b1005e0378073002e003c0d8401798ee020c324814106e21b241f083e50fe61f5465f813706a60b8c342804d0c6a1084607801720861d245e981e3039e1b1a041cc77026223e2039caa51d76029a037c06f010601cc55280ad0496062c0cb817b038502b6064817b195101ce75d807280df01cc0378ebb153501ce037808315b231dc7118af680df003c0378073003a0142039cc7700de020c03980ad0186) (ReplayFast.packedGroup 6 0xcc0068f61002e01542d38ef2800b005c02a8ef0800300345fe8001030e005c013801f0336069c15482a3052e00147618ddd01fa109c70a8027002e00340038ef10e3a182c26e8edb0b7e0a147534005804e056400b801f052e002c00081a70336061c00680050e3a182c04480bf1d4638443d68dd88113005c213400582b2059c00b801f052e002c15182a90002069c0cd80890122061c011806d011e015437481111bae3b547078e5d083a0012047c0bf05fe02fc7088ef51bb23afc1c181f709c2023a048c0010046005c006800f01061b045fe8027003e041c89081a705520a8c14b83990cea0f744dd871d09520b9c20380730122059c067835b00c5024616a8ffb0089007e00f8d4f02e205e477385b31de1007e0b3810902b2351c2d98d488023026c1cc4001802e003400784270186031405280ab1eea182400880dd040207fc0008099050616fc7818755003d00460488010818b3dd40618017084e03140838011802200ca062cf750066004403d903b092500462d3801080533f4401440c3801a2ff2047c0fd011d02fe76b81591db5026604c80be8183030c060810902b2355a061cd591e2605cc78f40c19ab605e478a40bf827a0a8c011813d0556009c14b800d039602fc00381591dc102fe0e5819d02ce01a479b40bb82f6034402140998046441a008c011013235ac0ac8d70813304240bc8f34812f025c0af8098816f04442d9853508ed000e00181be816b000c0a840b180060942056c003187502ae0018ea08003046c00040a9800603a2053c00304c5029600180e48143000c442409f8006058a04ec0031925026e00190d88133000c4a14097800602ea04ac0031bd10246001908c811b000c103408b800638ea042cd290001020e632800081031adc000407f8d660002039c003014d01be0018ad680db000c1fb406780062bf2031c00315e5016e001888880b3000c4414053800626d2027c003110d0116001895880831ad4000403f8afe000201bc3c9000100ae00180c08053000c3e8402780023324007804500c615fc0138067005218a4036805b03de1ad431380d5220e41ec029804e8053009c02c800100da3b0401b802900160bcc013804500c615fc01586210f52109c3ab8ee509b23bfc020807100c601140fc803e80cf009c151800100da019c013804500c615fc664800f0d62188431384270126038c87b8bd680db0a740134067800613647608067013e3b62033c0370052002c179806b00c60114015806700ae098401f406780c601140fb803f833e384a01bc063008a06d416840298516009e000862900020114031857f0c42189c013829f1efe019c78040278002000c01b826d00b6018c7308d4d007e0ab40148ef7008a15fc77780930846067c0d5810d004e384c6ed829b000a3b62033c0691dc9016e03181b5008900a602280631cc200dc114826d002e00a40da82ac80530004001804500c63e74777857f0056189c1548d4d0126193c22e8db1095e056c3c082cb0dda0c2c81480291e0100de00582970002398402280630afe00ac6a680670d620a4431086271d820b4486286ed0dde17ac824806d1dde024c012845d220e12bc3ce8db1012a016c32780371dee1074271849d00de072c204833880df09f416481cb067101b66648bf51f3a02ac0918f011dee09f4112838d05ee207470981f71db1018e00086210002018c02a862900da01bc7808f7f1dca189c034406f89fe197a036c0ed084d01a6042815f0301018e7778efd02e63534022819b0aba384a022c00100c63bf400b80451dde05cc08e8d4d1dca31d403d82a91b6218a414b82a304423b040058e61029a3c02022c0170089009e00084251a9a0774664802b0d6a189c22e84af00d2009c6d84069899a011a031c017008a3bbc2b4802b01fe171445f405f817a0232022c02b0eae0662015c00f030e332402f802b047606340228f9d03de0af430380010d6217940404045800600ac02f823b030e087c71d8f75031100ae001800103fe017c6a68cc9030e064c0bf82b31bb600ac09583650d5a063c0228efd196e087c0a7811680c30a5c005405f800600040c3908d0402080c77f86290c4203947f240559efe116a01ac003043d00b61da8000800700041e28001000600d402180a10ad2013400080230006003401a8043002e00b43688b871702437c6c983dd104225d201ac001014215a42978ca7000202842b480350a7d014672e843f1a6a01440b885671cc100d601a802d00061004021814111f9006600c803280a3397c72e81131a69012e2b481d48093057c62c403580020854001816c806303fc62f402d801a000401680a10ad2003c0528023009a27b2016c00d001e029405a8001001e000c04b89d0804334540bc8dd880371afc0e38cc918ea022c08580b2800700041e280010142008400d857f002e3dfc0018c75020a00b462981a90986035c2d89013005f0184019402d8002000c010801b0da200bc32b828c800700040508021002e3dfc00d857f0da2000c048802d005e195c34a90a310423e3c21280cb04021d8c01981d300c100be0ae8000805b0004050857f00362302001c001014215fc001801b001a2302001c00100360284001857f005a00bc018862900c62164497813911b900c600080a10afe00c431488588063000400d8003018a)))) (q (q (ReplayFast.packedGroup 5 0x61c1bf8013055234d46a98291001608a418082730e763e240cf80188037132c023401980060dfc69283990a9e0c240468d308027000c0008007030e0dfc0098d531d8e3c1c73381a3035e38646f081770e423fd414c80608027008c00180131aa20ab400a83930d8a351200ac00d0002001c01f8d25002a01a46a340159efe15846a44013800e06d400040078046000c00785af0066025400a85a7199d000e0008003033e0acc001c023001a000c00b80010ad2004c00c800703aa015c6768bb28033004c00085690b4200c40258d0114b5004e0008569002601340ea80668027012c0314003801a000c0398043000215a42d0804d192e2902001c0170002003c01f801300f2003400f80410052006400188cf117e04ec73d801b00d5006601480191a0233b4461402990e621c4695886c8033013c02d8d2b00b1004e000803f002e003c0458029084e020c00986071f16024a009c027000200fc0458427006a077401580d9001a02940428c75084a00640098da8810b326c1ff86c51aa5020e000803f001a029a035c0bd10ad012e025800080af0754528401f800200fc1164013833a38446d68ef303ee03dc3a184df052e1be4009800a80333b540ce8ed6802317246d08c590a0a10fc67784670279001e0ea8bae800b01cc68d84a88003005c006800101da001c04186c10022021400c8005003e015c08483b31de10016019800101da001c008809d001e00340028083010a1b0400c8027099201ac0dd90a703b501ae0f681331ee2049a00cc09d01b601ac0ca80271ec213bc27880b3015e31ac00c4085800203b40038011000a008c006852308ba009c035c06b02ce04246a3406b9dce05c46a74011852e44840084007802e00340e5800700021c4c0028023002e003404284f100d201ac04b811d1e31021600380010e2600140118017001a009c0b3806b812e01a47934007800a02ec00340579efe3522003cee700021c4c76d80ed002e008c00291070506002c17f806b004a022c0c384d901d600347bf81851de238542df81f704c2050c02b85af02fa40340668026800b0014000800d000e022c04e805d10f602140448027003e0a5c89086748113148c2648a18803f05640bc8d4e800f000406f8007003e017604581550139007e0dc808a800f00043898005002e015407080231f160aa4151814709261ca404e82cd016a286405f86eb004d001600f8005000e04240b3801700aa000426c80db1dc2352403d8f8b05520a5c0c3819b1bb212a475f800b0cea384408a80fd05e61c4c02e81f71dad007e00280070212005c02a800106fe1c4c06f8e111a920a5c84c4007804e) (q (ReplayFast.packedGroup 4 0x6403d401b802e124c02e85af016e02e2002c003000a1944325800d14d10016007801b000a192c006805280370014007800700f20f8c0ba810301fe0e12002cc5500360194004852d000a006c325815f004205a400f40218a8a04fc00fc007001a016a00dc64b0036008c006806680370d3c325800d0046001c1f18fb1119500060d68000803306cc000401585560002009c0810001002e03f800080131edc0004007806e0002001c02d0003005c003800d0016004c004802702f200547bf807d000e002c0118013001200547bf85af004e1384001800102f2384407d803f030e0dfc77981f90032006c36f80711c820bf40568ea280370094883802702f201dc0078039007a00ec23189db004236b409a802e8033009c27080fb02f2061c001905f1dae0a2c18180871cbd005601380fb02e2000c03b81870126383c213829f0eae13647758ee9016207e482f8ed505160c0c043805080130004003800b0082002400681870ace148c00a801f0036006200fc523095e00ec07987810dde412405181dd015100666d581131b5900560008041001205ac02340138002067c003400b8b5e0004003800b002635440cf8bf50575004e001800d000e00040d18297073202c438e400b80160a8c0038d511aa6008c00a819f0001002e0018001000e) (ReplayFast.packedGroup 3 0x1ba002c00519b10066008800d0031004600e80110035007600080110012005400583ed0026008c0018007036201d4454824918b2017c42840118012005400881b1000a008c00e80031f423364502401d80021a04039400b801a002c0b48019001605a400dc0230006001c02480a10fed006600180070d1621ca005c001001a0512000c0030002437c0008017016a0344005803f00aa0714019400b8002034400b80b501163dd421380091c0200ca000c09f003201b4004800b003611dc24986970d3e04b4000401b801201b43a28007162200347b080b88003000400e401980da002400b80df0036015405c80c10b62))) (q (ReplayFast.packedGroup 2 0x403980050362005c0038681009d00160008023000606c40048013001a005400583ed0022001452f8a410b92057c6218783146a02f449f40058022002400a800b07da0034009802303620064002806719d202f40224019800206c400c8011001a008c00d86811701006e0008011001a172400280731886) (q (ReplayFast.packedGroup 1 0x8c00b8007000a00240018c550001001e00180070362001400588c71cd2296a005c007036200140af800b024221c2005cc55001100060008a3c8013) (ReplayFast.packedGroup 0 0x1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37304 : (runProg 6 (evenMask 217) (s37304,get4 s37304 0) p37304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h100 h107 h109 h110 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s37304 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4474 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 (R u71 Z739 71) 80),(R (R Z5423 u93 93) u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1606,Z6048,Z1606,Z1606⟩,⟨(R u116 Z2646 116),Z7223,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4826 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z952 84),(R (R Z5521 u93 93) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1823,Z6408,Z1823,Z1823⟩,⟨Z2928,(R Z7590 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4999 u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1148 7),Z5644,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6680,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3378,(R Z7762 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z5290 u60 60) u109 109),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1352,Z5776,Z1352,Z1352⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6892,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4632 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u80 Z808 80) u112 112),(R Z5441 u60 60),(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,⟨(R u1 Z1666 1),(R Z6132 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7265,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z268,Z4853,Z268,Z268⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5546 u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1897,Z6472,Z1897,Z1897⟩,⟨(R u121 Z2964 121),(R Z7644 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z418 65),Z5048,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1196,(R Z5669 u100 100),Z1196,Z1196⟩,⟨Z2072,Z6751,Z2072,Z2072⟩,⟨Z3428,Z7788,Z3428,Z3428⟩⟩,⟨⟨Z580,(R Z5319 u109 109),Z580,Z580⟩,⟨Z1392,(R (R Z5826 u60 60) u109 109),Z1392,Z1392⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z6972 u28 28),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4716 u60 60) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z5470,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1718,Z6202,Z1718,Z1718⟩,⟨(R u126 Z2818 126),(R Z7355 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4885 u112 112) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1070 u93 93),(R (R Z5577 u93 93) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1954,(R Z6542 u28 28),Z1954,Z1954⟩,⟨(R u126 Z3201 126),(R Z7692 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z459,(R Z5220 u60 60),Z459,Z459⟩,⟨(R u84 Z1221 84),(R Z5699 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6814,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3517,Z7850,Z3517,Z3517⟩⟩,⟨⟨Z609,(R Z5358 u100 100),Z609,Z609⟩,⟨(R u84 Z1435 84),(R Z5853 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z7018,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z905 84),(R Z5497 u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1761 u100 100),Z6272,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7526 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4944 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1118,(R Z5613 u117 117),Z1118,Z1118⟩,⟨(R u7 Z1987 7),Z6602,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3322,(R Z7741 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z485,(R (R Z5250 u100 100) u109 109),Z485,Z485⟩,⟨(R u121 Z1271 121),(R Z5741 u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2207 43),Z6856,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3642⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z5397 u112 112),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1557 63),Z5984,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7136 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4494 u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z746 71),(R (R Z5427 u93 93) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R Z6064 u28 28),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2652,Z7243,Z2652,Z2652⟩⟩,⟨⟨(R u84 Z181 84),Z4835,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z999 84),(R (R Z5527 u93 93) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1831,Z6420,Z1831,Z1831⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z7594 u28 28),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5019 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R Z5650 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2035,Z6700,Z2035,Z2035⟩,⟨Z3385,Z7769,Z3385,Z3385⟩⟩,⟨⟨Z548,(R Z5295 u112 112),Z548,Z548⟩,⟨Z1373,(R Z5781 u60 60),Z1373,Z1373⟩,⟨(R (R (R Z2293 u100 100) u107 107) u112 112),Z6896,(R (R (R Z2293 u100 100) u107 107) u112 112),(R (R (R Z2293 u100 100) u107 107) u112 112)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4640 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R Z5449 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1678 1),Z6152,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7273,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z288,Z4862,Z288,Z288⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5560 u93 93) u109 109),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6492,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7649 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5196 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),(R (R Z5684 u100 100) u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6757,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3446,Z7795,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z584 80),(R Z5325 u60 60),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1423,(R (R Z5832 u109 109) u117 117),Z1423,Z1423⟩,⟨(R u63 Z2415 63),Z6988,(R u63 Z2415 63),(R u63 Z2415 63)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4744 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,(R Z5483 u109 109),Z882,Z882⟩,⟨Z1729,Z6216,Z1729,Z1729⟩,⟨(R u63 Z2827 63),(R Z7361 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4890 u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5582 u60 60) u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1963,(R Z6552 u28 28),Z1963,Z1963⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z7698,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z469,(R (R Z5227 u93 93) u109 109),Z469,Z469⟩,⟨(R u84 Z1226 84),(R (R Z5705 u60 60) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2166,(R Z6841 u28 28),Z2166,Z2166⟩,Z3524⟩,⟨⟨Z620,(R Z5371 u60 60),Z620,Z620⟩,⟨(R u84 Z1440 84),(R (R Z5858 u60 60) u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2509 57),Z7045,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,(R Z5503 u117 117),Z910,Z910⟩,⟨(R u43 Z1767 43),Z6292,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7532,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z330 71),Z4956,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1126 u94 94),(R Z5626 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),Z6614,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,(R Z7745 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z489,(R (R Z5256 u60 60) u100 100),Z489,Z489⟩,⟨Z1288,(R Z5750 u60 60),Z1288,Z1288⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,Z3651⟩,⟨⟨Z683,(R (R Z5401 u60 60) u112 112),Z683,Z683⟩,⟨Z1564,Z5996,Z1564,Z1564⟩,⟨(R u116 Z2602 116),Z7154,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4524 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z787 80),Z5432,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u80 Z1640 80),Z6084,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2658,(R Z7250 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4842 u100 100) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5532 u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1871,Z6436,Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z7607,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5034 u60 60) u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z5658 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z6724,Z2044,Z2044⟩,⟨Z3412,Z7775,Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),(R Z5303 u117 117),(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1381,(R (R Z5817 u109 109) u112 112),Z1381,Z1381⟩,⟨Z2313,Z6910,Z2313,Z2313⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4655 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z830 1),Z5454,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1695 65),Z6172,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,Z7289,Z2735,Z2735⟩⟩,⟨⟨Z293,(R (R Z4876 u109 109) u112 112),Z293,Z293⟩,⟨Z1025,(R (R (R Z5564 u60 60) u93 93) u109 109),Z1025,Z1025⟩,⟨Z1925,Z6508,Z1925,Z1925⟩,⟨(R u116 Z3105 116),Z7656,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z436,(R Z5206 u60 60),Z436,Z436⟩,⟨(R Z1207 u20 20),(R (R (R Z5689 u100 100) u112 112) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2089 57),(R Z6769 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3491,Z7823,Z3491,Z3491⟩⟩,⟨⟨Z588,(R Z5340 u100 100),Z588,Z588⟩,⟨Z1427,(R (R Z5839 u112 112) u117 117),Z1427,Z1427⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),(R Z6996 u28 28),(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),(R Z5488 u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1744,Z6240,Z1744,Z1744⟩,⟨(R u63 Z2836 63),(R Z7502 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4896 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R (R Z5594 u100 100) u117 117),Z1082,Z1082⟩,⟨(R Z1972 u110 110),(R Z6568 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3303 126),Z7723,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z476,(R (R Z5233 u60 60) u93 93),Z476,Z476⟩,⟨(R u57 Z1242 57),(R Z5713 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u110 110),(R Z6845 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3550⟩,⟨⟨Z626,Z5379,Z626,Z626⟩,⟨Z1461,(R (R Z5869 u60 60) u117 117),Z1461,Z1461⟩,⟨(R u121 Z2541 121),(R Z7097 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4808,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,(R Z5511 u93 93),Z935,Z935⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6364 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 Z2910 116),Z7547,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z334,Z4963,Z334,Z334⟩,⟨(R u7 Z1132 7),(R (R Z5630 u60 60) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z6636,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3353,(R Z7750 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z493,(R Z5269 u109 109),Z493,Z493⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5765 u109 109),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2247 43),Z6878,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3668⟩,⟨⟨(R u7 Z716 7),(R Z5410 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1584,Z6012,Z1584,Z1584⟩,⟨Z2629,Z7181,Z2629,Z2629⟩,(R Z4412 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4623 u109 109) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z801 80),Z5437,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u80 Z1652 80),Z6108,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2694 116),(R Z7256 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4847 u60 60) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5539 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1888,(R Z6456 u28 28),Z1888,Z1888⟩,⟨(R u121 Z2960 121),Z7623,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),Z5042,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,(R (R Z5665 u100 100) u112 112),Z1177,Z1177⟩,⟨Z2053,Z6741,Z2053,Z2053⟩,⟨Z3418,Z7781,Z3418,Z3418⟩⟩,⟨⟨Z576,(R (R Z5308 u60 60) u117 117),Z576,Z576⟩,⟨Z1388,(R (R (R Z5821 u60 60) u109 109) u112 112),Z1388,Z1388⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6920,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4042 u60 60)⟩⟩,⟨⟨⟨Z35,(R Z4693 u117 117),Z35,Z35⟩,⟨(R u65 Z849 65),(R Z5465 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z6192,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2812 126),(R Z7322 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z297,(R Z4880 u109 109),Z297,Z297⟩,⟨Z1044,(R (R Z5569 u93 93) u112 112),Z1044,Z1044⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6524,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z3117 116),Z7679,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z452,(R Z5214 u109 109),Z452,Z452⟩,⟨(R u84 Z1213 84),(R (R Z5694 u100 100) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,(R Z6808 u28 28),Z2136,Z2136⟩,⟨Z3501,Z7831,Z3501,Z3501⟩⟩,⟨⟨Z596,(R Z5352 u100 100),Z596,Z596⟩,⟨(R u84 Z1431 84),(R (R Z5845 u60 60) u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z7005,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4781,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),(R (R Z5492 u60 60) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1757,(R Z6256 u28 28),Z1757,Z1757⟩,⟨(R (R Z2872 u117 117) u127 127),Z7518,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4931,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1106,(R Z5606 u60 60),Z1106,Z1106⟩,⟨Z1977,Z6584,Z1977,Z1977⟩,⟨Z3318,(R Z7736 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z481,Z5244,Z481,Z481⟩,⟨(R u57 Z1253 57),(R Z5729 u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u43 Z2194 43),Z6851,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3635⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5392 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5964,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2556 u117 117),(R Z7130 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4376 u93 93) u100 100)⟩⟩,⟨⟨⟨Z156,(R Z4821 u93 93),Z156,Z156⟩,⟨Z943,(R Z5516 u93 93),Z943,Z943⟩,⟨(R Z1817 u107 107),Z6384,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2917 116),(R Z7578 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4977 u60 60) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5638,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z6656,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3372,(R Z7755 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z522,(R (R Z5285 u109 109) u112 112),Z522,Z522⟩,⟨Z1338,(R Z5771 u112 112),Z1338,Z1338⟩,⟨Z2255,Z6888,Z2255,Z2255⟩,Z3691⟩,⟨⟨(R u7 Z723 7),(R Z5418 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6030,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2640 116),Z7211,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4456 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4486 u100 100) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 (R u71 Z740 71) 80),(R (R Z5424 u93 93) u112 112),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),Z6052,(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,⟨(R u116 Z2647 116),(R Z7228 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4831 u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z969,(R (R (R Z5524 u93 93) u100 100) u109 109),Z969,Z969⟩,⟨Z1825,(R Z6410 u28 28),Z1825,Z1825⟩,⟨(R u57 Z2945 57),(R Z7591 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5000 u60 60) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R Z5645 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2024,Z6688,Z2024,Z2024⟩,⟨Z3380,(R Z7763 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z544 u107 107),(R Z5292 u112 112),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1358,(R Z5777 u60 60),Z1358,Z1358⟩,⟨(R (R (R Z2290 u100 100) u107 107) u112 112),Z6893,(R (R (R Z2290 u100 100) u107 107) u112 112),(R (R (R Z2290 u100 100) u107 107) u112 112)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4633 u109 109) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u80 Z809 80) u112 112),(R Z5444 u100 100),(R (R u80 Z809 80) u112 112),(R (R u80 Z809 80) u112 112)⟩,⟨(R u1 Z1672 1),Z6136,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2703 116),Z7267,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z269,Z4856,Z269,Z269⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5548 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1898,Z6476,Z1898,Z1898⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7645 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5049 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1197,(R (R Z5670 u60 60) u100 100),Z1197,Z1197⟩,⟨(R (R Z2077 u100 100) u112 112),Z6753,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨Z3441,Z7790,Z3441,Z3441⟩⟩,⟨⟨Z581,Z5321,Z581,Z581⟩,⟨Z1393,(R (R Z5828 u109 109) u117 117),Z1393,Z1393⟩,⟨(R u43 Z2408 43),Z6978,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4722 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,(R Z5471 u60 60),Z859,Z859⟩,⟨Z1723,Z6204,Z1723,Z1723⟩,⟨(R Z2821 u117 117),(R Z7357 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4886 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1072 u117 117),(R Z5578 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1957,(R Z6544 u28 28),Z1957,Z1957⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7693 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z461,(R Z5222 u93 93),Z461,Z461⟩,⟨Z1223,(R (R Z5700 u60 60) u100 100),Z1223,Z1223⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6835,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨Z612,(R (R Z5359 u100 100) u117 117),Z612,Z612⟩,⟨(R u84 Z1437 84),Z5854,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2479 u16 16) u64 64) u176 176),Z7019,(R (R (R Z2479 u16 16) u64 64) u176 176),(R (R (R Z2479 u16 16) u64 64) u176 176)⟩,Z4328⟩⟩,⟨⟨⟨Z87,(R Z4792 u112 112),Z87,Z87⟩,⟨(R u84 Z906 84),(R Z5499 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1762 u100 100),Z6276,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2878,(R Z7527 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z327 71),Z4947,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1121,Z5614,Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z6604,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3323,(R Z7742 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z486,(R (R Z5251 u100 100) u112 112),Z486,Z486⟩,⟨(R u121 Z1276 121),(R Z5743 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),Z6858,(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,Z3644⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5398 u112 112),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1560 63),Z5988,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7142,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4396 u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4498 u100 100) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z748 71),(R Z5428 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6068,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2655,Z7244,Z2655,Z2655⟩⟩,⟨⟨(R Z189 u100 100),(R Z4838 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1833,Z6424,Z1833,Z1833⟩,⟨(R u121 Z2950 121),(R Z7596 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5029 u109 109) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),(R Z5653 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,Z6708,Z2036,Z2036⟩,⟨Z3386,Z7770,Z3386,Z3386⟩⟩,⟨⟨Z550,(R (R Z5296 u60 60) u112 112),Z550,Z550⟩,⟨Z1375,(R Z5783 u117 117),Z1375,Z1375⟩,⟨(R (R Z2294 u100 100) u112 112),Z6897,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4644 u60 60) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R (R Z5450 u100 100) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z6156,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7274,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z289,(R Z4864 u117 117),Z289,Z289⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5561 u93 93) u109 109),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6496 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z3046 121),(R Z7651 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5200 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1204 u20 20),(R (R (R Z5685 u60 60) u100 100) u109 109),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2082 u100 100) u112 112),Z6759,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3447,Z7798,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z585 80),(R (R Z5332 u93 93) u109 109),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1424,(R (R (R Z5833 u60 60) u109 109) u117 117),Z1424,Z1424⟩,⟨(R u63 Z2417 63),(R Z6993 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,(R Z4205 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4746,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),(R (R Z5484 u109 109) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1734,Z6220,Z1734,Z1734⟩,⟨(R u63 Z2830 63),Z7367,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4891,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R (R Z5584 u60 60) u93 93),Z1076,Z1076⟩,⟨Z1966,(R Z6554 u28 28),Z1966,Z1966⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z7701,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z470,(R Z5229 u93 93),Z470,Z470⟩,⟨Z1232,(R Z5709 u109 109),Z1232,Z1232⟩,⟨Z2171,(R Z6842 u28 28),Z2171,Z2171⟩,Z3545⟩,⟨⟨Z621,(R Z5374 u109 109),Z621,Z621⟩,⟨Z1443,(R Z5863 u117 117),Z1443,Z1443⟩,⟨(R u57 Z2512 57),Z7083,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4805 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R (R Z5504 u60 60) u117 117),Z915,Z915⟩,⟨(R u43 Z1773 43),Z6352,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7534,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4958 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1127 u94 94),(R Z5627 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),Z6620,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3328,(R Z7747 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z490,Z5258,Z490,Z490⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5761 u109 109) u112 112),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2243 43),Z6866,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3661⟩,⟨⟨(R u80 Z689 80),Z5403,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u63 Z1566 63),Z6000,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2611,Z7158,Z2611,Z2611⟩,(R (R Z4406 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4562 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z790 80),Z5433,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u80 Z1642 80),Z6092,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2659,(R Z7252 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4843 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z5534 u93 93) u109 109),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1876,Z6440,Z1876,Z1876⟩,⟨(R u121 Z2957 121),Z7608,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z5037 u112 112),Z387,Z387⟩,⟨(R u71 Z1172 71),(R (R Z5659 u100 100) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,Z6727,Z2047,Z2047⟩,⟨Z3413,Z7777,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z573 80),Z5304,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1384,(R (R Z5818 u109 109) u112 112),Z1384,Z1384⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6912,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4666 u60 60) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z5456 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z6180,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2738,Z7291,Z2738,Z2738⟩⟩,⟨⟨Z294,(R Z4877 u109 109),Z294,Z294⟩,⟨Z1027,(R (R Z5566 u93 93) u112 112),Z1027,Z1027⟩,⟨Z1928,Z6512,Z1928,Z1928⟩,⟨(R u116 Z3106 116),Z7657,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z440,(R Z5208 u93 93),Z440,Z440⟩,⟨(R Z1208 u20 20),(R (R Z5690 u100 100) u112 112),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6772,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3495,Z7824,Z3495,Z3495⟩⟩,⟨⟨(R u80 Z589 80),(R Z5348 u117 117),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u84 Z1428 84),(R Z5840 u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),(R Z6997 u28 28),(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4776 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),(R Z5489 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1746,Z6244,Z1746,Z1746⟩,⟨(R u63 Z2839 63),Z7505,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4899 u60 60) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,(R (R Z5596 u60 60) u100 100),Z1088,Z1088⟩,⟨(R Z1974 u110 110),Z6572,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3305 126),Z7727,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z478,(R Z5235 u100 100),Z478,Z478⟩,⟨(R u57 Z1244 57),Z5714,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2186,(R Z6847 u28 28),Z2186,Z2186⟩,Z3608⟩,⟨⟨(R Z646 u93 93),(R Z5380 u60 60),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1464,Z5956,Z1464,Z1464⟩,⟨(R u121 Z2542 121),Z7107,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4358⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4810,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),(R (R Z5513 u93 93) u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1814 u100 100),Z6368,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2911 116),Z7548,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4964 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5632 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z6638,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3355,(R Z7751 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z499,Z5271,Z499,Z499⟩,⟨Z1317,(R (R Z5766 u60 60) u109 109),Z1317,Z1317⟩,⟨(R u43 Z2249 43),Z6884,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3670⟩,⟨⟨(R u7 Z719 7),(R Z5412 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1585,Z6016,Z1585,Z1585⟩,⟨Z2632,(R Z7205 u28 28),Z2632,Z2632⟩,(R (R Z4413 u60 60) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4624 u109 109) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z805 80),Z5438,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1654 u94 94),Z6120,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7258,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4849,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5540 u60 60) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1893,Z6460,Z1893,Z1893⟩,⟨(R u121 Z2961 121),Z7627,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z404 1),Z5044,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1182,(R Z5666 u100 100),Z1182,Z1182⟩,⟨Z2054,Z6743,Z2054,Z2054⟩,⟨Z3422,Z7783,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z577 80),(R Z5310 u60 60),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1389,(R Z5823 u109 109),Z1389,Z1389⟩,⟨Z2401,Z6955,Z2401,Z2401⟩,Z4060⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4698,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z5467,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z6194 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2813 126),Z7332,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z298,(R (R Z4881 u60 60) u109 109),Z298,Z298⟩,⟨Z1046,(R (R (R Z5570 u60 60) u93 93) u112 112),Z1046,Z1046⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6532,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z3120,Z7682,Z3120,Z3120⟩⟩,⟨⟨Z453,Z5216,Z453,Z453⟩,⟨Z1217,(R Z5695 u100 100),Z1217,Z1217⟩,⟨Z2151,Z6810,Z2151,Z2151⟩,⟨Z3503,Z7834,Z3503,Z3503⟩⟩,⟨⟨Z599,(R Z5353 u100 100),Z599,Z599⟩,⟨Z1432,(R (R Z5847 u112 112) u117 117),Z1432,Z1432⟩,⟨Z2459,Z7006,Z2459,Z2459⟩,(R Z4283 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4782 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),Z5494,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1758,Z6260,Z1758,Z1758⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7522 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4932,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R Z5610 u112 112),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z6588,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3319,(R Z7737 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z482,(R Z5245 u60 60),Z482,Z482⟩,⟨(R u57 Z1254 57),(R (R Z5730 u60 60) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u43 Z2196 43),Z6852,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3637⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5393 u109 109) u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5968,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2560,(R Z7132 u28 28),Z2560,Z2560⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨Z159,(R (R Z4822 u93 93) u117 117),Z159,Z159⟩,⟨(R u84 Z945 84),(R (R Z5517 u93 93) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1819,Z6392,Z1819,Z1819⟩,⟨(R u116 Z2921 116),Z7581,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4983 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z5639 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6664,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3373,(R Z7756 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z525,(R Z5287 u109 109),Z525,Z525⟩,⟨(R Z1339 u94 94),(R (R Z5772 u60 60) u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2257,Z6889,Z2257,Z2257⟩,Z3696⟩,⟨⟨(R u7 Z725 7),(R (R Z5419 u93 93) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6032,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2642 116),(R Z7217 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4462 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4490 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R Z5425 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6056,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2649 116),Z7231,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z166 u20 20),Z4832,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z997 84),(R (R (R Z5525 u93 93) u100 100) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1827,(R Z6412 u28 28),Z1827,Z1827⟩,⟨(R u57 Z2946 57),(R Z7592 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5010 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z5647 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z6690,Z2030,Z2030⟩,⟨Z3382,(R Z7765 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z545 u107 107),(R Z5293 u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z5779 u117 117),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R (R Z2291 u107 107) u112 112),Z6894,(R (R Z2291 u107 107) u112 112),(R (R Z2291 u107 107) u112 112)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4634 u109 109) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u80 Z810 80) u112 112),(R (R Z5447 u100 100) u112 112),(R (R u80 Z810 80) u112 112),(R (R u80 Z810 80) u112 112)⟩,⟨(R u1 Z1674 1),Z6144,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7268,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z270,(R Z4857 u60 60),Z270,Z270⟩,⟨(R u84 Z1013 84),(R (R Z5549 u60 60) u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1919 u109 109),Z6480,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7647 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5052 u60 60) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1198,(R (R (R Z5680 u100 100) u109 109) u112 112),Z1198,Z1198⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6754 u28 28),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3443,Z7791,Z3443,Z3443⟩⟩,⟨⟨Z582,(R Z5323 u117 117),Z582,Z582⟩,⟨Z1421,(R Z5829 u109 109),Z1421,Z1421⟩,⟨(R u63 Z2411 63),(R Z6982 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,(R Z4116 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4724 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R (R Z5481 u109 109) u112 112),Z864,Z864⟩,⟨Z1724,Z6208,Z1724,Z1724⟩,⟨Z2825,(R Z7358 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4887 u60 60) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5579 u60 60) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1960,(R Z6548 u28 28),Z1960,Z1960⟩,⟨(R u63 Z3231 63),(R Z7694 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z462,(R (R Z5223 u93 93) u100 100),Z462,Z462⟩,⟨Z1224,(R (R Z5702 u100 100) u117 117),Z1224,Z1224⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6839 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨Z615,(R (R Z5361 u60 60) u100 100),Z615,Z615⟩,⟨(R u84 Z1438 84),(R Z5855 u60 60),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z7027,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨Z88,Z4796,Z88,Z88⟩,⟨Z908,Z5500,Z908,Z908⟩,⟨(R Z1764 u100 100),Z6280,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2888,(R Z7528 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z328 71),Z4949,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),(R Z5615 u60 60),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),Z6608,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3324,(R Z7743 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z487,(R Z5253 u100 100),Z487,Z487⟩,⟨(R u121 Z1277 121),(R Z5745 u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z6859,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,Z3645⟩,⟨⟨(R u80 Z679 80),(R (R Z5399 u112 112) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u63 Z1562 63),(R Z5990 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u116 Z2589 116),Z7145,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4502 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),(R (R Z5429 u60 60) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1637,Z6076,Z1637,Z1637⟩,⟨Z2656,(R Z7248 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4839 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5529 u93 93) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1836,Z6428,Z1836,Z1836⟩,⟨(R u121 Z2953 121),Z7597,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5030 u109 109),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1167 71),(R (R Z5656 u100 100) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z6713,Z2041,Z2041⟩,⟨Z3388,Z7771,Z3388,Z3388⟩⟩,⟨⟨Z555,Z5300,Z555,Z555⟩,⟨Z1378,(R (R Z5784 u60 60) u117 117),Z1378,Z1378⟩,⟨Z2308,Z6898,Z2308,Z2308⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4650 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z5451 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z6160,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,Z7275,Z2731,Z2731⟩⟩,⟨⟨Z290,Z4865,Z290,Z290⟩,⟨(R u84 Z1017 84),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6500,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z3048 121),Z7652,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),Z5202,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),(R (R Z5687 u100 100) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,Z6760,Z2083,Z2083⟩,⟨Z3488,Z7799,Z3488,Z3488⟩⟩,⟨⟨Z586,(R (R Z5336 u93 93) u117 117),Z586,Z586⟩,⟨(R u84 Z1425 84),(R (R Z5835 u60 60) u109 109),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u63 (R u43 Z2418 43) 63),(R Z6994 u28 28),(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4748,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),(R Z5485 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1737,Z6224,Z1737,Z1737⟩,⟨Z2832,(R Z7491 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z315 7),(R Z4894 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R Z5588 u100 100),Z1077,Z1077⟩,⟨Z1969,(R Z6556 u28 28),Z1969,Z1969⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7713,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z472,(R Z5230 u93 93),Z472,Z472⟩,⟨Z1235,(R Z5710 u112 112),Z1235,Z1235⟩,⟨Z2177,(R Z6843 u28 28),Z2177,Z2177⟩,Z3546⟩,⟨⟨Z623,Z5376,Z623,Z623⟩,⟨Z1458,(R (R Z5864 u60 60) u117 117),Z1458,Z1458⟩,⟨(R u57 Z2515 57),Z7084,(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4806 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R Z5506 u60 60),Z917,Z917⟩,⟨(R u43 Z1779 43),Z6356,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u116 Z2905 116),Z7535,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4959 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),(R (R Z5628 u109 109) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),Z6628,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3351,(R Z7748 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z491,(R Z5260 u109 109),Z491,Z491⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5762 u109 109),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2244 43),Z6874,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3663⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5405,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u63 Z1569 63),Z6004,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2613,Z7163,Z2613,Z2613⟩,(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4566,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z796 80),(R Z5435 u109 109),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u80 Z1649 80),Z6100,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2665,(R Z7253 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4845 u100 100) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5536 u93 93),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1879,Z6448,Z1879,Z1879⟩,⟨(R u121 Z2958 121),Z7613,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5039 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5660 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2048,(R Z6738 u28 28),Z2048,Z2048⟩,⟨Z3415,Z7778,Z3415,Z3415⟩⟩,⟨⟨Z574,(R Z5305 u60 60),Z574,Z574⟩,⟨Z1385,(R (R (R Z5819 u109 109) u112 112) u117 117),Z1385,Z1385⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6913,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z4022 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4674,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z5461,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z6184,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7308,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z295,(R Z4878 u109 109),Z295,Z295⟩,⟨Z1032,(R (R Z5567 u93 93) u112 112),Z1032,Z1032⟩,⟨Z1931,Z6516,Z1931,Z1931⟩,⟨(R u116 Z3114 116),Z7659,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z443,Z5209,Z443,Z443⟩,⟨(R u84 Z1209 84),(R (R (R Z5691 u60 60) u100 100) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2117 121),(R Z6796 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3498,Z7827,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z590 80),Z5349,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u84 Z1429 84),(R (R Z5841 u60 60) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z7000 u28 28),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,(R Z4248 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4777 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,(R (R Z5490 u112 112) u117 117),Z897,Z897⟩,⟨Z1755,Z6248,Z1755,Z1755⟩,⟨(R u63 Z2842 63),Z7508,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4901 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,Z5598,Z1103,Z1103⟩,⟨(R Z1975 u110 110),Z6576,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z7733 u28 28),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨Z479,Z5237,Z479,Z479⟩,⟨(R u57 Z1245 57),(R Z5715 u60 60),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2187 u110 110),Z6848,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3613⟩,⟨⟨(R Z647 u109 109),(R (R Z5390 u109 109) u112 112),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5960,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2547 121),(R Z7128 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4364 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4811 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z5514 u93 93) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6376,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2914,Z7557,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z337 7),(R Z4973 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R (R Z5634 u112 112) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z6644,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3357,(R Z7753 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u43 Z503 43),Z5274,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1336 u94 94),(R Z5769 u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u43 Z2251 43),Z6885,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3689⟩,⟨⟨(R u7 Z720 7),(R (R Z5413 u60 60) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1600 u93 93),Z6020,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),Z7208,(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩,(R (R Z4416 u60 60) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4630 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u80 Z806 80) u112 112),(R Z5439 u117 117),(R (R u80 Z806 80) u112 112),(R (R u80 Z806 80) u112 112)⟩,⟨Z1659,Z6124,Z1659,Z1659⟩,⟨(R u116 Z2697 116),Z7261,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z247,(R Z4851 u109 109),Z247,Z247⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5544 u93 93) u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1894,Z6464,Z1894,Z1894⟩,⟨(R u121 Z2962 121),(R Z7633 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5045 u60 60),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1184,(R Z5667 u100 100),Z1184,Z1184⟩,⟨Z2055,Z6744,Z2055,Z2055⟩,⟨Z3425,Z7784,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z578 80),(R Z5315 u100 100),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1390,(R (R Z5824 u109 109) u117 117),Z1390,Z1390⟩,⟨(R u43 Z2402 43),(R Z6961 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4704 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z5468,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,(R Z6196 u28 28),Z1706,Z1706⟩,⟨(R u126 Z2815 126),Z7346,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4883 u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1047,(R Z5574 u93 93),Z1047,Z1047⟩,⟨Z1951,(R Z6536 u28 28),Z1951,Z1951⟩,⟨(R u126 Z3195 126),(R Z7689 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z454,(R Z5218 u117 117),Z454,Z454⟩,⟨(R u84 Z1219 84),(R (R Z5696 u60 60) u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6811,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3505,Z7843,Z3505,Z3505⟩⟩,⟨⟨Z602,(R (R Z5356 u100 100) u112 112),Z602,Z602⟩,⟨Z1433,(R (R (R Z5848 u60 60) u112 112) u117 117),Z1433,Z1433⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7016,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R Z4308 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4787 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z903 84),(R Z5495 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1759 u100 100),Z6264,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7523 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4934,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1112,Z5611,Z1112,Z1112⟩,⟨(R u7 Z1984 7),Z6592,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3320,(R Z7738 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z483,(R Z5247 u100 100),Z483,Z483⟩,⟨(R u121 Z1265 121),(R (R Z5736 u60 60) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u43 Z2198 43),Z6853,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3639⟩,⟨⟨Z652,(R Z5394 u109 109),Z652,Z652⟩,⟨Z1553,Z5976,Z1553,Z1553⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7133 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4823 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),(R Z5518 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1820,Z6400,Z1820,Z1820⟩,⟨(R u116 Z2922 116),(R Z7588 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4984 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z5640,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z6672,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3375,(R Z7759 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z540,(R (R Z5288 u109 109) u117 117),Z540,Z540⟩,⟨(R Z1340 u94 94),Z5774,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2260,Z6890,Z2260,Z2260⟩,Z3756⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5420 u93 93),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1604 u127 127),Z6036,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2644 116),Z7220,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4470 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4492 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),(R Z5426 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6060,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2651,Z7241,Z2651,Z2651⟩⟩,⟨⟨(R u84 Z179 84),Z4833,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z998 84),(R (R Z5526 u93 93) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1829,Z6416,Z1829,Z1829⟩,⟨(R u57 Z2947 57),(R Z7593 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5018,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1161 71),(R (R Z5648 u60 60) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2031,Z6692,Z2031,Z2031⟩,⟨Z3384,(R Z7767 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z546,(R (R Z5294 u112 112) u117 117),Z546,Z546⟩,⟨Z1372,Z5780,Z1372,Z1372⟩,⟨(R (R Z2292 u100 100) u107 107),Z6895,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4636 u109 109) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z5448 u100 100),Z811,Z811⟩,⟨(R u1 Z1677 1),Z6148,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7272,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z287,(R Z4861 u112 112),Z287,Z287⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5559 u93 93) u109 109) u112 112),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1920 u117 117),Z6484,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7648 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5054 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1202,(R (R Z5681 u100 100) u109 109),Z1202,Z1202⟩,⟨(R Z2079 u100 100),Z6756,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3445,Z7793,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z583 80),Z5324,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u84 Z1422 84),(R (R Z5830 u60 60) u109 109),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6985,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4743 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z873,(R Z5482 u109 109),Z873,Z873⟩,⟨Z1726,Z6212,Z1726,Z1726⟩,⟨Z2826,(R Z7359 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z309 7),Z4889,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5581 u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1962,(R Z6550 u28 28),Z1962,Z1962⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z7696 u28 28),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z464,(R Z5224 u93 93),Z464,Z464⟩,⟨(R u84 Z1225 84),(R (R (R Z5703 u60 60) u100 100) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2164,(R Z6840 u28 28),Z2164,Z2164⟩,Z3522⟩,⟨⟨Z618,Z5367,Z618,Z618⟩,⟨Z1439,(R Z5857 u117 117),Z1439,Z1439⟩,⟨Z2507,(R Z7043 u28 28),Z2507,Z2507⟩,(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4797 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z5501 u60 60),Z909,Z909⟩,⟨Z1765,Z6284,Z1765,Z1765⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7530 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4950 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1124 u94 94),(R (R Z5625 u109 109) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),Z6612,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3325,(R Z7744 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z488,(R (R Z5254 u100 100) u117 117),Z488,Z488⟩,⟨(R Z1282 u93 93),(R (R Z5748 u60 60) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R u43 Z2213 43) u59 59) u171 171),Z6864,(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R (R u43 Z2213 43) u59 59) u171 171)⟩,Z3649⟩,⟨⟨(R u80 Z680 80),(R Z5400 u112 112),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u63 Z1563 63),(R Z5992 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u116 Z2598 116),Z7153,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4402 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4506 u60 60) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),(R Z5431 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1638 80),Z6080,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2657,(R Z7249 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4841 u100 100) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),(R (R (R Z5530 u60 60) u93 93) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1839 u52 52) u164 164),Z6432,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u121 Z2954 121),Z7601,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5033 u109 109),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1169 71),(R Z5657 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,Z6714,Z2042,Z2042⟩,⟨Z3390,Z7772,Z3390,Z3390⟩⟩,⟨⟨Z561,(R Z5301 u60 60),Z561,Z561⟩,⟨Z1379,(R Z5786 u60 60),Z1379,Z1379⟩,⟨Z2310,Z6900,Z2310,Z2310⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4654 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z828 1),(R (R Z5452 u60 60) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1694 65),Z6168,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2732,Z7283,Z2732,Z2732⟩⟩,⟨⟨Z291,(R Z4866 u60 60),Z291,Z291⟩,⟨Z1023,(R (R Z5563 u93 93) u109 109),Z1023,Z1023⟩,⟨Z1924,Z6504,Z1924,Z1924⟩,⟨(R u121 Z3059 121),Z7655,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),Z5205,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1206,(R (R Z5688 u100 100) u112 112),Z1206,Z1206⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6761,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3489,Z7808,Z3489,Z3489⟩⟩,⟨⟨Z587,(R (R Z5338 u60 60) u93 93),Z587,Z587⟩,⟨Z1426,(R Z5838 u112 112),Z1426,Z1426⟩,⟨(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R Z6995 u28 28),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4749 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),(R (R Z5486 u60 60) u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1743,Z6232,Z1743,Z1743⟩,⟨(R u63 Z2833 63),Z7494,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4895,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R Z5592 u100 100),Z1079,Z1079⟩,⟨(R Z1971 u110 110),(R Z6560 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3301 126),Z7714,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z473,(R (R Z5231 u93 93) u117 117),Z473,Z473⟩,⟨(R u57 Z1239 57),Z5712,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u110 110),(R Z6844 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3547⟩,⟨⟨Z625,Z5377,Z625,Z625⟩,⟨Z1459,(R Z5866 u60 60),Z1459,Z1459⟩,⟨(R u57 Z2518 57),(R Z7085 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4807,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z932,(R (R Z5509 u93 93) u100 100),Z932,Z932⟩,⟨Z1788,Z6360,Z1788,Z1788⟩,⟨(R u116 Z2909 116),Z7538,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4961,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,(R Z5629 u109 109),Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z6632,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3352,(R Z7749 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z492,(R Z5266 u60 60),Z492,Z492⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5763 u109 109),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2246 43),Z6875,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3666⟩,⟨⟨Z705,Z5409,Z705,Z705⟩,⟨Z1574,Z6008,Z1574,Z1574⟩,⟨Z2626,(R Z7178 u28 28),Z2626,Z2626⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4578,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z798 80),(R Z5436 u112 112),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u80 Z1651 80),Z6104,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2693 116),(R Z7254 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4846 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5538 u93 93) u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1885,Z6452,Z1885,Z1885⟩,⟨(R u121 Z2959 121),Z7614,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5040 u60 60) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R Z5661 u60 60) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,Z6740,Z2052,Z2052⟩,⟨Z3417,Z7779,Z3417,Z3417⟩⟩,⟨⟨Z575,(R Z5307 u117 117),Z575,Z575⟩,⟨Z1386,(R (R Z5820 u109 109) u112 112),Z1386,Z1386⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6918,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4686 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R Z5462 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),Z6188,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7309,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z296,(R (R Z4879 u109 109) u117 117),Z296,Z296⟩,⟨Z1041,(R (R (R Z5568 u93 93) u112 112) u117 117),Z1041,Z1041⟩,⟨Z1937,Z6520,Z1937,Z1937⟩,⟨(R u116 Z3115 116),Z7678,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z446,(R Z5210 u100 100),Z446,Z446⟩,⟨Z1212,(R Z5693 u100 100),Z1212,Z1212⟩,⟨(R u121 Z2119 121),Z6802,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3500,Z7829,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z591 80),(R Z5350 u60 60),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1430,(R Z5844 u112 112),Z1430,Z1430⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7004,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4779,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z899,(R Z5491 u112 112),Z899,Z899⟩,⟨Z1756,Z6252,Z1756,Z1756⟩,⟨Z2848,Z7515,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z320 71),(R Z4925 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,Z5605,Z1105,Z1105⟩,⟨(R Z1976 u110 110),Z6580,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3317,(R Z7734 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z480,(R Z5243 u117 117),Z480,Z480⟩,⟨(R u57 Z1248 57),(R (R Z5725 u109 109) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2188 u110 110),Z6849,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3633⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5391 u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5962,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),(R Z7129 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4374 u93 93) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z4814 u93 93) u100 100),Z141,Z141⟩,⟨(R Z942 u20 20),(R Z5515 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6380,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u116 Z2916 116),(R Z7568 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4976 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R (R Z5636 u60 60) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6652,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3359,(R Z7754 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z514,(R Z5275 u60 60),Z514,Z514⟩,⟨(R Z1337 u94 94),(R (R Z5770 u112 112) u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2253,Z6887,Z2253,Z2253⟩,Z3690⟩,⟨⟨(R u7 Z722 7),(R Z5415 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6028,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),Z7210,(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4631 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u80 Z807 80) u112 112),Z5440,(R (R u80 Z807 80) u112 112),(R (R u80 Z807 80) u112 112)⟩,⟨(R u1 Z1663 1),Z6128,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7262,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z267,(R Z4852 u112 112),Z267,Z267⟩,⟨(R u84 Z1010 84),(R Z5545 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1895,Z6468,Z1895,Z1895⟩,⟨(R u121 Z2963 121),Z7639,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5047 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1191,(R (R Z5668 u100 100) u117 117),Z1191,Z1191⟩,⟨Z2059,Z6750,Z2059,Z2059⟩,⟨Z3427,Z7787,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z579 80),Z5317,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1391,(R Z5825 u109 109),Z1391,Z1391⟩,⟨(R u63 Z2404 63),Z6964,(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4709 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z5469 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,Z6200,Z1712,Z1712⟩,⟨(R u126 Z2816 126),(R Z7354 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4884 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1049,(R (R Z5575 u60 60) u93 93),Z1049,Z1049⟩,⟨Z1953,(R Z6538 u28 28),Z1953,Z1953⟩,⟨(R u126 Z3197 126),(R Z7690 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z456,Z5219,Z456,Z456⟩,⟨(R u84 Z1220 84),(R (R Z5698 u100 100) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6813,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3506,Z7847,Z3506,Z3506⟩⟩,⟨⟨Z606,(R Z5357 u100 100),Z606,Z606⟩,⟨(R u84 Z1434 84),(R (R Z5850 u60 60) u112 112),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z7017,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4788,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),Z5496,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1760 u100 100),Z6268,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2876 u127 127),(R Z7524 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4935 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,Z5612,Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z6600,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3321,(R Z7740 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z484,(R Z5248 u100 100),Z484,Z484⟩,⟨(R u121 Z1270 121),Z5738,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2200 43),Z6855,(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3641⟩,⟨⟨Z657,(R (R Z5395 u60 60) u109 109),Z657,Z657⟩,⟨Z1554,Z5980,Z1554,Z1554⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7134 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4391 u93 93) u109 109)⟩⟩,⟨⟨⟨Z163,(R (R Z4824 u60 60) u93 93),Z163,Z163⟩,⟨(R u84 Z950 84),(R (R Z5519 u60 60) u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1822,Z6404,Z1822,Z1822⟩,⟨(R u116 Z2923 116),(R Z7589 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4989 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R Z5643 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z6676,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3376,(R Z7760 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z541 u107 107),(R Z5289 u109 109),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1341,(R Z5775 u117 117),Z1341,Z1341⟩,⟨Z2284,(R Z6891 u28 28),Z2284,Z2284⟩,Z3820⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5421 u93 93),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6040,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2645 116),Z7222,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4472 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37304 ok37304)
