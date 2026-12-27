import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s25764 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1116978477548388380) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 1026943867054456918) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 6494019608349008805910) (lf 5839151171) (lf 5839151171)) (lf 3375401)) (node (node (lf 7527046286980775231620) (lf 1008900880974020652) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387172460461588500) (lf 127553281097736) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7181492323) (lf 972891874627551264) (lf 7181492323) (lf 7181492323)) (lf 3375461)) (node (node (lf 2214780937) (lf 123152416636980) (lf 2214780937) (lf 2214780937)) (node (lf 106115691389105) (lf 972874282441244680) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315742765) (lf 8191327243009885143088) (lf 7315742765) (lf 7315742765)) (lf 864785690750451723)) (node (node (lf 3422871587) (lf 1035951066443415610) (lf 3422871587) (lf 3422871587)) (node (lf 1679437) (lf 6493929535256949604372) (lf 1679437) (lf 1679437)) (lf 1693419988264583256) (lf 123154362794056))) (node (node (node (lf 1597603) (lf 918820093004709916) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488437388) (lf 9150621013826612281444) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1777753) (lf 8191237156723686408214) (lf 1777753) (lf 1777753)) (lf 3473717)) (node (node (lf 7600842271574581133446) (lf 1008900881645305900) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669463) (lf 1071939182068416520) (lf 135802102669463) (lf 135802102669463)) (node (lf 130307766132901) (lf 8781442902787499622436) (lf 130307766132901) (lf 130307766132901)) (lf 3375473)) (node (node (lf 10537361555) (lf 864791189785149494) (lf 10537361555) (lf 10537361555)) (node (lf 15235326147) (lf 909834881834975240) (lf 15235326147) (lf 15235326147)) (node (lf 909391) (lf 972888582535184458) (lf 909391) (lf 909391)) (lf 112159246352436)) (node (node (lf 3557138469) (lf 8412634137495366893632) (lf 3557138469) (lf 3557138469)) (node (lf 114912724082885) (lf 127553281196052) (lf 114912724082885) (lf 114912724082885)) (lf 893021) (lf 125351037157387))) (node (node (node (lf 188423) (lf 94562832252972) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 127557308424272) (lf 16040452267) (lf 16040452267)) (node (lf 14899822746) (lf 747687700647411744) (lf 14899822746) (lf 14899822746)) (lf 3408193)) (node (node (lf 1812111379) (lf 123151745237044) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 104457765650440) (lf 16644571321) (lf 16644571321)) (node (lf 131407277777123) (lf 7674638259462424887334) (lf 131407277777123) (lf 131407277777123)) (lf 3187075)) (node (node (lf 103914386186381) (lf 9150503894947532996662) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 127557308121096) (lf 1630279) (lf 1630279)) (node (lf 974965) (lf 1044943978355015748) (lf 974965) (lf 974965)) (lf 100064618414134)) (node (node (lf 127005875364007) (lf 112155958018120) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 7305793440084505690132) (lf 6376005711) (lf 6376005711)) (lf 3318163) (lf 136347495776267))) (node (node (node (lf 1663115) (lf 94562832302124) (lf 1663115) (lf 1663115)) (node (lf 97318457409680) (lf 127552744161288) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287299617) (lf 111063023042592) (lf 53332287299617) (lf 53332287299617)) (lf 3342667)) (node (node (lf 85771907383428) (lf 126450682888244) (lf 85771907383428) (lf 85771907383428)) (node (lf 4228309039) (lf 101166210138120) (lf 4228309039) (lf 4228309039)) (node (lf 9076870067985174806694) (lf 1071984265803972646) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9060286475)) (node (node (lf 12819095707) (lf 112155286896698) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 7969732107153134878732) (lf 48933703852103) (lf 48933703852103)) (node (lf 991351) (lf 1071984268622544976) (lf 991351) (lf 991351)) (lf 136347495383051)) (node (node (lf 58827831877675) (lf 1117018059967332424) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 855766396733489174) (lf 1712209) (lf 1712209)) (lf 3227927) (lf 85769020932124)))) (node (node (node (node (lf 1138821) (lf 8486367050803601473564) (lf 1138821) (lf 1138821)) (node (lf 103915728511141) (lf 1035953265466703958) (lf 103915728511141) (lf 103915728511141)) (node (lf 14497120404) (lf 855785094336987158) (lf 14497120404) (lf 14497120404)) (lf 3522857)) (node (node (lf 1302673) (lf 1116987273641525292) (lf 1302673) (lf 1302673)) (node (lf 65424633159703) (lf 747680004065902600) (lf 65424633159703) (lf 65424633159703)) (node (lf 15504007363) (lf 127558247759904) (lf 15504007363) (lf 15504007363)) (lf 3539301)) (node (node (lf 5972959253) (lf 126450951569460) (lf 5972959253) (lf 5972959253)) (node (lf 9445602264933595545776) (lf 107764488110088) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693645) (lf 972881985465417790) (lf 7315693645) (lf 7315693645)) (lf 918828891043889196)) (node (node (lf 11476967587) (lf 1117018059967332410) (lf 11476967587) (lf 11476967587)) (node (lf 51132458688581) (lf 7969669061156398088212) (lf 51132458688581) (lf 51132458688581)) (lf 136905775456473) (lf 126450682888203))) (node (node (node (lf 2483134469) (lf 1116978477548617756) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 82471224000520) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882121) (lf 8191246163922941165590) (lf 66526426882121) (lf 66526426882121)) (lf 3408183)) (node (node (lf 5435957261) (lf 1116987273641803820) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 101165404733448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1062977070778040484) (lf 936849888569327652) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3482023)) (node (node (lf 18143888236557) (lf 864791191127326774) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 127556502716424) (lf 1613893) (lf 1613893)) (node (lf 16040902830) (lf 127557308973136) (lf 16040902830) (lf 16040902830)) (lf 123151745187851)) (node (node (lf 55528894341157) (lf 1008911876090413120) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 6494001592850987663380) (lf 112713566560397) (lf 112713566560397)) (lf 1941693) (lf 136348502523990))) (node (node (node (lf 1368199) (lf 1026915279751774252) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 675616911396012040) (lf 1450033) (lf 1450033)) (node (lf 6241755165) (lf 127554354970656) (lf 6241755165) (lf 6241755165)) (lf 3522881)) (node (node (lf 10134659219) (lf 105557948629044) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629402) (lf 118753161641992) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407277777095) (lf 936849888703545382) (lf 131407277777095) (lf 131407277777095)) (lf 3416479)) (node (node (lf 846763051944411276) (lf 100062672371766) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687883331) (lf 127558247759880) (lf 56630687883331) (lf 56630687883331)) (node (lf 811091) (lf 1044953873959813188) (lf 811091) (lf 811091)) (lf 4832313355)) (node (node (lf 1035927981531652230) (lf 112157300195400) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 1044943975133790228) (lf 6375989319) (lf 6375989319)) (lf 3514795) (lf 7527046286976412385308))) (node (node (node (lf 81000833945388945089052676) (lf 1026915279751823404) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 738671705165299720) (lf 1466419) (lf 1466419)) (node (lf 12986944727638820388896) (lf 15570763808) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3490125)) (node (node (lf 3691241495) (lf 1008918473160097844) (lf 3691241495) (lf 3691241495)) (node (lf 105565935550638) (lf 972868784883023880) (lf 105565935550638) (lf 105565935550638)) (node (lf 136355080093924) (lf 882806693846089776) (lf 136355080093924) (lf 136355080093924)) (lf 85765396856843)) (node (node (lf 14966841503) (lf 126450682888250) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 7969759128750899150860) (lf 44535120437257) (lf 44535120437257)) (lf 974951) (lf 918839882200645643)) (node (node (lf 95669055742090) (lf 1026932871938097228) (lf 95669055742090) (lf 95669055742090)) (node (lf 6510223437) (lf 999881586956828694) (lf 6510223437) (lf 6510223437)) (lf 3195163) (lf 7527091322972686172188)))) (node (node (node (node (lf 1204359) (lf 85767678918684) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 1117019159478976598) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232775720983) (lf 972878684648833046) (lf 52232775720983) (lf 52232775720983)) (lf 3391789)) (node (node (lf 1433739) (lf 8486421102795223040044) (lf 1433739) (lf 1433739)) (node (lf 105015777091763) (lf 855766396733407240) (lf 105015777091763) (lf 105015777091763)) (node (lf 13134604257418382426148) (lf 7969741127546529169444) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457383)) (node (node (lf 1261056275651919880) (lf 100060390441014) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1153027620096901296) (lf 122058139484168) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676909) (lf 972885284000301124) (lf 15906676909) (lf 15906676909)) (lf 1035922479140667403)) (node (node (lf 12013854883) (lf 105558888218688) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 828747003763834900) (lf 44535388872717) (lf 44535388872717)) (lf 141303956185273) (lf 1008918475777507404))) (node (node (node (lf 10000375941) (lf 9150593952646429409308) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 936830094205911060) (lf 7449468967) (lf 7449468967)) (node (lf 6510288969) (lf 1044949472826228758) (lf 6510288969) (lf 6510288969)) (lf 3391803)) (node (node (lf 5436088337) (lf 100061329932340) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 909811792090447880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892455) (lf 7674737337554715590692) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 51129505521685) (lf 1008906378532159542) (lf 51129505521685) (lf 51129505521685)) (node (lf 13758931139) (lf 972886377069330440) (lf 13758931139) (lf 13758931139)) (node (lf 7449976913) (lf 1071975470918910040) (lf 7449976913) (lf 7449976913)) (lf 7113965575)) (node (node (lf 125355869642914) (lf 1116998268757917760) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886822541) (lf 7674638249566820237332) (lf 130305886822541) (lf 130305886822541)) (lf 210014640652350) (lf 1117015861950873696))) (node (node (node (lf 1138699) (lf 7084369473998944649260) (lf 1138699) (lf 1138699)) (node (lf 4362477613) (lf 765688905285599240) (lf 4362477613) (lf 4362477613)) (node (lf 15101321375) (lf 127554489204768) (lf 15101321375) (lf 15101321375)) (lf 3342663)) (node (node (lf 12013723795) (lf 1026926274868150324) (lf 12013723795) (lf 12013723795)) (node (lf 12953559197) (lf 765702099425329160) (lf 12953559197) (lf 12953559197)) (node (lf 128108608413863) (lf 7969876236634862157862) (lf 128108608413863) (lf 128108608413863)) (lf 3539325)) (node (node (lf 2214846487) (lf 105557948629050) (lf 2214846487) (lf 2214846487)) (node (lf 113263053914246) (lf 6272568601973985820684) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023651) (lf 1044949476047454278) (lf 2023651) (lf 2023651)) (lf 9060401210)) (node (node (lf 3288653833) (lf 126450683002952) (lf 3288653833) (lf 3288653833)) (node (lf 14966989007) (lf 1044957169273520148) (lf 14966989007) (lf 14966989007)) (lf 3195149) (lf 9150359765465805717532))) (node (node (node (lf 95118293049477) (lf 7527136367765052981292) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557187603) (lf 101165002031112) (lf 3557187603) (lf 3557187603)) (node (lf 141302345441489) (lf 891820483057057824) (lf 141302345441489) (lf 141302345441489)) (lf 3424599)) (node (node (lf 819742003734659206) (lf 1117004865827602484) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015575691422) (lf 101166478606344) (lf 105015575691422) (lf 105015575691422)) (node (lf 13355938164705535475786) (lf 1071957878195994672) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 85766739034119)) (node (node (lf 6509830173) (lf 1026932871938015290) (lf 6509830173) (lf 6509830173)) (node (lf 12101460473106039095304) (lf 7969786150348663422988) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 7986798647) (lf 1008911876090232843)) (node (node (lf 26941055131661) (lf 8486511192379956658252) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 6493992586751244533782) (lf 123709085573325) (lf 123709085573325)) (lf 3490077) (lf 9150404801462079504412)))) (node (node (node (node (lf 1335435) (lf 85769021095964) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 9150612004428334268512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 65426780905495) (lf 7969849206241004863510) (lf 65426780905495) (lf 65426780905495)) (lf 3522861)) (node (node (lf 1695879) (lf 1026915279752052780) (lf 1695879) (lf 1695879)) (node (lf 105015777091735) (lf 936831191234035720) (lf 105015777091735) (lf 105015777091735)) (node (lf 128108474425541) (lf 828759099465662500) (lf 128108474425541) (lf 128108474425541)) (lf 3457387)) (node (node (lf 85231410240267290920763402) (lf 1035927976698921014) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 936853181466918920) (lf 5570617411) (lf 5570617411)) (node (lf 7449960551) (lf 972886383511928902) (lf 7449960551) (lf 7449960551)) (lf 105557411659787)) (node (node (lf 8338730055520019054755) (lf 105560230395968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827885064449117683724) (lf 891794094777696276) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1153058410315186360) (lf 1117004866834595916))) (node (node (node (lf 13221666949) (lf 1116978477548781596) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 114361558278224) (lf 12819243183) (lf 12819243183)) (node (lf 16644833497) (lf 101165404782618) (lf 16644833497) (lf 16644833497)) (lf 3277119)) (node (node (lf 14027202705) (lf 1116992771199516724) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 90162369658888) (lf 136352328261814) (lf 136352328261814)) (node (lf 65427854647335) (lf 1044953871812329508) (lf 65427854647335) (lf 65427854647335)) (lf 3449251)) (node (node (lf 10478164982626875818004) (lf 1116992771199664182) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13758931077) (lf 936859778536783880) (lf 13758931077) (lf 13758931077)) (node (lf 202317522370608) (lf 7969885257028256448574) (lf 202317522370608) (lf 202317522370608)) (lf 136348502523956)) (node (node (lf 1368103) (lf 1026926275271098432) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 936849887495585812) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17248821441) (lf 1117018061242564708))) (node (node (node (lf 614411) (lf 8264961094718503436332) (lf 614411) (lf 614411)) (node (lf 106114751783085) (lf 891789696731021320) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332690018385) (lf 127555160375328) (lf 53332690018385) (lf 53332690018385)) (lf 3162443)) (node (node (lf 1946329093) (lf 112155286896692) (lf 1946329093) (lf 1946329093)) (node (lf 4362592315) (lf 891802890870751240) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266394278) (lf 7969930279830390702118) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441023)) (node (node (lf 4228112411) (lf 1026926274868150330) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 101164465258508) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991349) (lf 1071984267951456326) (lf 991349) (lf 991349)) (lf 126450682773515)) (node (node (lf 162730942447624) (lf 1035951066443415624) (lf 162730942447624) (lf 162730942447624)) (node (lf 16040714443) (lf 738672804677025814) (lf 16040714443) (lf 16040714443)) (lf 3211535) (lf 85767678754844))) (node (node (node (lf 6346382602072256233604) (lf 8486367059599694495788) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100067571941522) (lf 909808493555515400) (lf 100067571941522) (lf 100067571941522)) (node (lf 140752589619408) (lf 936857579513495584) (lf 140752589619408) (lf 140752589619408)) (lf 3440993)) (node (node (lf 819742003734659206) (lf 7114244148) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028256) (lf 127554757672968) (lf 175926223028256) (lf 175926223028256)) (node (lf 1941613) (lf 8191246178216592326704) (lf 1941613) (lf 1941613)) (lf 1035913683047514123)) (node (node (lf 6510092321) (lf 123151745466426) (lf 6510092321) (lf 6510092321)) (node (lf 13893214411) (lf 1071957875780075532) (lf 13893214411) (lf 13893214411)) (lf 16577781943) (lf 5771952135)) (node (node (lf 11068532859376786292772) (lf 9150611993433217990732) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912791199888) (lf 6494001593950499291158) (lf 114912791199888) (lf 114912791199888)) (lf 3277089) (lf 1008892084880883740))))) (node (node (node (node (node (lf 548883) (lf 864776895194464284) (lf 548883) (lf 548883)) (node (lf 130304007577771) (lf 1035951066443415638) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564237461) (lf 7305703369191469744150) (lf 14564237461) (lf 14564237461)) (lf 3408169)) (node (node (lf 81605370723245044590002182) (lf 1026915279751938092) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 693636807732150280) (lf 1499191) (lf 1499191)) (node (lf 15504023779) (lf 127557308121120) (lf 15504023779) (lf 15504023779)) (lf 3391845)) (node (node (lf 5972959255) (lf 1117015860944044084) (lf 5972959255) (lf 5972959255)) (node (lf 106115557171377) (lf 999895880608120840) (lf 106115557171377) (lf 106115557171377)) (node (lf 893029) (lf 1044953872617635888) (lf 893029) (lf 893029)) (lf 94562832187399)) (node (node (lf 6644097059) (lf 123152416636986) (lf 6644097059) (lf 6644097059)) (node (lf 44535388921925) (lf 828744804740546580) (lf 44535388921925) (lf 44535388921925)) (lf 206716307144792) (lf 125353386082376))) (node (node (node (lf 7158066364012550996100) (lf 9150503880653881835548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 1117018059967381604) (lf 1433647) (lf 1433647)) (node (lf 53332287348809) (lf 1044942875756363798) (lf 53332287348809) (lf 53332287348809)) (lf 3506485)) (node (node (lf 1140957193) (lf 1026915280154820652) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 738675003700232200) (lf 105015642841255) (lf 105015642841255)) (node (lf 128108474179749) (lf 855785095276511268) (lf 128108474179749) (lf 128108474179749)) (lf 3408241)) (node (node (lf 711654513434574986) (lf 8265006136212335362102) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624729795) (lf 936856480001851400) (lf 13624729795) (lf 13624729795)) (node (lf 909359) (lf 1071967774337515594) (lf 909359) (lf 909359)) (lf 112155286732811)) (node (node (lf 6778363941) (lf 8486421113790339317824) (lf 6778363941) (lf 6778363941)) (node (lf 130306155323595) (lf 6125057704176870785044) (lf 130306155323595) (lf 130306155323595)) (lf 208914994790492) (lf 126450683002891))) (node (node (node (lf 319495) (lf 918828887084269612) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 1071971068376105040) (lf 12819226791) (lf 12819226791)) (node (lf 1654938) (lf 792723697592205344) (lf 1654938) (lf 1654938)) (lf 3440961)) (node (node (lf 1812127763) (lf 125351036928052) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115755) (lf 107756703186952) (lf 34638576115755) (lf 34638576115755)) (node (lf 128108608643271) (lf 7969786164642314584102) (lf 128108608643271) (lf 128108608643271)) (lf 3219847)) (node (node (lf 103914386137229) (lf 1008906378532274230) (lf 103914386137229) (lf 103914386137229)) (node (lf 47833655337027) (lf 999917870841004040) (lf 47833655337027) (lf 47833655337027)) (node (lf 958563) (lf 8781541999571487998020) (lf 958563) (lf 958563)) (lf 1008906381149601846)) (node (node (lf 819750800901554310) (lf 1008918473160097864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 7674728321559367811092) (lf 7449747535) (lf 7449747535)) (lf 3350935) (lf 136348770959466))) (node (node (node (lf 1155085) (lf 918828887084318764) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 675621309442588680) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12986944728738600517712) (lf 114361557975072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375437)) (node (node (lf 1237015) (lf 7114129460) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 882796790993436680) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136904835916005) (lf 828759099868315690) (lf 136904835916005) (lf 136904835916005)) (lf 9060401163)) (node (node (lf 14966579355) (lf 5771952186) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 828755799320117260) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147495) (lf 1044957173836922968) (lf 8121147495) (lf 8121147495)) (lf 105562176553024)) (node (node (lf 90067113590792198824411146) (lf 126450951569480) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465225) (lf 891795194289324054) (lf 5436465225) (lf 5436465225)) (lf 3408153) (lf 1116978477548339228)))) (node (node (node (node (lf 1204357) (lf 864776897476165660) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 125351439925334) (lf 97318390243469) (lf 97318390243469)) (node (lf 1605780) (lf 882806692101259286) (lf 1605780) (lf 1605780)) (lf 3195179)) (node (node (lf 1433745) (lf 918828887755554860) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 765694402843820040) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007331) (lf 828753601907441700) (lf 15504007331) (lf 15504007331)) (lf 3359079)) (node (node (lf 5972860937) (lf 1117019159478976564) (lf 5972860937) (lf 5972860937)) (node (lf 1153027620231151800) (lf 108863999754248) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693613) (lf 1071961177267748926) (lf 7315693613) (lf 7315693613)) (lf 94567060389932)) (node (node (lf 12013838499) (lf 1117019159478976570) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 8191029990041315360788) (lf 42336231399437) (lf 42336231399437)) (lf 136905775456441) (lf 7114129415))) (node (node (node (lf 4630618117) (lf 8412724189696705167388) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 108859503460360) (lf 3154468903) (lf 3154468903)) (node (lf 5973401673) (lf 1044943975268007958) (lf 5973401673) (lf 5973401673)) (lf 3424567)) (node (node (lf 3288473609) (lf 864791188308672564) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925158) (lf 855768595756695560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1044961022799544484) (lf 972878685588357156) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3539313)) (node (node (lf 15944730714125) (lf 9150449851752004452406) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530236715075) (lf 1071964470836232200) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407076245678) (lf 1071971072872398928) (lf 131407076245678) (lf 131407076245678)) (lf 123154631229492)) (node (node (lf 125905692565667) (lf 1026926274868330560) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323589) (lf 828753600833699860) (lf 130306155323589) (lf 130306155323589)) (lf 17181802684) (lf 1035951068658057312))) (node (node (node (lf 1630343) (lf 94565113954348) (lf 1630343) (lf 1630343)) (node (lf 401455) (lf 693631310173929480) (lf 401455) (lf 401455)) (node (lf 1826911) (lf 792724797103849504) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 10403094675) (lf 918839882200645684) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814563866) (lf 122052099178504) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 131407277777063) (lf 972878685722574886) (lf 131407277777063) (lf 131407277777063)) (lf 3441021)) (node (node (lf 103364630315148) (lf 8412724203990356328502) (lf 103364630315148) (lf 103364630315148)) (node (lf 98531217821735768226848774) (lf 130857453862920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811059) (lf 1071984267817238596) (lf 811059) (lf 811059)) (lf 112159246352442)) (node (node (lf 8486322024707295297670) (lf 1117004865827602504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 7969930269934786052116) (lf 7449731143) (lf 7449731143)) (lf 3547567) (lf 774704903586414620))) (node (node (node (lf 81000834017446539126980612) (lf 94565114003500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 747678904554258440) (lf 3691421747) (lf 3691421747)) (node (lf 123710025179345) (lf 130854232637472) (lf 123710025179345) (lf 123710025179345)) (lf 3178833)) (node (node (lf 5838725143) (lf 1026932871938015284) (lf 5838725143) (lf 5838725143)) (node (lf 105565935550622) (lf 999890383049900040) (lf 105565935550622) (lf 105565935550622)) (node (lf 16644907238) (lf 891813893100847152) (lf 16644907238) (lf 16644907238)) (lf 85765799510027)) (node (node (lf 2214846493) (lf 7114129466) (lf 2214846493) (lf 2214846493)) (node (lf 48933166948361) (lf 8191120057635816423436) (lf 48933166948361) (lf 48933166948361)) (lf 974935) (lf 105562176667712)) (node (node (lf 95668988559498) (lf 1035940071327055948) (lf 95668988559498) (lf 95668988559498)) (node (lf 6510223433) (lf 127553415413782) (lf 6510223433) (lf 6510223433)) (lf 3277083) (lf 819740899860201500)))) (node (node (node (node (lf 1335431) (lf 1008892084880998428) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 136347495776342) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106488855) (lf 999900282413105174) (lf 48934106488855) (lf 48934106488855)) (lf 3440941)) (node (node (lf 1695883) (lf 918828889097732140) (lf 1695883) (lf 1695883)) (node (lf 101717107957927) (lf 882787994900283400) (lf 101717107957927) (lf 101717107957927)) (node (lf 13134604253569890156580) (lf 1044926384021225508) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3359083)) (node (node (lf 1261056276323024904) (lf 918834384642457654) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 4765294659) (lf 15570763784) (lf 4765294659) (lf 4765294659)) (node (lf 15906480301) (lf 127556503666756) (lf 15906480301) (lf 15906480301)) (lf 100059182432267)) (node (node (lf 15235080355) (lf 1008911876090298432) (lf 15235080355) (lf 15235080355)) (node (lf 51132727140365) (lf 7305604288900155785236) (lf 51132727140365) (lf 51132727140365)) (lf 141303956054201) (lf 1035940071326973963))) (node (node (node (lf 11074117765) (lf 1026906484061798428) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 114357061681184) (lf 7449600047) (lf 7449600047)) (node (lf 8120967257) (lf 8191327228716233981974) (lf 8120967257) (lf 8120967257)) (lf 3440955)) (node (node (lf 5436219409) (lf 1008906378532012084) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 936833390257324040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61029808365607) (lf 7969885242734605287460) (lf 61029808365607) (lf 61029808365607)) (lf 3375481)) (node (node (lf 51129505521677) (lf 1026920777310076982) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907840311491) (lf 999907975236206600) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449747505) (lf 1071978769453793374) (lf 7449747505) (lf 7449747505)) (lf 9060565044)) (node (node (lf 125355399856260) (lf 8412724209487914467392) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062963875027697860) (lf 7969786154746709934100) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 210014640521278) (lf 1035953265466703883))) (node (node (node (lf 106507) (lf 819749695013699628) (lf 106507) (lf 106507)) (node (lf 532529) (lf 792710503452475400) (lf 532529) (lf 532529)) (node (lf 123160269275294) (lf 101166478606368) (lf 123160269275294) (lf 123160269275294)) (lf 3408201)) (node (node (lf 12013756563) (lf 1035933474257109044) (lf 12013756563) (lf 12013756563)) (node (lf 12684992669) (lf 792723697592205320) (lf 12684992669) (lf 12684992669)) (node (lf 127008828350631) (lf 7674737338654227218470) (lf 127008828350631) (lf 127008828350631)) (lf 3359103)) (node (node (lf 4228128799) (lf 918839882200645690) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 6493929530858903093260) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 8191327255104513048646) (lf 2023603) (lf 2023603)) (lf 5771837451)) (node (node (lf 3288637449) (lf 7114244168) (lf 3288637449) (lf 3288637449)) (node (lf 16040730831) (lf 1071984264596013076) (lf 16040730831) (lf 16040730831)) (lf 3260685) (lf 864776894657495068))) (node (node (node (lf 112710479093893) (lf 864785692227010604) (lf 112710479093893) (lf 112710479093893)) (node (lf 3959873587) (lf 855765297221763080) (lf 3959873587) (lf 3959873587)) (node (lf 1153045214564909264) (lf 936856480001851424) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3318163)) (node (node (lf 86871553228934) (lf 123151745466420) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 882798990016725000) (lf 1581121) (lf 1581121)) (node (lf 13355938164705535475754) (lf 7969876242132420296752) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 85770967253020)) (node (node (lf 53330676293661) (lf 1035940071326974010) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101460473106039078920) (lf 936849886958714892) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 7986667575) (lf 1035933474257109003)) (node (node (lf 24741897609229) (lf 1008918473831350348) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 828752501456273430) (lf 123709085556881) (lf 123709085556881)) (lf 3522845) (lf 864776894657544220)))) (node (node (node (node (lf 1597579) (lf 1116978477548503068) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 1035951066711900256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151174) (lf 7305793441184017317910) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375413)) (node (node (lf 1433759) (lf 1035922479141011500) (lf 1433759) (lf 1433759)) (node (lf 135802505339063) (lf 972859988789870600) (lf 135802505339063) (lf 135802505339063)) (node (lf 128108474425509) (lf 7305703376888051138596) (lf 128108474425509) (lf 128108474425509)) (lf 3506539)) (node (node (lf 10404098780955983101962) (lf 100062672142390) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 6644359235) (lf 972881979022753800) (lf 6644359235) (lf 6644359235)) (node (lf 909419) (lf 999907981276201030) (lf 909419) (lf 909419)) (lf 4832264199)) (node (node (lf 1351717) (lf 1116998268757803072) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 936830091722489876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1153058410315055288) (lf 1117004867103031372))) (node (node (node (lf 13221798021) (lf 819749693805723692) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 130854232694894) (lf 16040468655) (lf 16040468655)) (node (lf 14966939803) (lf 972878684917268506) (lf 14966939803) (lf 14966939803)) (lf 3309887)) (node (node (lf 114361021636748) (lf 105557411708980) (lf 114361021636748) (lf 114361021636748)) (node (lf 136352328261814) (lf 91262015504392) (lf 136352328261814) (lf 136352328261814)) (node (lf 13208400242012121219142) (lf 1071984265669754916) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473785)) (node (node (lf 10478164982626875817996) (lf 8265060179407863906358) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125907840311429) (lf 999910174259494920) (lf 125907840311429) (lf 125907840311429)) (node (lf 1657385143260282928) (lf 7969930293024530235454) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 136347495333899)) (node (node (lf 6912663591) (lf 9150611986836148224064) (lf 6912663591) (lf 6912663591)) (node (lf 1062963875027648652) (lf 972878684514615316) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 141303889002688) (lf 126450951569419))) (node (node (node (lf 1155211) (lf 8412535047308448284716) (lf 1155211) (lf 1155211)) (node (lf 106114751766673) (lf 909804095508938760) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690018337) (lf 104465953177632) (lf 53332690018337) (lf 53332690018337)) (lf 3195211)) (node (node (lf 3557007381) (lf 5771952180) (lf 3557007381) (lf 3557007381)) (node (lf 4362592311) (lf 972867685371379720) (lf 4362592311) (lf 4362592311)) (node (lf 8781695141208057757862) (lf 1044949473899970598) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473791)) (node (node (lf 6375596055) (lf 1035933474257109050) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 828752500785184780) (lf 44535120453701) (lf 44535120453701)) (node (lf 958565) (lf 8191327260602071187536) (lf 958565) (lf 958565)) (lf 7114014731)) (node (node (lf 162730942431240) (lf 123152416637000) (lf 162730942431240) (lf 162730942431240)) (node (lf 14966972615) (lf 747680004065984534) (lf 14966972615) (lf 14966972615)) (lf 3244303) (lf 1008892084880834588))) (node (node (node (lf 7526974222789667537028) (lf 9150449846254446313516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387172460461703204) (lf 936830091722391560) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1859683) (lf 972886377069330464) (lf 1859683) (lf 1859683)) (lf 3473761)) (node (node (lf 2214780949) (lf 136347495612468) (lf 2214780949) (lf 2214780949)) (node (lf 175926222913568) (lf 101166881308680) (lf 175926222913568) (lf 175926222913568)) (node (lf 893035) (lf 1044943977012838448) (lf 893035) (lf 893035)) (lf 85769020735499)) (node (node (lf 87046201075363972919820304) (lf 126450683002938) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13758980291) (lf 7969885229540465754124) (lf 13758980291) (lf 13758980291)) (lf 2039929) (lf 9060401224)) (node (node (lf 11068532859376786292748) (lf 1035940071595622476) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1008921229322190992) (lf 828753600967917590) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211559) (lf 1026906483658801180))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864776896133988380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 123152416637014) (lf 130303739125925) (lf 130303739125925)) (node (lf 1769668) (lf 7969786155846221561878) (lf 1769668) (lf 1769668)) (lf 3424553)) (node (node (lf 1187979) (lf 1035922479140896812) (lf 1187979) (lf 1187979)) (node (lf 30239992635415) (lf 82465519747080) (lf 30239992635415) (lf 30239992635415)) (node (lf 15369789635) (lf 999917870841004064) (lf 15369789635) (lf 15369789635)) (lf 3424613)) (node (node (lf 5972877321) (lf 125351439925300) (lf 5972877321) (lf 5972877321)) (node (lf 141300197695665) (lf 127555160375304) (lf 141300197695665) (lf 141300197695665)) (node (lf 893005) (lf 1071984266475061296) (lf 893005) (lf 893005)) (lf 94567060275244)) (node (node (lf 3422904355) (lf 1117015860944044090) (lf 3422904355) (lf 3422904355)) (node (lf 51132727140427) (lf 7305586274501646270484) (lf 51132727140427) (lf 51132727140427)) (lf 141303956300009) (lf 126450682888199))) (node (node (node (lf 872488965) (lf 1026906483659030556) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 1117019159479009382) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769431) (lf 7674737329858134196246) (lf 66526963769431) (lf 66526963769431)) (lf 3522869)) (node (node (lf 2214731789) (lf 9150611975841031946284) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 747682203089190920) (lf 105015642841239) (lf 105015642841239)) (node (lf 130307497435301) (lf 882806693040783396) (lf 130307497435301) (lf 130307497435301)) (lf 3441009)) (node (node (lf 1286173) (lf 8412580088802280210486) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 972885277557686280) (lf 15235342531) (lf 15235342531)) (node (lf 7449960551) (lf 972891881070067792) (lf 7449960551) (lf 7449960551)) (lf 9060401204)) (node (node (lf 3557072901) (lf 918839884214009920) (lf 3557072901) (lf 3557072901)) (node (lf 114912724082829) (lf 6493992585651732906004) (lf 114912724082829) (lf 114912724082829)) (lf 2105581) (lf 126453166162006))) (node (node (node (lf 581639) (lf 94563771777068) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 1071978764957499486) (lf 16040452263) (lf 16040452263)) (node (lf 6510321741) (lf 101166075904032) (lf 6510321741) (lf 6510321741)) (lf 3473729)) (node (node (lf 3422740499) (lf 7114014772) (lf 3422740499) (lf 3422740499)) (node (lf 34638576050203) (lf 108856349032456) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108608643239) (lf 1044931881713664038) (lf 128108608643239) (lf 128108608643239)) (lf 3375485)) (node (node (lf 103364630364308) (lf 1026920777310191670) (lf 103364630364308) (lf 103364630364308)) (node (lf 47834058006599) (lf 127557845057544) (lf 47834058006599) (lf 47834058006599)) (node (lf 974947) (lf 7969930296323065118788) (lf 974947) (lf 974947)) (lf 105557411708939)) (node (node (lf 1035923583015338118) (lf 1026932871938015304) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 7674737328758622568468) (lf 5302214727) (lf 5302214727)) (lf 3449251) (lf 774704901304713244))) (node (node (node (lf 42334217805837) (lf 94563771826220) (lf 42334217805837) (lf 42334217805837)) (node (lf 105564995960976) (lf 693635708220506120) (lf 105564995960976) (lf 105564995960976)) (node (lf 12986944728738600517664) (lf 118759604551712) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3391821)) (node (node (lf 3691175955) (lf 136347495497780) (lf 3691175955) (lf 3691175955)) (node (lf 106115691372719) (lf 891803990382395400) (lf 106115691372719) (lf 106115691372719)) (node (lf 136355080093924) (lf 7969786166841337839658) (lf 136355080093924) (lf 136355080093924)) (lf 774704906874748956)) (node (node (lf 12819095703) (lf 123151745351738) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 7305676342096147333132) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147479) (lf 1071984269159415896) (lf 8121147479) (lf 8121147479)) (lf 105562444988480)) (node (node (lf 90068884478223274941366282) (lf 136347495776328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 936831191234117654) (lf 53331750395977) (lf 53331750395977)) (lf 3424537) (lf 7084369465202851627036)))) (node (node (node (node (lf 1335429) (lf 9150449837458353291292) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 1117018059967332438) (lf 130304007577765) (lf 130304007577765)) (node (lf 14497120404) (lf 891813891356016662) (lf 14497120404) (lf 14497120404)) (lf 3260715)) (node (node (lf 1695889) (lf 8265060173910305767468) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 792716001010696200) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1876069) (lf 7305658340891777351716) (lf 1876069) (lf 1876069)) (lf 3408231)) (node (node (lf 5972959241) (lf 136347495776308) (lf 5972959241) (lf 5972959241)) (node (lf 1153027620231151792) (lf 114361557975048) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315497005) (lf 891820490707484740) (lf 7315497005) (lf 7315497005)) (lf 1008900883591462956)) (node (node (lf 15235063971) (lf 136347495776314) (lf 15235063971) (lf 15235063971)) (node (lf 51132727140421) (lf 1044917586854330388) (lf 51132727140421) (lf 51132727140421)) (lf 136905775325369) (lf 136348502523976))) (node (node (node (lf 2483200005) (lf 8486511165991677591580) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 118755108257800) (lf 4228243499) (lf 4228243499)) (node (lf 8120901719) (lf 7969930271034297679894) (lf 8120901719) (lf 8120901719)) (lf 3522871)) (node (node (lf 5435957257) (lf 100060390408244) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 882790193923571720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1062975421309026468) (lf 127555698196516) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359091)) (node (node (lf 51129237069837) (lf 918834384642572342) (lf 51129237069837) (lf 51129237069837)) (node (lf 55530505183301) (lf 909835981346619400) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040706222) (lf 999917876880851032) (lf 16040706222) (lf 16040706222)) (lf 125351036878859)) (node (node (lf 125905692565637) (lf 1035933474257289280) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724033677) (lf 7674593213570546450452) (lf 114912724033677) (lf 114912724033677)) (lf 7449862207) (lf 1035951066443415563))) (node (node (node (lf 4899086345) (lf 1116987273641361452) (lf 4899086345) (lf 4899086345)) (node (lf 4362477613) (lf 76967961526280) (lf 4362477613) (lf 4362477613)) (node (lf 6510338135) (lf 101166210138144) (lf 6510338135) (lf 6510338135)) (lf 3227973)) (node (node (lf 12013707411) (lf 105558888153140) (lf 12013707411) (lf 12013707411)) (node (lf 1414162721943142426) (lf 15569518600) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135805324288199) (lf 127555698212902) (lf 135805324288199) (lf 135805324288199)) (lf 3473789)) (node (node (lf 1302559) (lf 1008906379203444790) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 828743704692031500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 679987) (lf 7969930297422576746566) (lf 679987) (lf 679987)) (lf 112155286781963)) (node (node (lf 3288653861) (lf 123151745466440) (lf 3288653861) (lf 3288653861)) (node (lf 14027448523) (lf 1044949472692011028) (lf 14027448523) (lf 14027448523)) (lf 3383707) (lf 8264916049926136627228))) (node (node (node (lf 81000834017453136398098442) (lf 1116987273641410604) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3959857203) (lf 765693303332175880) (lf 3959857203) (lf 3959857203)) (node (lf 141302345490649) (lf 972881979022753824) (lf 141302345490649) (lf 141302345490649)) (lf 3342673)) (node (node (lf 5838921751) (lf 1035940071326974004) (lf 5838921751) (lf 5838921751)) (node (lf 105565935485086) (lf 127554489204744) (lf 105565935485086) (lf 105565935485086)) (node (lf 16644907236) (lf 972878686393663536) (lf 16644907236) (lf 16644907236)) (lf 85771235573788)) (node (node (lf 4362346527) (lf 136347495497786) (lf 4362346527) (lf 4362346527)) (node (lf 48933703852041) (lf 828759097855049740) (lf 48933703852041) (lf 48933703852041)) (lf 974903) (lf 105558888153099)) (node (node (lf 1417261) (lf 1117004865827684428) (lf 1417261) (lf 1417261)) (node (lf 5436416017) (lf 6125057705276382412822) (lf 5436416017) (lf 5436416017)) (lf 3375389) (lf 8264961085922410414108)))) (node (node (node (node (lf 1597575) (lf 1026906483658915868) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 8486529217773582450784) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834326425623) (lf 127555698081814) (lf 47834326425623) (lf 47834326425623)) (lf 3457325)) (node (node (lf 1302663) (lf 9150503889449974857772) (lf 1302663) (lf 1302663)) (node (lf 101717107957911) (lf 891795194289242120) (lf 101717107957911) (lf 101717107957911)) (node (lf 107598678076771388835266596) (lf 828755800930730020) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391851)) (node (node (lf 1261056276323008520) (lf 100061329965110) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 5033730115) (lf 130854232637448) (lf 5033730115) (lf 5033730115)) (node (lf 130307430383788) (lf 1071964475802632260) (lf 130307430383788) (lf 130307430383788)) (lf 9060171828)) (node (node (lf 12013887651) (lf 1026926274868215872) (lf 12013887651) (lf 12013887651)) (node (lf 51132458639373) (lf 7674539170375017906196) (lf 51132458639373) (lf 51132458639373)) (lf 136904835801273) (lf 112157300195339))) (node (node (node (lf 13221601413) (lf 9150611967044938924060) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 1071947978631921702) (lf 11879702699) (lf 11879702699)) (node (lf 8120901705) (lf 1044953870872805398) (lf 8120901705) (lf 8120901705)) (lf 3473723)) (node (node (lf 11879456909) (lf 1026920777309929524) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 972862187813158920) (lf 136902151184567) (lf 136902151184567)) (node (lf 56631493189671) (lf 1044943976207532068) (lf 56631493189671) (lf 56631493189671)) (lf 3408249)) (node (node (lf 51129237020685) (lf 1035927976699035702) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369543875) (lf 127556636950536) (lf 15369543875) (lf 15369543875)) (node (lf 7315529777) (lf 130857454469230) (lf 7315529777) (lf 7315529777)) (lf 7113965579)) (node (node (lf 1026915284114751620) (lf 8486511185782886891584) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 936861435992506508) (lf 1044931880505704468) (lf 936861435992506508) (lf 936861435992506508)) (lf 17249018081) (lf 125351439925259))) (node (node (node (lf 221195) (lf 7527091331768779194412) (lf 221195) (lf 221195)) (node (lf 401425) (lf 101164465094664) (lf 401425) (lf 401425)) (node (lf 1843297) (lf 891809487940616224) (lf 1843297) (lf 1843297)) (lf 3424585)) (node (node (lf 1220629) (lf 105560230330420) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 101166075904008) (lf 1564735) (lf 1564735)) (node (lf 135805189808295) (lf 7969885243834116915238) (lf 135805189808295) (lf 135805189808295)) (lf 3383707)) (node (node (lf 6375612447) (lf 105558888153146) (lf 6375612447) (lf 6375612447)) (node (lf 126457193447558) (lf 6272586616372495335436) (lf 126457193447558) (lf 126457193447558)) (node (lf 1859763) (lf 1044953874094030918) (lf 1859763) (lf 1859763)) (lf 125351036928007)) (node (node (lf 162730942447652) (lf 136347495612488) (lf 162730942447652) (lf 162730942447652)) (node (lf 13893198023) (lf 7305604289999667413014) (lf 13893198023) (lf 13893198023)) (lf 3326221) (lf 85766739230748))) (node (node (node (lf 112711552835717) (lf 8265006130714777223212) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388643) (lf 882786895388639240) (lf 12282388643) (lf 12282388643)) (node (lf 140752589668568) (lf 999906875724562464) (lf 140752589668568) (lf 140752589668568)) (lf 3375457)) (node (node (lf 100065692762246) (lf 125351037157428) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356162593) (lf 891806189405683720) (lf 35738356162593) (lf 35738356162593)) (node (lf 13355938164705535279146) (lf 7674737344151785357360) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 85770967367708)) (node (node (lf 4362346513) (lf 112157300195386) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 972878683977744396) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 105560230330379)) (node (node (lf 26941055082509) (lf 9150593979034708475980) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159329751244) (lf 7969732112650693017622) (lf 123159329751244) (lf 123159329751244)) (lf 3178785) (lf 85766739279900)))) (node (node (node (node (lf 1335443) (lf 8265060165114212745244) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 9150621011627589025888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151126) (lf 7674728322658879438870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391797)) (node (node (lf 1695903) (lf 1116987273641639980) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 999881586956746760) (lf 101717107859607) (lf 101717107859607)) (node (lf 130307497681093) (lf 7969786163542802956324) (lf 130307497681093) (lf 130307497681093)) (lf 3539307)) (node (node (lf 87421711769747) (lf 1116992771199549494) (lf 87421711769747) (lf 87421711769747)) (node (lf 13356277955) (lf 127556100014088) (lf 13356277955) (lf 13356277955)) (node (lf 7449960527) (lf 127556637884486) (lf 7449960527) (lf 7449960527)) (lf 9060286516)) (node (node (lf 3557072931) (lf 918839882871832640) (lf 3557072931) (lf 3557072931)) (node (lf 100344827939107644646129676) (lf 972858889278324756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1121531562716496056) (lf 123154362794070))) (node (node (node (lf 1105927) (lf 94561892728876) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 972891876573773904) (lf 11745452199) (lf 11745452199)) (node (lf 1818826) (lf 7969885237237047148570) (lf 1818826) (lf 1818826)) (lf 3350935)) (node (node (lf 1204243) (lf 4832313396) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 96760244731912) (lf 16644513974) (lf 16644513974)) (node (lf 13208400242012121219110) (lf 828759099599880230) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506553)) (node (node (lf 86322065875085) (lf 8412634131997808754742) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543813) (lf 972891874627551240) (lf 15369543813) (lf 15369543813)) (node (lf 202317522141232) (lf 7674737355146901635140) (lf 202317522141232) (lf 202317522141232)) (lf 864791188308672519)) (node (node (lf 88859811120685952352403462) (lf 9150620994035402981440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 127555698065428) (lf 5436465227) (lf 5436465227)) (lf 3195139) (lf 1117019159478976523))) (node (node (node (lf 1269899) (lf 819749697295401004) (lf 1269899) (lf 1269899)) (node (lf 864788446912544912) (lf 936825693675814920) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332689952801) (lf 107764488110112) (lf 53332689952801) (lf 53332689952801)) (lf 3244363)) (node (node (lf 10537312403) (lf 123151745351732) (lf 10537312403) (lf 10537312403)) (node (lf 4228341815) (lf 127554354970632) (lf 4228341815) (lf 4228341815)) (node (lf 9076843046387410583718) (lf 8191327237512327004198) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506559)) (node (node (lf 6375858207) (lf 105560230330426) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 7453223273088327909388) (lf 48933166964805) (lf 48933166964805)) (node (lf 958517) (lf 1044953874765119568) (lf 958517) (lf 958517)) (lf 9329000506)) (node (node (lf 1400875) (lf 1117015860944044104) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 792716001010778134) (lf 16040714439) (lf 16040714439)) (lf 3293455) (lf 1026906483658752028))) (node (node (node (lf 7527046280383705464964) (lf 918828887084433452) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387172460461703188) (lf 972858889278226440) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6913040483) (lf 999907975236206624) (lf 6913040483) (lf 6913040483)) (lf 3490145)) (node (node (lf 1543675913) (lf 1026943867054456884) (lf 1543675913) (lf 1543675913)) (node (lf 106115691421881) (lf 882802288551657480) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315742821) (lf 7969930285327948841008) (lf 7315742821) (lf 7315742821)) (lf 94561490010123)) (node (node (lf 2617548835) (lf 136347495612474) (lf 2617548835) (lf 2617548835)) (node (lf 13893198019) (lf 675621310113693716) (lf 13893198019) (lf 13893198019)) (lf 1693419988264583256) (lf 5771952139)) (node (node (lf 11068532857727317475340) (lf 9150621000632472748108) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123159329751184) (lf 7969741119849947774998) (lf 123159329751184) (lf 123159329751184)) (lf 3227943) (lf 1035913683047759900))))) (node (node (node (node (node (lf 1106053) (lf 8412580074508629049372) (lf 1106053) (lf 1106053)) (node (lf 103915460059277) (lf 1117015860944044118) (lf 103915460059277) (lf 103915460059277)) (node (lf 1769620) (lf 8191147084731138834454) (lf 1769620) (lf 1769620)) (lf 3457321)) (node (node (lf 1187975) (lf 94565114118188) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 738672804676943880) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789603) (lf 127557845057568) (lf 15369789603) (lf 15369789603)) (lf 3457381)) (node (node (lf 2214764553) (lf 1117018059967332404) (lf 2214764553) (lf 2214764553)) (node (lf 869299194305118384) (lf 104465953177608) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 892973) (lf 936853188446388286) (lf 892973) (lf 892973)) (lf 94567328710700)) (node (node (lf 11208532131) (lf 125351439925306) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 7674521155976508391444) (lf 44535388921869) (lf 44535388921869)) (lf 141303956299961) (lf 126452897726536))) (node (node (node (lf 1409392645) (lf 1035913683047989276) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 81371712356360) (lf 3288719399) (lf 3288719399)) (node (lf 6510288983) (lf 7969885235038023893014) (lf 6510288983) (lf 6510288983)) (lf 3359031)) (node (node (lf 3288473613) (lf 9150620983040286703660) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 792718200033984520) (lf 135802505322647) (lf 135802505322647)) (node (lf 1062977070778040516) (lf 891813892295540772) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457393)) (node (node (lf 18143888236565) (lf 8486367065097252634678) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 999906875724562440) (lf 15235375299) (lf 15235375299)) (node (lf 16040902862) (lf 999913478834339920) (lf 16040902862) (lf 16040902862)) (lf 5771788299)) (node (node (lf 6778429477) (lf 9150503900445091135552) (lf 6778429477) (lf 6778429477)) (node (lf 130305886871749) (lf 7674584206371291693076) (lf 130305886871749) (lf 130305886871749)) (lf 2105533) (lf 7114244107))) (node (node (node (lf 1237127) (lf 1008900880973856812) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 666609712007053320) (lf 16040583343) (lf 16040583343)) (node (lf 6510321693) (lf 972867685371379744) (lf 6510321693) (lf 6510321693)) (lf 3506497)) (node (node (lf 5570224147) (lf 136347495383092) (lf 5570224147) (lf 5570224147)) (node (lf 1414164371814629418) (lf 114354578259976) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135805726957799) (lf 891813892429758502) (lf 135805726957799) (lf 135805726957799)) (lf 3391869)) (node (node (lf 103364630364300) (lf 1035927976699150390) (lf 103364630364300) (lf 103364630364300)) (node (lf 56630687899719) (lf 1071975465952673800) (lf 56630687899719) (lf 56630687899719)) (node (lf 974899) (lf 1044949475913236548) (lf 974899) (lf 974899)) (lf 9060286522)) (node (node (lf 1035927981061849222) (lf 1035940071326974024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 7969885233938512265236) (lf 6375989323) (lf 6375989323)) (lf 3482023) (lf 774704902646890524))) (node (node (node (lf 80999653353768227677749252) (lf 1008900880973905964) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 81366008102920) (lf 105564995944592) (lf 105564995944592)) (node (lf 12986944728738332016672) (lf 122058139484192) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3457357)) (node (node (lf 5838659603) (lf 112155958018100) (lf 5838659603) (lf 5838659603)) (node (lf 106115691372703) (lf 936839987327189000) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638249700) (lf 855785096081817648) (lf 15638249700) (lf 15638249700)) (lf 774704907143184412)) (node (node (lf 14966579351) (lf 125351037042746) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 7453250294686092181516) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121147447) (lf 1071984269562069086) (lf 8121147447) (lf 8121147447)) (lf 918839886160166976)) (node (node (lf 783720904639398026) (lf 1008918473160179788) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448841) (lf 972859988789952534) (lf 5436448841) (lf 5436448841)) (lf 3490073) (lf 819740898920677404)))) (node (node (node (node (lf 1597573) (lf 918820090991411228) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 126450951569494) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775721031) (lf 936849887629803542) (lf 52232775721031) (lf 52232775721031)) (lf 3375405)) (node (node (lf 1302667) (lf 8412634126500250615852) (lf 1302667) (lf 1302667)) (node (lf 11437512780695877238806) (lf 101165136265224) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 13134604257418382426180) (lf 7674593222366639472676) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424615)) (node (node (lf 1261056276323024916) (lf 864791188308705334) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1153027620231119024) (lf 118759604551688) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676941) (lf 936856486981271620) (lf 15906676941) (lf 15906676941)) (lf 1008900880973791243)) (node (node (lf 11476983971) (lf 918839882200711232) (lf 11476983971) (lf 11476983971)) (node (lf 59928820162629) (lf 6493947549655459119124) (lf 59928820162629) (lf 59928820162629)) (lf 141303956185305) (lf 112159246434380))) (node (node (node (lf 4630814725) (lf 1008892085552283676) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 15570214920) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 8191291199919214952470) (lf 66526963769417) (lf 66526963769417)) (lf 3359035)) (node (node (lf 3288604689) (lf 918834384642424884) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 891797393312530440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1062977070777794724) (lf 1044942876695887908) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3391859)) (node (node (lf 18143888187405) (lf 100061330079798) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953832472922519257092) (lf 936857579513495560) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407076245678) (lf 127557845844056) (lf 131407076245678) (lf 131407076245678)) (lf 126450682724363)) (node (node (lf 94569074278532) (lf 105560230510656) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323533) (lf 7969741118750436147220) (lf 130306155323533) (lf 130306155323533)) (lf 210014640652382) (lf 123152416636939))) (node (node (node (lf 598025) (lf 819749694074175532) (lf 598025) (lf 598025)) (node (lf 401453) (lf 738667307118723080) (lf 401453) (lf 401453)) (node (lf 15101321423) (lf 972868784883023904) (lf 15101321423) (lf 15101321423)) (lf 3227975)) (node (node (lf 10403111059) (lf 1008911876090232884) (lf 10403111059) (lf 10403111059)) (node (lf 12953559213) (lf 747687700647411720) (lf 12953559213) (lf 12953559213)) (node (lf 135805324288167) (lf 7305793449980110340134) (lf 135805324288167) (lf 135805324288167)) (lf 3506557)) (node (node (lf 2214846491) (lf 1116992771199942710) (lf 2214846491) (lf 2214846491)) (node (lf 127007486173379) (lf 6051207673089068548108) (lf 127007486173379) (lf 127007486173379)) (node (lf 13651122103079349665842) (lf 8191291226307494019142) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 112159514787898)) (node (node (lf 2617548809) (lf 125351037157448) (lf 2617548809) (lf 2617548809)) (node (lf 14027448519) (lf 1044953870738587668) (lf 14027448519) (lf 14027448519)) (lf 3178765) (lf 8412490002516081475612))) (node (node (node (lf 112710479126669) (lf 864785691287486508) (lf 112710479126669) (lf 112710479126669)) (node (lf 3557187619) (lf 792714901499052040) (lf 3557187619) (lf 3557187619)) (node (lf 141302345490641) (lf 127556100014112) (lf 141302345490641) (lf 141302345490641)) (lf 3359063)) (node (node (lf 84023517546408279781031942) (lf 112157300195380) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144030826654) (lf 792726996127137800) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030076604459) (lf 127555698294832) (lf 61030076604459) (lf 61030076604459)) (lf 864776894657298443)) (node (node (lf 4362346525) (lf 1008918473160097850) (lf 4362346525) (lf 4362346525)) (node (lf 12101460473106039095364) (lf 7453277316283856453644) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 7986798679) (lf 105562445103168)) (node (node (lf 26941055131685) (lf 8412724216084984234060) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 6272631657866327261206) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3473693) (lf 8412535038512355262492)))) (node (node (node (node (lf 1204363) (lf 1035913683047874588) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 1026943867457142880) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232641372183) (lf 1071957876451164182) (lf 52232641372183) (lf 52232641372183)) (lf 3506477)) (node (node (lf 1433735) (lf 1008900880974135340) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 909809593067159560) (lf 105015777091751) (lf 105015777091751)) (node (lf 13134604257418382180388) (lf 7969759141945038684196) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3441003)) (node (node (lf 1269787) (lf 1008906378532044854) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 891817184522125320) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 936857586492899398) (lf 1957999) (lf 1957999)) (lf 3892740107)) (node (node (lf 15235113123) (lf 1035933474257174592) (lf 15235113123) (lf 15235113123)) (node (lf 100344237589254090412032012) (lf 101165002129428) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1153058410315186392) (lf 1117004865827602439))) (node (node (node (lf 11074183301) (lf 9150620974244193681436) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 1071953476190060592) (lf 11879702695) (lf 11879702695)) (node (lf 16711950553) (lf 1044957169407737878) (lf 16711950553) (lf 16711950553)) (lf 3522875)) (node (node (lf 14026940557) (lf 100062672109620) (lf 14026940557) (lf 14026940557)) (node (lf 12886417590) (lf 127553683800072) (lf 12886417590) (lf 12886417590)) (node (lf 61029808136231) (lf 7969930278730879074340) (lf 61029808136231) (lf 61029808136231)) (lf 3424633)) (node (node (lf 10477894764999764770828) (lf 100062672257078) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369609413) (lf 1071965570347876360) (lf 15369609413) (lf 15369609413)) (node (lf 202317522370640) (lf 7674737351848366751806) (lf 202317522370640) (lf 202317522370640)) (lf 9329000500)) (node (node (lf 125355869642884) (lf 1008911876761583680) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062963875027697804) (lf 891813891221798932) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 17249018049) (lf 1117018060974129252))) (node (node (node (lf 352267) (lf 819749695953223724) (lf 352267) (lf 352267)) (node (lf 4362477585) (lf 882782497342062600) (lf 4362477585) (lf 4362477585)) (node (lf 53332690051153) (lf 972874282441244704) (lf 53332690051153) (lf 53332690051153)) (lf 3457353)) (node (node (lf 3556941843) (lf 1116998268757737524) (lf 3556941843) (lf 3556941843)) (node (lf 35738356244535) (lf 882795691481792520) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870068535266394310) (lf 1044943976341749798) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408255)) (node (node (lf 2080595991) (lf 1008911876090232890) (lf 2080595991) (lf 2080595991)) (node (lf 126457663250566) (lf 828747003226963980) (lf 126457663250566) (lf 126457663250566)) (node (lf 16510632114) (lf 1044957172628963398) (lf 16510632114) (lf 16510632114)) (lf 125351036928011)) (node (node (lf 162730271342600) (lf 1026943867054456904) (lf 162730271342600) (lf 162730271342600)) (node (lf 14966972619) (lf 7969687076654419230742) (lf 14966972619) (lf 14966972619)) (lf 3162383) (lf 918820090991247388))) (node (node (node (lf 112711552966797) (lf 8412580083304722071596) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 891794094777597960) (lf 12282388627) (lf 12282388627)) (node (lf 140752589668560) (lf 127556502716448) (lf 140752589668560) (lf 140752589668560)) (lf 3408225)) (node (node (lf 100066162565254) (lf 126450683002932) (lf 100066162565254) (lf 100066162565254)) (node (lf 175926223028272) (lf 999892582073188360) (lf 175926223028272) (lf 175926223028272)) (node (lf 13355929156955920744490) (lf 7969885249331675054128) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 1008892087498440732)) (node (node (lf 6509830161) (lf 1117004865827602490) (lf 6509830161) (lf 6509830161)) (node (lf 12175202411205714526218) (lf 127555697999884) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16712130743) (lf 112159246352456)) (node (node (lf 11068262641749675245580) (lf 1026932872340865100) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1008921229322190992) (lf 1044925283570057238) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211553) (lf 918820090991296540)))) (node (node (node (node (lf 1597587) (lf 8486421093999130017820) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 1117015860944126048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215052822) (lf 7969876227838769135638) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3424565)) (node (node (lf 1695919) (lf 8412724198492798189612) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 127553415331848) (lf 135802102669479) (lf 135802102669479)) (node (lf 130307766132933) (lf 1044931881579446308) (lf 130307766132933) (lf 130307766132933)) (lf 3285391)) (node (node (lf 10671595675) (lf 864791188845625398) (lf 10671595675) (lf 10671595675)) (node (lf 13624713411) (lf 891820483057057800) (lf 13624713411) (lf 13624713411)) (node (lf 909415) (lf 1071965575314260038) (lf 909415) (lf 909415)) (lf 4832264203)) (node (node (lf 55528894275619) (lf 8265060184905422045248) (lf 55528894275619) (lf 55528894275619)) (node (lf 100344827939109294114897932) (lf 999880487445200916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1153058409375531192) (lf 125353386082390))) (node (node (node (lf 73735) (lf 864785690750517292) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 999913474338046032) (lf 12819226795) (lf 12819226795)) (node (lf 1818778) (lf 7969930273233320935450) (lf 1818778) (lf 1818778)) (lf 3375425)) (node (node (lf 1543675923) (lf 5771837492) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 12348293128) (lf 136352328261814) (lf 136352328261814)) (node (lf 13208400242012120989734) (lf 7305703377987562766374) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539321)) (node (node (lf 103914386186389) (lf 918834386655871030) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026932878448541828) (lf 999913472794427400) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 202317387923504) (lf 7969885260326791331908) (lf 202317387923504) (lf 202317387923504)) (lf 864791188308672523)) (node (node (lf 127005875298467) (lf 1116998268758081600) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 1044939577087213588) (lf 5436465223) (lf 5436465223)) (lf 3227907) (lf 1117019160754192486))) (node (node (node (lf 1400971) (lf 864785690750566444) (lf 1400971) (lf 1400971)) (node (lf 105564995961004) (lf 999876089398525960) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332555735073) (lf 108863999754272) (lf 53332555735073) (lf 53332555735073)) (lf 3260747)) (node (node (lf 10537312389) (lf 125351037042740) (lf 10537312389) (lf 10537312389)) (node (lf 4228341807) (lf 792724797103849480) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266164902) (lf 1044953871946547238) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539327)) (node (node (lf 10671579287) (lf 1116998268757737530) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 7674584201973245181964) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 8781623070961850581072) (lf 2023543) (lf 2023543)) (lf 136348502523962)) (node (node (lf 32438747504683) (lf 125351439925320) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040845519) (lf 101165136347158) (lf 16040845519) (lf 16040845519)) (lf 3326223) (lf 1035913683047710748))) (node (node (node (lf 7527046286980976582794) (lf 94563771940908) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11363716796102272647188) (lf 999880487445102600) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7181475939) (lf 127556636950560) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 5972877333) (lf 1035951066443415604) (lf 5972877333) (lf 5972877333)) (node (lf 106115691421873) (lf 891809487940616200) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315742797) (lf 1044949474571059248) (lf 7315742797) (lf 7315742797)) (lf 94561892663307)) (node (node (lf 2886000675) (lf 1026943867054456890) (lf 2886000675) (lf 2886000675)) (node (lf 927853687049044106) (lf 6124994653782087483412) (lf 927853687049044106) (lf 927853687049044106)) (lf 206716307161204) (lf 9328836680)) (node (node (lf 11068532859376786243596) (lf 1117004865827848268) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123159329734800) (lf 1044926383081701398) (lf 123159329734800) (lf 123159329734800)) (lf 3309863) (lf 85769020981276))))))
set_option maxRecDepth 524288 in
private def p25764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c036427f8aba09fa13ec55d04f90a062ae828084f7157413d457f8ab215fa2c1c5590b05125e2ad8496891f156c24744918ab61242342c6b90d1d19c635c86708cab1ae432a462b8d7218aa302c6b90c09179635c85e48cff1ae434246658d921b1a32cc6c90cc918463648610800b1ac400245d78d82175a325c6c10cb1192632586488c6f192c31b46258c96189230cc64b0c31182632586088be7192c2f9467d8cfe19f2334c67f0cd117c633f85f08d271aa434c46918d521a42333c6a90ccd195e35486568d0f1aa4343454f8daa153a345c6d50d2519b636a868a8c7b18f433645f98d3e17e22dec6c30b79168e36885a28d971b3c2d146c78d8e168a356c6cd0b4516fe36585a28a9f1ab42a740058b7e00122dec5bd000938262ae8e089b4f00dc6d34d8980963622040c05b010101f602d807c838701240e1437f80c20dfa0e5c0490395071e02481c6838b01240e241c9809207220f5c05f03d5079e02f81e683d3017c0f440f9808e03e203dc05b00f501e602d807880ff016c03f40f3808e03ca091c05d02450d56025835486af012c1ab4e3180be38c26cac3231b2935b60248d6c9ce3143c2d54e6f875a0fe2736c6210c2b1aa430a4e6b8b7239a61678d7c9ccf022c29746738a260eca1acc04b06b118ee2ca8438861f19cc31d4307861e169c18346618c7a1982732c053014e07d401480669cc7087c05a82649cc3032c0114e5f87b6138272ec0b907a2028232dcdfb00d508ee11d82648bb31aac325864905f5020e04185d90d86196a72dc0b51ca539664ba852512e5394e0248237014105660ac80551ca5395e046809f04c11a5634a86c91cab1b5c2d74e5381860a1c0774e51804a01aa727c08d04c9177e2ef80829c9b022404d82608baf175c04146af8d921abc2a7491585b62452725c03701c1392604e809b0a5918e634f86388cbf0014041865f0b79391e18082c09c8b032472040f5808e03d2721c09f07f93906023816701e51936358864c9c7f062410e40f1819203c2328c63d0ca138f618082649bf737ec0414e3b8bb2020a6c6c08307de36342eb4e2380be388a71cc297061937b60248dec9c5b026c71641e380ae078a71bce1503aa181c35d4e158ab2385271ac24d05f538ce16c82f69c6308d40f54e298432087c05a8e289c5f1b5c318c6c90c6138b604482649c571654160435180960f3c18e83509c5308dc1324e278d6e190a712c2d90bf9388e0c7823d03d538862bf8e1f8b461ad436486c69c3b0cdc2564e1b8c42181e35486069be337c40bd4e19808e032407a4e17847637526f6c2371bd938562b0857e9c27138c26c4e1189c612a2707c51709b1383612982f68d6f1ae435b45dd8bba020a6e3c55d04da09f2317cdc70c5d382e2b5844d0b653826136827a9c0f05841784e0584e60b741644dd587a614b2369c6d50da637526dfc55904da36fa2fec55d0bf903c6023816501e117f61368e048bc31ac42fe40f7808e03da077c041010617840774e0584f6064c1644e038daa18ba700c09d05e137fe2ae827b1ba615fa2e8c6c30ba137f66ed85b28b9b173436985b28c1735d434045fb8bf61b0c3054dfb8bae1b042e745c38ca2020c2e185de8bb7176c041464f8d62193a6fcc061079a02822f0c5e10d62176a6fbc1a7140117a636185e89beb020c2f4865f8d8617622f5c5eb0d3e197a6f8c0831be217d22ffc2f104720c422e0c5c10bfd37ce36b81b78d921a52078c29901e106c60d8800d036d37c636085d69bdf022c1784ded830e070a6f5c0490486061c0e246a78a72171e2e386a69bd3112c23b4de7897a074429c4de58ac216c46f1cd770af93786025831d06a9377e0078021035d37762d88ddb8da61734362c6c50b4535e62b08d7885d70f6c23942e985d6026c1744da9813a0bb2316c42f07d636a22e5c5cb0c5936fe164862f0b9a1acc2bf41939b7e18ba0c8c1910326155a037c2d100dd37660768a9a9baf111c0b884649bab15842d94dd38d6a1876364861c8b8b1adc2e2864305ed374612482f69b9f15bc1a3841a9b9b05a46e182ec9b9715dc2db82b50b3537260c580229b8f173431f4dc58ada16ca313c6d50c4d370e04f84528c3f187c17c85c50c8537063698dbf8daa186a6dec27d031b168c0c6861e8bcf03b414645c98b92179a6ddc04f08562a6a6dcc5c50c560a32337c6d50cdd36de35c861e80df01bc0a34db58ae6109c076841c9b67095c0ba82fa9b63143c19b83b29b5f10dc2da85969b5b16bc29b8dab8da61b543504da98afa0ffe23186b70d7219e21fac3f5011a0ffa6d3c0cd01c1369606480e08b3f16d42cf4da381c200740d94da1859e16aa6cfc361166936760258350899b130c26685569b37024c04c80229b33156c24b8d978b461a140c6c6b90d95062e0c5818d0aad365602583d506a1364e1ef80a09b2315d42ce4d8f87a20ff26c6c6c10cd5362e23785aa86a7012c18e83529b130f3c1a84d878b460bdc36386c90c81361616985aa9b070b442d54d818ab215fc2488d7f8d6a1a0e36486829afb144c2d54d7b8ab2158427085171af315fc2d88d778d6635d636a86d28b0315642b2842d0b0135ce2ac842f0b0535c62ac85670b0135be28382510a7d35b60c7823d039535ae6b5892f085e250a6b5c425085224c22bec5590af935a61f383eb13e9) (q (ReplayFast.packedGroup 6 0x1012777c5030a3611fc77784f09e8f146c756847f0d021a2c2784f458a3212042784f4385a6144c03b821c9e830c2412485389e7f345458a835f1a3d06362ae818c9e7b19fc3524f3b8aea3ce62db85989e6f035413f4f358b7e36dc13d4f33886e166a5b1c1f516c53cc60d184969e5f0f9c29b4f2d8896018402e84409e570c5c32f4f2981da304a793c2d1028d3c9636584649e4735d42d84b4d972e2e440948b4c9e431ad430e8dc69e3f09f478ec6250d7e15f278dc5110b553c6634386209e2f09ac06d827c9e2b09ac13e4f138ab20b746bc418d831a3822788c093011e018402e845308813c3e35a861d1c113c362b38e218ab23882785c2d11e093c2623f84908bcf15cc2f34f0780c201742214f0580b601740a344c18982155a781c6ad1e03171c29b4eff8d2618d2353c6a70d593bf63568687091d3b6610e8091010a099200cc009003206ca146c567051936e66dc86d88b97189476c428d851a15f42e586be9df70ff41db4ef984da36f277bc091010a098277ac5c70d593bc62ac8ea89db31afc2bf4ecf847a063c0e24ec18a0207843628e03058d06560ca81970aad3af60c381c49d6b3ae4169807a87f7114c04483fa88c312dc1a540a7814e02bc526445b88b6118459f4eb382c2048a2dec5690b610d2668883691a49055e1ee83568187030c0ab80411c76176c07785bd0bc20d240de4eaf8a0619a2369c6d30d6535fe6bf857e9d5b11fc24a4c1f8a721ef62e386ba8f770adc2cd47b386da0da460f46cb8cfa1b2a3d6c4890f4715e42ab479382be033c07c478987aa3bc23b9c5450b5d1d661088267816a01f212fc2670116097a397cdb70c851c4603b814a8d371a6c18846f99aea16ba34dcd9308f119a623e84908c2f19b434046138cfa1b7227bc5b70b550e6e065812283fb146c2d8413b8c261a6c759839b0be2014c0fe86f900aa04ec27b81710f590e6e0fe86f91d6a1ef4223839a8c27016402b861289ef3ad421b87bc83fb3ad43de861703fa16ac2da87ad0b6e1dcc3ac805500ae0b6416586370dbe382c3d143978d263b320fec05300ae13e40fe87b30a223b3c388869d0c323b020fec4f91d6a1ef402c805703fa144c3dd87931d9a1a6c334839709ee0e6e3d684371d650e5e02c805307360f9c3c441fd8e22156c27c8617072e035475a87bd1d5a18642d184f70f5a10dc202872f065207f2756c71109f23ab230bc05500ae0b4c388872f0eb209b416686350c2a141c75e4397872e168477a87ad0f121e8c1f5856b089a36b428d87ba872f185c2d583970295185e27c86171dea1eb476c8ea70f661e4c2ad8eae9deb3ad43de8ed7886e101a30bc6630d163b3a1cbceb50f7a016402b85b50f5a0e5c38880770f26141476b43979d6a1ef42db87730b6a1eb402980570a0e09440fd86170c3219a42d1855b072e1eca779c3df0a5d3bc619183589d673acc2034eef891e3bb633f86968c273b343dd41fd8a16014c02b81a903fa184c6db867f04fe152c24a4eeb9d463b2c1cc4ead80a6015c7564ee98aba1ab21cececb07393b9e1d083f49dcb1ab4771c5c70a7d3ae605b807c9d5f13e475c8eae9dc31ad470a4ecd89f63b3276fc2d905953b3e02c805709f23b3a76ec5050b7d0e5e02c80531dba102c19483370f121e4c1f283969dbb11143c98edb866e102a76cc05900ae13e428787931daf1eec7538ecb1d993b5622585ae9da709ac16d828c9d6b15842bf86b50c623ad2759c0d50e5e1d647598ed18c6636dc6e34ecf8f763b3628d84f49d67015402b8eb29d971a2c3314ec9890e008a763c3e90a0a0e6a762c0df08153b0e243848500453a962238ea49d6b015402b8eb49d83093c0fd4ebf80b2015c27d84f49d7b014c02b82d105a61dcc3888ebb84a207ea75cc6930d593ade362826d1c060b3275ac7591d671cbc758c26d05993abe28787bb1d461eca753c05900a63a9a751c05900ae3a8a27bc4f900b2014c02b84450f26144c28787110f761ecc23f84f70d3a1864756c1a303f93aae35b86969d53387c2be4ea787d20e6a752c05500a605cc09d4ea388fe13da703c23f1c0d3a8600581ae9d3f16a41d94e9d806a01ea74dc037036533ce1af836519e514ae1e9852a9d33057c06781229d2f144c1dc4e95811a022c2964e9384720982748c0a900560e440354e8f84c23a3604f83f89d1705940794e8987a2114a107c20f0b550c9619285569d0f0f3c1ac4e8581720992741c6991d0300740704e7f860616aa73ec0b907f1397610885aa9b2708e40b48e5c848f05a412342a7854e0a942ab4247848e364a73dc3db06ad39e618e8e7787b6367273ac26d058d39ce13d861d0c820bda728c59509d936fe045808905d9085610a82130b55368e18e8d9c9b3f008419f46d588d60ff2368c5f502f51b3e00981ae843702241784217843616a410b46cd8a061992364c24705d91b1e33583ee8d87059407b43218642155a360c24705dd1ae6365867d08c518e606480f28563165427542a98552154c158460d8c1a18e4171465b80a6196a358c5671b7d056611781588d5300dc6d1469f80a6394234cc037035d1a3e1b68d9e8927156c24944958ab6125208cc055023101ae029806a83cb015c0f2411b80aa046a033c05300cd0d36022834c869701141a541bd808606f21bbc05906ed01a6029806880db) (ReplayFast.packedGroup 6 0x29ac513817d0306060453486810d66128c249857d0f6d0a2607681bc8303060c0c0854e80070124535804714c6289c01e86e30f520a14144822f050e176c077864f00060314063834d097212d47eb4289944e35e2142c4b70462176c327834d00060c6c18c80ef05120a147ebc57d0a9e1aca7eaca7d06c229ea7e9c3fd14f52fa622a8be89fa316ac65bc2d101c12fa60568be9196d075e310860703ad3f3e7e285aa996f02b41f58cb70132021c1fe843916793f3623f84fd09213f2e24184a89f033e045764fc989da13ac24184ac9f8f025c04384ed0a2209827e2c0e11f870b441604cb7996e3e5605684389f1711f42474f75820230b265bcf9506ca0d7c7c58f7507d60264043804900260ff466c8d451f82073c65b4fc189463a6a7cac0ad17d20fac04c808700963f027c5cf8b1f293f061fe8d4c9f2b02b45f4804b015a10e46aa4f8b815a0d7c1b28f8b087235227c5c3651eea0fac04c808708060ff46ae4f7587d602640438f751eff0ff45e644df8c3a0a0226dc4df0aa2136a7bac3eb0132021c0258f7507fa2f127bac3eb06be19345e18f75015a13b27bac049175a128c0e78ba69817302c0808c5c9edf30440808c649a1f0d7c6874f35828601e2798c4a31a4d106e2a6854708353c860808c709aa7127c2d54c518096011c5f180fd17312ffe2b085ae97d310bc21187a894eb144c03b83ba8107020c1bb46e1812e025417e82ee85770b4415d46c18d6a197630e827a8b87069c70444619e42160a056c65d1aa629d42ca80ad08c20d8c1ad8b0908061d0a230c5951ee906d67cd8b0a815b354c53a8595036a0124023874301aa02b415482d50e8e1d8c7bf871d01d3187c6e340ad812a06d46a98a750b2a19740258049008e00f43708f7f0e82317c6268abf17be0efc14380ad01d203b462d86c118d608c42e1846094eb06d46a9804917fe3cc45f4810101fa1d8c38e8ba1080629d4140861d0c82314417d4be997fe06d47bf8099012a011c2298be89e63025404c8f3108a62b2a798cbff036a3dfa5ffc0950cba02642298bfe9783011c54f4bb78342140479a4a758336069c0d087831ede1c123d5c50b1e611e1e025878706c60da45e04787809629dc1ad8a748e87011c7ca41b5808e354c3c385950b1201240da82af04d20aa416a865d0132025422987430f021dec3a38e0b0dae18c41648777822e10fa3a1cf8b06c62c420dacd530f0e165432e8743036a0d8c1b4804b008e303468680fd08062eda0dacd530f0e16542db865d0f021d043bd80ed1f821eac3c18fc305a216ac0da83e90eed06d638e8047036a144c5f981a90e093f0e3c080470de605c45ef4fc18092011c5fd47438f0e1d0c3a08fc10ef51d0e6a987870b2a19741f587429f8303b46a98595008e2a3a3a1c7430f3a011c0768a8e81cb03a4072865e9f370d8c1b48d0c9e73140c79247878f0e355e2bb82b51e711e1e6a9865d0f0e011c6ab8363153e0d6c594840315023de607d8acc9aaf012c0278b3497ff012c6ab836316911e1e3a080471ef201243c38bfe9edb3c6c0d947878e3a011c003801303761e1c2ba8f6d0f0606cc0d38bf69aa7011c7d38d531f82372c3a08f9b0ef603b46194fab839e3eaa7e0cd531f4e3dfc7cd8c849aa73e9c32e8f9b1aa53efe1298b009aa7012c5a183631aa53ef6025804706c63eee6138fb9820231ea7dbcfb51512040c55d4fb58092011c082810d17b539ce1358e729f63094c17d47ab89c63ec41f587aa97db104c5f64cbf809601245728c8d991a074c65f4fb3809601241b0836d15c93ec62718f709f5f07340e78b009f5b3c6413d4fab808e3ea65fa8adb0202311a627c049008e2ba45fe8101189d3e9e7d2879d08621dea7d2c42708561e023d5c74303761eaa32ecf9b0cb93e7e7428d008cbb19747cf8c2f1f413e8e7428cf89f43012c0238b43153a104c5994f9f8cba3e7c5a18047153a040c5654f9f809e1dea6a7c2530ed530be023804b0132021c1fe8d5b185e353c1b28f9d88261dea7cdc099012a114a7cccb0f02062a3a32ec099012a114c32e4f959f223e5453880471f2f03ec5474f95808e2afc7c8cf910202041c5c14f91972e03f45ef4f8f953203ec53d465d8cba16547c7864d167d3e3e7c88f8e9f2704046334f91820232225cfc0fd02022e7a37cc047153a1be45654f8f808e30da37cc0fb14fd19d637c86749f1b14b426f4f8b8096346a7c4c51f0b5d3e1e16d8dc51f0b0bdc7c1c6490dbd3e060e68b04836b001c009850f0a2606d2388c2d30e213dfe3c081790ec53df60808107170d3dee6db86789ef303b43bd4f77812e021c1324f758096011c6068b0b0202317a7b9c1d1039e32627b8c74103761e1a7b7c511095d3db602580491ed7120c26e4f6980962c2c7b3c1d119d5349e003801303651976693864d8132021c1fe43bd82be03ca197c3bd07060ddc197864d0cb93af62688ebc98b33164628c1d118a1399e0468e669ecb0304095811a9ec706440e14f61819a00340704f5f810e021418f803900453d7611581bc9eb704fc1cd4441822e0dd42204f598d5a1a4c2784f578b7236827aac57709ce165a7a9c54b04fd3d4623f848e9e9f3d3c34384910a8a152c2bf8dd304fd3d3e31086bb04fe151c2bf4f4d8b52169418646958d2a13c27a5c6a30a7d3d262d283bb08e2))) (q (ReplayFast.packedGroup 6 0x355218dc35f06ca3522062c44b08ea0312001c3650005031632680c506363e9c0238ac9167a2a6c22e84170f390c6e023836306ca1e62062c64d009603147d38fbd1a990316225804b008e2b14598845b152a10443ce400386c63572000c00306360004062846f0e42297423c835f06ca11bc04b80870022001c513806b0b56297c65b8262944f026404b80871a223a1451383f8955b040461a4a5d8002031439083650092011c52e8a7f980a07445fe4a5f8022001c16980e094bb0004062872106ca29740808c5694bb0004062872106ca313c0e880c494af142c0d4828114573c6424b475f86ca0d8c0248cd903a233f2390c31b00020314237872108f1082610486988e430314000804700963eec062804b008e1c8463f8101185501ae04c808700d51c86062836b00961c843af8c70944f0c0c6be82608ebf012c023810118351c86043809907f20c6c0018001018a11bc0098fc107561d7c39047b78022001c070475f8492074465f47218b5600440038cb70096011c7bb8105180511be04b804b0b721c843af87b708de3e8a3dbc04b1eee33d41b68cf68ebf16e404b836306ca1d7c2378f7719f91d7e7cf8d5a8e430124390836306ca07443af47999eea32023afccdd08de3362390c7210e97012c0828fb88e43012c0238c2718520db42378c24818b000418d80030096004c0628721166210545978b3506ce2c7c7e08ad908f216e47bb8739839a2bfa390c0130e422cf45a2835b164a3f0456d847900922ba42dc8f77039a2c02390c04706c22a640818ac68e2b1b4c70a46af80962c2c5878361161912e60818abe818b026404380c507f112d657c81f10e1512ce59a835d1651031600080c50809106e04380071e69031e1818e84818b000c18d8001018a0e841d580c68577025c00981ed03ce0aec52781ef14a1031e0638d8a857707c40fa8ad0841f1dac128870a818f02547ad8442818b026404b80870096004c5a18b331f420d841ae8b3f16922c9c7e084750b4a169c2dc8e850ed60fe458183ad04a20884385406b87560fe2000c31b000612d4000846b08e22c445658b49012e16540358b031d0a3f1c73f406b808e2a740a88099010e004400380af1c560fe42018b271fa20e040248aeb044e012c5998097007a004c3db8513075e2cec0f38a5f078a2bdc01581f10cb5000625a8003000201ac59f835b08062c9a035c003063612d4000846d018a0d6c063806b08062c22063c04908062b8a035c06b018e100c0088007165216ac2ca8fc4818f021c003840316521654276850f0a22128403e8ad70052295a035c047018e100c5948a93158605440588595077e00f41078af300ae08ac2eb85cf09da02640438015000e143c28884a100fa0dfc56b8a57164207cc1c3806a841f025c00981e70a2213b2063c20f0b56165406380970022001c00980e108060b4c0f38af2841f100c59440c7877e106c063838b057602a4058820f1499106e1df80b3057705fc1158057008e004400380e1080616ac549813f05762ab414180c28717025c0438260818f100c57e40c5863611b400184b50022001c5868b410b2a3f3c25a8b0d1682165425c84b500062c345a0840316461654008800701c20314063843b027a2ce41c58a5c818f026400a837f088503163cc87211c2a1ad430e8dc70e95000625a804b165e12d40258b0b166a16545998ac50162011c54a815100922b94515803d144e106c3d485611c2a1ad43598d750b6616bc1178287078603bc2ed8001018a031c2f086af096606f220dc4b50096011c54a800316160c6c5998ac501622cd42ca846d17d2039c20d82c10096011c54a815100922b94008800705e61ce4070812505a205ec2d585f71f8e17a457f8f4d0236073416a85fd0ebd106e25a804b08422c2c5628b350b2a15942be86b50d6618746ba866f0836012c0248ae516161c541178227162e391c57f47158b66000c5f4804b1666289c05885af07861c52513c04b00b20154596843b155d1c560258047152a054401e85d70bea012c0238a9502a2004400380e1024a05ec16c827d0e2912d618d804b008e12d41b4835f144e30940808c78944f012c023846b1852040463e47b78132021c1d183f8896b000c25a831a8dab3c746e345c187f212e628784ec896b100c0258047096a0d8c7908c1a896b12d460e810118e512d62358c21020231d218dcf950636026404a84b506c6114c61744b58132025425a845316851066169870c86373e5420280030096004c18d83e10806105425a84188637000c04c808707fa0c6a25acbe9015a12d43d8431b809601240098cd3165e100c18d44b588521e7220ccb3106370c647e081cf06351056025804919aa3ecc669431b99660db465843199aa20db46aa40038006060e0258a77008e2e140808b9880070264043800306c60d940c18bcf179a1b545e841838006060c326835f06c62f0c18c8f31174d0c6602481cf1759060e0018363008e060c1448f7d17350a2623584068307011c5cf8b8a8303128c534400394fe000c0568fa7087229f2001c04914d6011c5318a71007a299c0a8810314fa11ac53d878715020efc1ad80b10b2a000c1a3841508320604144818300b2015453c843b14c90a260248a6b012e021c117822714e638f4537418382a217742e08288830329f453885950092) (q (ReplayFast.packedGroup 6 0x3fc1a6438b8cfa191a1a6c00101f62b2215dc00101aa1d0a142c099010e39ba131c3a107f1095e0fa8066841f35041b48d5080570004015820f01aa3142107c001020e00aa0acc3eb0ded039604a80110282048a062c1cf1935030e00386ce809b04bc0528068805700040258047152a03ec56240018132021c00083fd009e0134025802b16162c241ad8b0c80570134027802b00962cd4594835b168100ae062863b0003013c02680c50002012c357802b01ca2b14561844b159a16540618abd1eee095c18240c3808e0564542841714ce2b342ca84710792089c13185ab08de083c15d80a70185098e225825682b30d6c56340e58056013c55f402b8d5e013c02680c50002012c0aa80e514e22c2c58483c906b60c4c58681590056295410782628057175404c8087007a004402980a50056177c11783f9160e0e04034812502523acc554415980962c2c0238a8f082e0f2404c80970ca20d3425884b70a5e2c52072c6af009e013406280010096039453b8b3502b216a452f846f07161ce456c415980962c7c1428a59005602940aa844b072211c40ac85aa8723012c52c8b1f08ee2cbc2d285b9072211bc1dd8f770ece088457f82510e110a162ca844b041e098c23b85a508de3f22131c47104c616aa107ca5f0835056604c8097010e012c01e801307f20e0428983a303ce2cb457a83c70456196c0f8826115fd0396062804f009a00040ac844b0b4a11dc13180e502aa011c1078a9f14c2029425a42638132021c1d783f8841f031421b80010896095c0acc001018a013402780e50b5611c40ba841702b105d60238a9306b62a620acc04d009e031400086af01ca16ac23881750b72164c1e4815508421ea43b585610afa1aec2e385c102b20eea0bac78714f505662ac876b0dc6108404b8087007a05bc0ba86f5050a29d409e8de504c6083c0ac8aa68b8315643718001079205540628421007a1e3c1f385050a6e05d414242578b4a095c23b44b580a60314026804f0002105c21b83c90d5e108401e8a2f16520d6c5a084710b5613e43d482850427160c3de85368413011c549835b15322a7c23885950b81039602380e514c62a7c3db85951f85039620b809700260394109870b150229841048a5f160a079c25a470b8b52001c0098595035e12e67ab82c08427001c0098213035d039620b85a9097216a45408add095e297c385872503521e7a061c095007a0044189870b05a61edc0918a69148e29940be802f00a6039406146af809e01340628001009601240238ae515c22a245358ae3082e0d6c5738aed08e216542e085a914be11bc20d838b0e160aec56f45c184ae16aa25cc5951f9111be2ca801305821a647ab843884af026404385c08307120c25340c78d76160a026c0c5008e100c02680c70d5e2e32063c4031501013606282570b2a031c201800103060f242108099010e0124023803d08de0d8c1fc8b87175a28c40ad84170f1e1b8c3d48583009a141435d82851e0111be06280c70806060c000804714c6105c3c78099010e0fe41f38a7a818f031420180c688bb011c0aa815b1509031e12b80c508ba11bc06384b915021abe0808ba0897300040c180c504ae117423780c7082e0ca42108595009e0dcc32b86bb0b061ea2063c097008e2e1c03584710b5612e40638b808973011c531804903a22dfa237c45d04ae031423786af09711e760e88bb08d5f19342ca86af17621d7e7e3874b9eee0c161828e7e8d5f01240e88bac897302640438f7e88df02640438fd288bb0cdc0c1836304ae2a0472880c488b3147c25d4183818a100c0c144158c4a0a0212bc0c508062e5c0238b83020229c2062c0010092004c062825708de1abc20a845908ba12e45808b3d15d20d6c5928fc1039a2b6a25cc45908ba112c20784b91f4d1166025844b008e2cbc5988a95166a1164208879d097311cc2c884350f511056025875f082a12e41b681d119e912e602580471f75095e0628001008e095c25c864d0e960d7c1b28ad7144e07446024a2784ae1d2c1b28a270202321a513c0010e96031412b84b90c9a0d7c1b28ad7144e07445d94a27882e112c04c8087144e0fe456581d119e52b5e2258099010e01240238baf17fa334466f8a27082e2b5a3a5c2570096011c3a58c27021a2f8a56bcacb07f11d2e3a58256945b15fc6e9827c8973095c062804909721e6666581d119d912e6025804906ca3da46634257808e12e432680c50002112c0258047144e1e645808b3115360f240ad841715ae095c2d2847484af1b8c516804915d2011c54d804b166200f42d587210b221dac56487a904ae0bd41428de495af2d143ccc00108961e640628aeb160a2bcc2078ad695e7012c59a4aeb8896012c0238aeb15fe2a542088ad695d7021c04c83f90896289c207835d15962bf456bc4750b72353a565c3e1002601ac7e083ad04421c2c2d585910b721ea43b58d6f14bb1ef470a4a278b4e11d23ccc0c50002112c025804714de29dc53184171a9e026404383fd0e4316e423a46af80961abc3908bc706da2f12390c36506c62f2a357c04b1faa29da062c047018a1abc25cca8f09722c3a357c04b008e1abc68c810518191abe02383651edd11be02586af08de0d941b18d2488df34641b68d1688bb000c5a283611681031600080c5060a3dda22dcd4106d6) (ReplayFast.packedGroup 6 0x1014203831f1cc12b9e19c8ec495bf0b3c27b4ad781960382565c5590ab6241a3c6c0010f192b0e000876295633f24257464d8aca19321c5c38b05f52a9e08b8eb09527035413e4a8b8b6a16aa52fc68b0d4129662b682db0b61293606a81170291292e2ae8ef8948f371c518cdd31c29065e2718f6a8313065c0c484a8945f1e7c385c70b0db128a66e085b08c3f187c78a44d789c6120c26b418389c6060a513c1b70f7b1a8c29b47b78b2a2afa3d8c3eb0a6d1e7e2b48f888f2311fc1cc478f9d5e14e40e684bc89af15d426b47879b6e0a023b5c0ed1b75137e26f86b486930d245874767801e06ca22dc1a708b51d7e75881931c111b4e369857c8e970d1c25d472d85b22622394cd9d09c11c8e28d8de48e3f00ec1dd471d8d261b6c2d8471386761c360d684ac8e171adc70a47099b6e09f237cc51f0b791bde3328ee08deb000438e46f38ac23882371c44d11f11b8600086f28d9f3aac76646cb889a18b2357c2dd1c0a1a7e71785b08d1f140c51146519c3e160a326c4251d51192e28184fb120911662b48458865f13f47a34315862a0cba22dc5031e9d0fee1e883fa8733140c1cc420f87c2083a18dc31b08b5191e2828ea68c7715646bc404d804e01321dec4fd1d59033e06783bc8bd713ec7a245c185b63712051c0a30d3d149e1bf831f0815117602a80571d610e760c381c28733069c24842cb84920c420fdc1fb08ba0b2c38f84f900b2014c28885130e5a1cd4391832d073a3a8a165c71f03f613e402c80530a4e1c8c1f382cb0e32094437e85110e5a1cd41968eea859707ec1248f4d05aa015402b83990e76385435a863105961c5a1ccc5270e46170439481fb04923d3416a85a50b520c4438f83e709f201640298437056a101423a87130652112c1cc8dc51aea198a293c52703f5170638f84f907d61114391850f0e5a1cd475181b70a6b1a8c294c51b0a6d149e289845d849e1bf20fdc7350a36117437e84f900b2014c02b81fb0c1e1a2c766445d89f2144439687351d4606dc35185388833068c2858668879308dc0e443af803a002c0d943a9830e071a1c8c503091d0d362aa84dc863314fc3de8582862705fc7ae42bb89f6141428189f6850b15e41aa420f86c6083a12bc51f0a36278a104c5790906135a001c00316821a3c5a2400380060c62103cf3d0a7105d60b1839a82b7155c19081598916008a098c5610c75031664681d1018903be07787c5034e1f3a077c1a103461f72072c527013e14a2053c51f0b621b6431586850516152c25e406b806a01e2015c509091d00562848d808003011c00a80a70056000403583650187041c5f3406b808e2a6c01ec1091509005602380a7005600f400a8a850132021c1fe8363008e2f9200ac001020e00040538047002a2924097806b007a035404c8087029605641fe8a98802b029c0238a29007a108415d802b000219340778a9917820fac2ca875f0f622a3400a80c30dee04c42c186b50a6a199200acbc1008e01245448015000e0cfc25181cd150d030e0538047057600f43268a99178216543af8a8d07d601dc127870c80d700f4053802b0132021c035832906be0ff40ba406b807a011c053802b00020264043806b150a2a4c0618a9907ee0a141c083a114922a5c01383c5062e01342e7864b06ed030e053804700922a2415d802b00020efc5e083eb01623cc4543802d02fa030c546822702b62924072820715060b4c09386f682b70fac000812f03ea10640ac40c38b521d2a035c04701aa0d8c326815a807b029c15d8001069a00f40238049020e2f6c5f5839103a22f7201ec34d08d6011c05382bb005600045428a9d08ba01ac20d80c3075e00f452440c38792011c0438007050a3ad40728a9307020e945418313152e030409383770bd6046a01ec047014e0d3401582bb08d62a7422e83c9150a000401380a5025e2a7c0238049151200f41c88a8d044e38ec2e8825700ce2a1c0f680c280d716a40358208840f081c0438047007a001c072807d15060ea40608a97150a0c5c0a7865e840f025c023801300ae014c545820714910d36053834d008e2f0401580ef0b823cc454345c1808e029c1a682bb178216543af8a8d009211be0e68a88869b00ac0538047000203541b1815b9efa2f92077c04702ea0d7c1b18c1c814f029c00080bf81aa102a053c00101f60d3415d8647000200ac23780bf01aa0264043804901fa2aec563806b050a0e445268abd014e03bc1fb83370b8103be0248abb044e014c20d846b0df2056c1e4841701de0a0c14386e11581191e000864701fa2b32323c0fb000118ee6f185ae88df000407d846e840f081c0f344b5893e13b2237c02b069a0aec2378363002a001c56685950c760cfc24f84b48c770f846d8863a88df0d3401582bb06c611bc19b8acd0b2a18ee1b184ed159911be31d846e896b0d8c0248abb159a128c25a8647157118ee0158363159a0d3401582bb086e00541b180070c760cfc24f84a3157200ac1b1804915760aec25a8647839a2af231dc36300922aec21b83a7066e12d455e85c19a4e073455c44b5860a0b02238c6cb08d111be1f383eb0f21106e23885aa875f01540298057012e02540088013075e292c52881e705a6048a1d7c05500b2021c00380e51d6a0e945584391812e16547428fc706090d3600080fd0002)))) (q (q (ReplayFast.packedGroup 6 0x102a5b8c1ef1ce92d8e6718b6319292da60308b8896c32d846728b7103e632725b0cb6103de07d45b44b6196c207c464b484f85b60b64427503985b20b2281bc121087d0fde04483f69d430b5431d4b9d803a3a825c4c31f0045030e0618b9d14fa04045c440c3a06a030c54d503581f603f45645033847e07aa80ed01d10993a2e1578e8b05551e663cc8b0e942315ac508411d823a0512769c56d1da50be616c82f8a0633acc3978e088b5b342469685ad1a6140b6090902d205f3bec221502d887a10fc1bf81211b3540ae08f843ea04715e413b8556a01f403c811502985b224427b9c985089a25f265ec50d03fd322e65e8ad51ee6322a723c4331c8d409e0d081d4a04b0684704501d918e0784486427784ea09da801c049012e400a65ed01d197909de13b80229f272a7c20b8b3498272c447c98c12a047257c16e892aa043112c21e501f92521494493501d83a60734570501b962633bc0e88ccca03331a458981011829405e01180dd080d405603b83b69d6f157475b491585b2245217acd0919da0bd4632501385b20b1a65eccbd1ee62bea808c2790641403e16d82d91239403631586d8819b03342ab44dd89c615d426e500b84da09ac48b50099e1e38527c3c2531f0d401e16c86f8a00b094c1f38bfea007011c04a82ed05511d8e00082530ec52ffe2828ee48d4f094c353470b8e162ffa800c51b1b593b2616d8ec89fff10b421a887e9ffb0e8c2d54ffb945609ea7fcc44b0e293fde00087049feb1e7c4844ff38a3634d2692cced1a4a14cc6984ff186621012508c56914213fbe23f84f09fdb0b6c17b4feb8a36307c2c147bd8d061ef27f4c1a31e112ce67c185b08f570cb43d543f187e60fc405045cd88961732326c5590c990ef60d48b390779056624481589fa313f47e84fe7865210127f2c70b1be53f8e2858fe28da7158436940c7818e12427f1c55b03523f862df867f8cfe36dc24ac28104f603542a5849508153f7e30886409fbb093c0ed4b278a362c9a7edc50b09fa22a2063c687018d2c9e285855b0cca1b1459386a30d1614e40f78fbc9e473c8c3504b9f85b6146c5cf4fd9849e3f5e02781da9e1313f412982071e113f5608b81449fa7146c2d78fd18c163c223b9c77309e53f3e1268f8488e30fa42384fc784a614e224ac329092919d62b5851b0cea11927e2c51b0ad639527e1c3eb0bb11c7638e8fbd88fe13ca7ddc1a71f7532c627d8cb09f772e1c78c8f089f7306a47d6cfad1e113ece12885d98bb214fa7c4cf8905ed3e9e397827c8bc718742f14fa3890215c428c8b43837612f259fcb3f16853e7e2ad8b269f2b093c29e4f898b8e19121fbc09d07ed3dfe12983189eeb013c59e4f6f84a621ba7b4c24f0a713d761948fc89eb3093c18c4f4f8a3636c27a6c37506520eca7a3c44d0f3d3cd628d8a589d473a8c2214f318ad22742792c2510a713c8633686a090eb093c12988749e03146c2b685ae9cab199472a4efb87ae0dfa77cc2450385398624184aa96ff2dfc730884a8f47120c3d14ea98b46189413d85471d513bae77584ff0a022232775c9f30a1a2282770c56d0b61029e2b680a69d93146c31d4eb584d6159c1454eb3849a0bda756c05b00c202140498efa9d570fa41f588d897330fa45cc4ea7890214642794ea387ae114a73fc433085a23ca739c5590ca139be21c84049cc314344774e47885a10d44e64dbd8aba36f271ec0b707f938ee11a81e68d730fa422286b89c5f0c7c1bf4dff889a15ac28d85ae973310c45cc4df38a362ffa66ec4fb19b93796271859c912713ec449485d8a0e2172549c51f1b5915362a68a929aab09ac2b38d549bc73e142d84dd3834209ea6e0c6a50d6e15fa6d8cc1f1c29365e28f85369b17137426c8d7f87ba36726bcc44d084a04c26adc5670afd2a4e549840a9aab066c6ff4d4f831606ba693c337030533f628d84f10a8a16c267ac42f0ca133ce0d08b8687ab159c1ea4cdf8cca190417d4cdd8a0e22a266cc0db0501334e2268dd6998f0d1c22c4cbf835219762b0865c996f111c2228820996705c479248938a0a141c4494cb18a0e140c451465d9c2a360435a854b0cb9323606a842109be160a09cc1710271187e06d816f0c3d122e2bc848b0aad31f602781148e1315643844c75865a2f9a639c405080e31c618f8c5180720cfa61ac0d51e291c261ea85bf0a8e1c22617cba7077930a648184470fc527d64fa8823088a20c24fac449088e27d2612cf151843035420347d78fae23a422487da8faf111422387d68fbb23ac22487dc983b00ec01b840a983714947a28df30b7917162e2857e87ff0ffc2c14be985b639ca5f3c4fd1afe3d425edcd971ea12f4629285690b5d2f3e22685ae978315dc15a82aa976319b4359474b890214943a5433b895e12a419d8ec8975f069c0278a68974f3c641404b9f9f0a29625ccc17908e12e5e2bc82ae8d831b046b84b8b83522e1e135827a882b10542d14b3f89fa2cfa5bfc50109fe210a5a1cb430a1614244494b43914614344fb4b3f8a0213fc4474b3b80021d0259ccf1904fd2cce1e684728c3f0b6c30f4b2d879a0dfa1eac55d1d510c8e19183d506fd2c9e23f84fd1b2e1242360c26b0d812c8623f84fd1eb12c0e1d0840495fb15d42704af989be15f257bcdd30b052bd6309846295e705c44034aeb80c2) (q (ReplayFast.packedGroup 6 0xa745558aa502a608bc6f84027814a018c179845515322a5453883bf004e054c0a78a9115060c0402e80bb207a10ec54b8387009a175431e83ef000214cc1238aa0804f009c052817b0bee17a42e88069070e2a5c21d8f651505060603680a5007e009c22a82f301f6038c2dc847717762a740aa817b0bee17440348381170903060a7817b0bee17a406040e3820e01b601f85b9156a11e421b8233009e00fc55a85b908f210dc119847708aa01b40718a6280db29ec73c8a7715020efc02280a500a60bcc0678e4117220074005801f017a053c0bd85f70bea17a42e885d70232077c0368067070200a40c0833e83bf088c0f681df14d9038e01f8ab50b7211e422a82f3014a05440bd85f70ba2038c5408a711ca2127c251830514d2399453742338b7211dc23c8e790842112c0319039014a014c17984550de2204440d823314f629dc1df83cb14c629c40a8817b0bea175c1258b81171e2a021e5c0a5019e390453280bd029e05ec2fb85e9023508ce37880a500a611540808bd502f617d42b286d30262160c11986b30bae19bc1e5841e97ab054c3694bbb819e10fa55ac40708d605aa17fc10314c505ae21e83a102d504ce01c833f0a2a008474d8216825315ec27640a385fe3e9201fc133007e16e455a80a3080611d4092840300720d44070812502ea04a403180c917aa04940818bba81472ad4097812901452ad62dc8ab508ea00fc099840320be033c097906315022e360808b8ca0c7418c72844e9857a13a414fc293053e419e2628556a0c70cdc5c2505f825204bc0278a64971f12d41824ab5807e11ac203812502ea04940948133007e11ac55a803920be040c0868b8ea0bf39e461e4ab580720d0407080c915692f5e19f801f01c12ad65ea810102062ad25eaca8317ae0d945ea4fc586063e962d583ab1cf937ee23a8da587a239f25c7cda515051c2611785d6826716e4099840308ea00e409281750252049407080c905fb0bf4086810315050bf655a810117ad04ce0978133080e108421b8b8f1eae0bf419b8709111223947f189e08e1329e43848ef10aca236a53cc5070a06220a17ec12f14f20bf46fd89610ea223626fdc06510c21d444204b8f807e101c23583ab170b05ac21e4a799382019443f4317811202741fc416b879a38ba041c375087900fe09985b908ee11e42258437080600fc04184f902d6275453c888900ca272c19b831694f313e4288831793c227942ad8fc485fb222403289ca82d716e423c84771cf2100c21b803f010604a40978b91019e2e1425a8a80810704bc2dc84771cf204a405280530b563d5c5c78b91019e10ec0b580a3170a0c0c17e8a7714f629e45378a73008a0efc18b83870452020a5c2c1011efa0d8c5c24b8f825e04a4472896d1112028c6e383030c36380c75881f1171d2e560918b9380163e925c8cb93172a0d8c532465184e60b22051ca71019e2e4201fc5b908f2100c2108477089615640978133014a014c36981310ca2054c29185210a62141c2828a7b014600fc6fd4a6d83ce29b282dc16302452e3e5c780cf170140460b380f697032e0481e8a6e96ab015c02a8b549f4b007c19f482d8042007c8084809905a05e44044e118b6a11e211ec4831c21063e0c7823d03853e860e4809b01ed3e1637c82531f090c9e1938443087e12ac77dc31f1df530ee12281c89667113c599843c97772dd4632812f02522eec0ba8c3a9e83092429f4f3d8b4a060a193c43f08860c9c77d4cbf8a0e32fa75fc51b0f7a3f32330c2d50d463d02015c3e7065a14dc79e802a8c1b07f416a905a8bbf0f9c6cb43c78a06146c75043778c4a3822161c55908921bda0f1c51b0ac215642408e150c761c2c6d886b50d7605741258255036e1a442e38ebf0bd612ec6cb83c7008a0c5c2ef86610dee0e141bb41858586061430681e29d4311fc343869320be12426dcc51b1d420c341248db09a1315642248650944f289c2784ccb8ada36e46e24c858322071a060c0c1029e046a5c0c10702022e025fad06b0c811ea60808bf48f03332c1438d088ea3159436a44338af610e2056c43308721e0483180ac8e4b15ac6dc8e0a8867101c04c809508a6419c2198fa1008e3e946198101190910ce05680d50e4a1ea43a8843308c141c67c182f8a0df00043bd443388661e02836c439080d41ae318906984da0b22833d0630f014196139828aa0c70004226877a9ef303f47bc454f8aaa1544157454d8c3a09b42a6854ea0c32b8425b8b0aa0bf3ef482ec19b03ba086226ec4830096012426e505b84920c223c7c47d0a061b5c36c86db0d061a142e3878ea0b3093c2838db08f0300043c0505780ee3a5a7f7c4fd1fdd3ef627e8fbca0ab16e423b47138a261c4a7a8c4fd1ea138762878e1c8c8f11143234f918a223e42565c55d15953ce62ad8f38a0a7118c30985b2a0a3096c12c80a0a09f09b478fc0db1e3d3e9e7d382f8a09b13ec28289fea097088410f825903d5412616c8de2a08f016c03083b8a08b0c6c5a250438f123a1c1d95041890a0cd4253503f85b222f281ec10701f62a3281dc42d086a1dfa508c561142140e6168814aa063112c23a4f97888a19327c8c487035612a20c4c18903d528a616c8a291c1133960f081f894e33e4455f8f9714e1338e221813f0815325e1369038992b06848184b89866a) (ReplayFast.packedGroup 6 0x3e66787858298030b647054bef84da3fea0fac063169e2fbc0fa8c0083e3018c0f88b629f130c946ce4f019e023e063058f509ecb051c018814495a301645684eff83c2367a279c4f31dfe0b1a087c0db021e178c78a4f53864a0d52490c9151241312e1f38318988711448154493834e124c1404c419882310c55e81cf1895310e0e981cd157531066218ab903a23102103c5070a3e081c20c4f319d8612aa795c3e90a6d3c66341861d1ea61242670cce11976073c5a54edd8672102a75cc4490b453a86169814489273c642494e9788923b72732c04f162539467c48538801f007c00780e0861316942d483089c7716e4707c2d1061537c642f8369166137b61ed8cfc96a702e46c7411982322d4a6e0c117058a110c1ba8c1a9b3f13ec7534d938a3214da36ac5110959157e19a8e6e878f15d42af83c712f223cc21c84071c8e035436a43c78aea364c73789831b2610b41e3855f01da15e42ba83291b3e2f9c4bf4d9f866e25bc21c8965080e0fd470c83e71859364e14683c698eb0ca41ba9056851b0b7413980ed085a0a32051c1e101450f1e2bc8d9312960f1c42c8cbf11650f1e2af85791b26252c49883c70a26253463a893a878f15e46b582d31b26252c70a86bb129a140c7f58249078d364e70a86bb0b8e15e42ba89311b0e24ec28283e70a6e146c4a64d87887208ca6a2c1d306e533f60b48452999b144c80a4cc58aaa15441554c93878205742eb4c5b85a20c321d2c3a51d72003c5964263879a098a62cc3f91cd60ff261cc18f1bda087a0c8c19103892fd6267906689ab134c26a855697b706540f543f787420fda5eacda308152df60b482f0969b059407c4b2581a2155a263ced120d1130626384c0923314447e4485f90be2c941b18d4490bf0d6c1af8b3c80db01b45a6472d8e5a26ea099c13305b60b6448c484f909e214416e885e96a7319455f810517bd248e49182dd12ad042e082810b021a2df25a7cb4f03e607bc5a94b4f969e07c45f84b91995a33340e78b12971f31645664b8585b20b6c48b40d381a6048a5c0c2db205111962b58f30871705e41c5846496b30d8c1ad8b2896af0b646c34471888a11c25a1c50f066e411a590c55b16412ce62898d8495ef316c0808c0895df09b47d34ad1878a3caa55ac5111ead294e1698f0494a3294455a8a4f03de294a55ac1f103e62b4a1a6c5530699023e049808f08a529465288ad103ea2bba296c265042d0cee04980910a5909fe287833a83af075c13f44df89be3852559c51b20b12abe3c48e87076d2aae010801f04f12a9628784a6954313f47dd4a9d803e2a5e221905b08792a0e2d082fc94ef0eec1db832906ea3bba536c33106f63a5a1bcc379089e10f2532c44508921fe2386c511067a1c3203dc21f016a01ea531c48703563872493c4fb1de122d616c8b3905f11ea622386648dcf0b645fa82f88b97159c2e58b868dcb23f40d188468c7b069c0d0889e8bf3152c13d45f78a0614144f445f589fa2f6a166c26d03c20b322f4cfd103f917560d390088ba715c45a145d19c36409a2a0c2491d4113a61218f62883f03546e3842115ed0f2e221817508790a8e0c882a2870f00346cf42a384860a8c0e143018062020217ec1a70cb90a5e24182898a1e0cdc253426f8372383a123c511095109061f3853e84670cdc202422f83764192111c2231f022b72111c22303a2073c64f42239926074c662420d84de09f20efc869034e20f2097c0390809028e16e8273058d01b6097806d014505ee28784ae82a7032c21f412f825e028a099c95b05ba249a095c24103d5038e27d80e30d2613c467e85431bb5038e36d86ad0a8216c2052c3cf06ad028e5ac812716ad01b60958c3880cf06840d18906807f370429f4029805222d40d0885a8053069c0d1883a804f16e41798455014a00fc013840300da046401482d10b56019c0f380a3060202f473281cd0ba6074c2fc817b02a22a7c544849f09ce0a5c1218f630aea13a2051c027080601b401485b905a211d423c811907a23f1418640678b720b442528067061a08340d84067894a04642dc84790602019c25283ab0a29019e1d58063040a04ca014c027080601b401f82f308aa028c0f68f570a2200a435481e68053029401480670ba617e40bd814d029e0e6c17e40a3804e100c03680a301c6079a08cc1df1f31028e051806d0b72009c201847508f200fc22a82f3005204640f983d100723f14070801d1c76077c5784119814a1b9437380671b26174c2fc817b02a60544548810d1831028e051806d004e100c01f80bd01c6079c0fa87c681c7009c01c8e828147009c201806d0b7211e423a803f08aa028c1a880e2817b02f40868101180902f61178a8c81470f4401c80a505e63f1405180e102ea007405e82fd029e05ec2fb85e90232077c71d8af1058a2c1a071c0e30b7211d422a822283cf079c08687a8844700e405282f302ea038417e814f02f617dc2e88e650445038e0718101045f040c5804223809e2e740f3cadb02062a1a0efc10d020230420c0ca2b04fd038e6028a8d06ca300a00dc01b067d030606680e08177062c74d406d804e16e42018e4508e901a60ca81e6804f16e4013804d88f20a2423a402780da029401f845505e603ec0718053030211ac73c8027019e40440608aaf15522acc02283bf0532))) (q (q (ReplayFast.packedGroup 6 0xfac287853d066e060c4848347009e0dc22b8c7e1120a046c46a8005120205cc223853d0dc63ce229eceaf11f1148e1298cde8237001448088f9084e23e40028901089a148c48686d30236231445b411b91c6148c4868005120223e4226811b11de04c428f89090ad6039c39987370c5a111c3f0843d206e2b9c1bd81592045148e29188b7056a23e42b5800512021134073843f019e304a291c8f90ad60014480844d01ce0a0c076843f0f2630cc61b85951e51148616a85e689b70dd4810441d8eee1942200c51f1e0508be2b8822e87db03b40be423f8c2a07fa0decd8f07a205de044845282370014480844507d20ffa073c8e311f20014480842707d6039c48684390b0218b435a86bb0d661af42d084450d06195c337867d11de119c2028233065224141b9848f0202152420e40e791c6001448083eb01ce046c22983d111c6013c58685951681046e471800512020fac044816702d2363c0a6811b1fa222da0a6cc830b2a318a08dc005120205e40b888d50fc216dc15a8e0e81cf238c002890107d6109c3988735037a114c044814d02ce058c7248d8f190230b461f8d5f02ee05c4073811b0a42148c6fa41bd91c6001448083eb084e0f447ba417d85ba09cc39241158a0a3caa075c0051202138c471890904a60fac3cf851f1b5614f206cc1bf03310016471823f0fc2136c4868d4d0896170445b804f1b422354129816f05f6190c31f86051aea076c0cd800509f2192c11e8ff4800b170445b8da111aa08fc12987e102de013c17d86430c0a076c0ec817d0c8a171c33885e51a9a112c39887350bb214e41f183ed046223e42158113022a03ac07380d90bb600142f084011b9e06f26d0c4db121a312e21b8dca8b8323e462584db121a03b421b8dba847f136c48685b51a9a112c6f389090aea3e0c1f083d108d6165c271864b1b4222dc2e088d51dc609241278df1109605a4178808b047e3d0c1fc4ee389b624346f389090aea35342258f8307c216d4235859709c6192c6d088b70a7e1a846ba8dc5118b0b7446245c18b82094c77186da9b43379c48484db121a15d42da8d4d1f0611ac2cb84e30c960f846e588d504a614fc6d086aa9f07136c7c1890c9fa303b460785951861379e26d890d1bce0f847c14de79a9a112c2b4851f1bce36b23c7c51f0f1e1e7a7e2c2730bcd3e0e21b8e109bfb15ac16c8e331f0616ca6f3c4db121a16d427c85071b6716ac169884a9897136c4868d4d02ce10dc07980c9080d1a6e2dc82d10d3638ea60fcc1f0afd136e6a6844b1c2a1c5435a84db118a0b6446a85591b661992339c0d51fa9136e6a6844b0e2a379c2d08e150d76171c6a6844b0e161c546fe853f07c2147c48486070a2e15ec2dc8479189623bc6a688e3009e076c0ec819b03723eec48284ed0346136c4258e791b2a19ca625c42118953eee2418e1c9bfb0b5412988d50b7237c2625c5051896238a6f3c8d505b223126a6cd4d0b6a24342b085b911aa094c2bf86bf1b43192471988c49a9b23e46d08f19121a141c42584f9118a36cc6c288d51a9a1f826d0cda1120a379c23a84211e3224342c186bb0cae37f446a8f5910963eec73488ee9f771084471832d1e47013c1b94da19e4614446fe8da111a93c8e78c890d1bce11d42108f59109537f66fe8f19886e11d2757c42b11c537f648685610afe1aec2e38de71bf9389e2e38dfd84a614fa6f8c249049e0c34167884a82d705ac2024de787c211da6dac0eb01ce197a2dfc5070b7d36ce27c85071eae212a6a6c16f0b02389c17c4cb396fe3bc264fcdf11a9930d62718d56969f13ec7f54af791923eec4564ad38a36147c5124a7995ee2c1a3decc6b182e040458a47078a1e0dec19983b8897b120429284bc840f093c10347038a06146c3de8f50864b3c8c29b41f583ea2d3c5a8427195560c920b6c0ed021d01be0b6861d0c8201bc429827110de094c7f6427184e205b431086910d0e01bc4298841110e1e4444187031f462212381c5b70aea165c2018e6085cf11346da427182da1884343884104e23f140d38fcd110d0b2621b840484e305b4310869100de214c4428fa3110d05b6420806f186a214a037c27110de05b46e58421056a16dc4208fd1086e21fc440844d10c209b403787c7088e32ca037c87f089a15ac7e887070e0a0b4418582d505ca0b9c7058dfd0dae1114318887d0592045c037843f08860f5c050416d82da29e2138c84104e205b406a8703110210dc53c8ad2974f2e9c3344ad385e6097c1298c9f1106069c78c8ad3193a19040868fb0993f138c4428ad19f0a0b644304a798a0a21f470e8a788e0703540bc8aef10c109c66ab886f02da15dc420825f04a609c444184a909561694201859684e3069c64f420d974e3aba0b6c84102da220c06a847b205105b606a816d0aaa11ec42087a3110a221c28c84fb10c209b413e862101ca1a442e385691bce2c520b6c55508f6210438182b510de094c81488830f462214443851909f614e435186a50d5618740db86850c9209f4140820d0bd6367c6d98fb105ee151c13881a502da08b456884baa053069c5d38398855f111c3e342ad855a0abc121819097f731345fd810115c1405624f84e69ff7112c21f4fe1886e167a7e8c55d10813f1627188829f770b6c7c24fa7834e15747f044958a1606a4341861d0929) (ReplayFast.packedGroup 6 0x1b860008ec28b030004828454180022da226ec001202d0fc600083f084ef000413b427f800209fa237c00115d5056e000815a8143000405040238002008a17dc25302de0bea22dc50d1f2d0c5618a853681d305bc06d80e8862f189c7e242d7862e11da130c2d70ace09b451686b10b8a035408b82511d42220a05bc51315bd025e04b8fcc815b144c03b821e8133171c28185410a71025e67c8688812b0b3c1884087816e0fe2025c6a311a9012624c8556808f30cc5e740138172394a003cb2501e5000602480470dc23edc2378581015a012c003846f08b6384400082b50026026404b8087008e137437a906f0e821e0c62c81a7012a03b41308bf103ce074455c46e18096001c237845b00020ad40098047189e1dec3a08fab1bb11606000804b000e0ad47b8446f88de116e0568437000d004e02580070b6e004a177c0d5145900462dc82d10621001e3c680070dea0af41774007815a00043bd85810d6a18c430e842d0096012402385b9157a0aa437a800705a21d1c81285d514de1c12003c0130dea00040258011000e1b8407080db0502116c53481a10f060c0c78d8704957b000416a86d30e8e112c21f811720d21bd2537cf1b0f05029e0dd80a68027001c0098abd035d29a60248a69158629ac0e68a6e9587073c0e98ba8957b012c167800700263db253fcbe7000929a60248ba314d207445d247638ace00fa237c04702310256024804701da2ff4024804701da3ed4544404b812a2e3c715804a84bb112c6eb40bd988202f4086810308de079a025c0ad1eee0004561804b008e09743b18253151a3e7457f476384ba3efc561425d84ba02540088013157a29fc07e876316c22ecc7258e9b0f020b0253fc049008e29fa55ecac304a60414086804717b909765618097010e011c12e8ff7049a02f455e8bdd020a315a5b0c04916c2041464e81cf19852d86024804717e229460e78bf883eb29445b0810503e92e3e0248097010e099404a8ac3008e094c1608b8f1aee02f26c7c5111b0935c61698218980b158c60245f98d0618742fc8398980b13ec28c8c1e96770b4c03b851304411e06169851115151d4620b8c048e871e0460842ef8e8603540008047023210843bd87510e8d02568018b3b012e02541778ac3010e099416d8d708c2f11f41a383910c2e11626bbc437015935c61298ce69acf13ec6c94b5983a62ba2107c20f16b22cd26afc3eb07d225826a6c27304da22ca69fcc990b2a327269ec1b9051d147628e83e30a6d0e3e1c785369a4f141479746e59dda3fba31ec63d0dc933e630c88b696b707bc5ad40e38a36038a5b3c05700a601645b34ce58826104467c4ce39a6214cc6764cdf9d0a027c61b422b806606ca0f2c42d08c105fe0bf822b03c905de0468176993f2c142998b4096933e4c5a44c7d82c2034a62ac089013a0ff21c7c38f070613c261fcf0f0af929666b88d7714b130de05c83fc9867391c21389dc96cb015c0298b649827386c0ed4bcf9c8e27542188a0682eb05d42034ba18aa6155426c4b999fb622942808a2296ab066c7044b538b8618743208b4d84a638ca366c55b0d9917d62ad85f48bc705c406d8dc70bc62cbe2188c7c8037002400d4b2381b61fd2175c5a7079e0baa58fc4fb00092bbe00b80e0953b146c27d8f02948b140c7d34a3f834e2fba484c0db12111fde4b784470fed28f65d08f7917d528e66838ce70a66342a4dbc26d121b069c39b490982de2bba482c17902de1fe2480c2d30e1a0302073c0e7136e05bc41748f983363892477c12705f1238e0688b4c91ab141c79244bd8ad212f2462c56b179d0dee1bd8a9c916f14046724731803a1cc242fc05b1cb5212e0298b548fc30b3c825471d89fa1c7239bc4fd1f591cd627e8fd28e6715747544731801640b2392c5011f711b8e2838f588cf703fc81a4671888a3b1a245c2750915190e18e840a8bc336541a883b68bb300dc6e44571825e038229ec53d10be0d941b0835d164514f629e857106d60d9c59745719a7a0db458f453d993e34fa0dac1b51a2d11ce21b85b508e5119e2a885551ea5090e06f80dd02b1046e12181c881cf05c40bc880a800b23e4002890108ce001448080e7121a10942b2853d0b42046c7bf88d48a7b039c486857d0d7a19f400289010236235429e817908d114f6002890108cf0fac47140eb87c214fa073c00512021b8c07385a1000a2404471811b11aa05e41f5853d08ce389c33d40e78ae21764282864b11de046c46a80051202178448480e50a3e15a447c844d01ce03ac6b345e18b4a349a2ecc8f90ae2169429e8005120215ac22680e70bb217840c188e307d6118c33b83370cca18b61fa8a3e8bc315ac0028901089a039c48480e50a3e3d1c5228dda8bb30014480844d0a7a046c46a890502f23ce22e0c44d20a515c6002857107ea238c48088ef07d21414222853d023623542e085d9147a2e622ecc0051202111408d88d50b2a28e45cc45c1800a15c41fa88e3120223bc1f48505088a046c46a8a41173115c62b8800512022ce4425811b11aa05e42e088e307d63eca2e0c64b0ae2143c6d980051202046c46a817911c6143c12883370b56060c2058ce3027e23e448481431b2a10fc1a383bb16a631522b8c5710fc20014480811b11aa14f40b9844711c60fac23486790caa23e4002890111c6)) (q (ReplayFast.packedGroup 6 0x34a458983691a2524a628d8324836b06d44948d0f16192f46218842b140d2bc620b8d1e95532c4c69483631a3929661f383eb127524a67cd835b16110bc604f8e0082d305a467e809f05e11ede56687b71591249619e8ec4897712042928bd1081e12ea3fdc97108921fea48dc683036e3d447a68fee921f0b1418f844291df1eb40ac86f491c716847a284db17a122ee282893e9157325c4778dc687e701e41f9847890e7017c02d8ed89007111471047f38af613aa3f2c4ff1a111cfe60c87d48e7b146c69345c589f6199227ec50f1f9205ea230c2dd0e450b16817843e818f031c21a842d13a6031c162842d086a24ba162cec9018e10d42168990818f031c16289291236160c35f864916990b1616280c70ace15f435986270d6a187400282db0b890b1606385670afa1aec32b86b50c3a0b140028f1501aa102c76d8329134a3a4c4cc42c58ace15f435a861d13720014089c1a7170d031e0638113058a22ac42881a10b061aec3038fd9123d031e16280c7022622ac3f280db08c2243a063c0c7058b094c5a740c78226031c49285830d6635d435d85c70d6a187427d873f0e7a22ac391851b169e37cc114815d0a6e09541e085dd061e0b8c704819b1d35031e455847f09fa069c063426181aa3b6a089ca5904c2159c2be86bd0b921acc31386b50c3a15ec15f82c51e2e232402788e301da04440898a8f024e1e4c55442c58fa6200c135804f100a03b42f38a8f0f26389c5548af1058a1fca2e2c5670b8a2e1a438c24f10e5098652c826110e21c8c16e88ba90e3159c2be86b30d6a187435d84fb0c4e171c1358cf31e2a2e1c06a819b1db63a6c437887310e203b41f3828f039a14fa74dc57b057e0b4c2888b4f0492322c0c782189d27013c1f38372982b03f460a445f88be3ec2130c57b057e09842768e649d1b03d45384e6381be03743704e5b9db6387406f80dd16861b82666c1d119cd150653a85411999394e2238e729c93069c0d1883e8bd717ac1c28d669c630d7c5894e2781ea03dc00e809b03d52bce0b78e2691c7233478b8804823b03d408e80f6900f201c0b78af313651e3e2b4878e83c713ec0f1427f91c609fa715c5b908f12a962818f8a8e63007c39848e3890a2a92152c2a511c536d61108e31043d15362ae854c99eb01046da4a2789f6289a116c55919e907c612481f0805714240154185845a06123a5c5031d7d15be2b7874a900f201c0bc882a9c4f05e43ed4d6f87ce35ba6a5cd4b1ab20d7c5a54c6d87960dfc04e839b18d92f6670a8bd90d7538961e983f8972b02745ca4e1b85b21c8a65bc2dd1f89183628d86a30dae183429c482f996e20bc22489f29c0b022c04482f118b537e681c80cb1e4d37d616e88be9be340340fe4a598a36296262cc08918b1099e2d285a70431082e10582669bcf38642034ddb8d860c2a3f7c93d08921fba3f4c7e9088e112449d47e98fd211143f6482f996e20ba130c57b04c137666f984db1d99375e1e584069b9f045c0318f269b9313ec28388869b8b0cd426e4aa586662a926ddc581059e0c326d5c033006e052a3a0c4831ed60c746c544f581ba037c3a04441866a36aa156c1e1059a110427a41c58b72360a0b2c5510aaa0ab406480f3013605940e24db381163a726d5c483067a1bd26d0c33707e9367e22884769b27230416c88ce838b121c0e28cc49aef05bc4044cf982c21b22639c33d0dc12dc62c186bf0c921ad431882d91f322dc47194c6d887e0f5c1e54c5985a2047c7b2807d1e4d2e562058b95087d11be097846e98af114c0b18442989f090c2034c47981e04045864c41843208ac10e412f825e101a596c16901411cbe704872f1c650df6227843d06f241541be8b2c98672b9c06e802288e314142384c19888e23725eec249007d2c8e4ed8445139128b628d81148e2b0b545fc46b180ee051a2e1c0ed04e60b7435885e684c309844f0893911ca25b420e861b0b85107616e8d751c0610746e246b18c52332c318841d88961072130c2610d621c5435888ad0fce036c5234777822e3fea358c911117a159c1358b23145909861308c190d622f7438ac2dd1c2a1c5435a844b0c621ddc70246b185a224cc46f82dd0d6219cc5234c1992ce22f45fec50305f919464b2844512c109865e782611c2a1ad43188bfd1832194408b8ffb0e29306670a86b50c6222b465f8a4720d2214c06a81171d412ff670a86b30c4e2f3c48888bd12a2140c2b3865d0b8b3ad40e685c497f316e462d4be78a061bca5eec5d511592f6628d80988d373c2c34d8720979f2e0448f8b8105ba25425d9cc19163604046364ba9843a062c1154ba58ab63bf25d1c4471c4105b60b8842702d915c6340868b1f79054e0a98570971f200c223899296d31f9c223893093871fd422389649027204c224844713852d864c783e91325204e4098445101d2c960458e8c95ff140c27d89de95d7141428189c483cf079c55c8c47020a2f62561c1a10346237a55cc1e715712af6749830a955714cc58a49c1885a2702537c1e10a32367c52f88d494d320b419f478d98e610f23c1c8dd088a2362056c2d3015909864b389e1132a24cc13088de8ef7398c10c4747819e05122eccaab1f1101fe05a807e800300042ec42438002090a34dc0010d351d060008f3082b300040ac4705800237e237ac0012045) (ReplayFast.packedGroup 6 0x1ad435d86b30cb2171c3f685110daa091c19a84eb00460f1c03d8461083a1f22230c5670b4210743b1407b8a0a0fa4222807a878f159c1e381950432092440e896f08c227ca40ec5050632307c1f3851b13b51fb62b3857d0d76171c5bf87ed10d6218c51688668fdb159c2be841d0d65121e01f80c705a215ec2dc82bd0616004416a8d8f1a1e3fe423b40718a22121c37080710fc11f264ba896f0a361ec44b047639c42249c399c50512e90f962b3803f018e001427d83e50afe1aec2e3873311d2146c3d888d88e67159c01f80c707ca00142bf86bb0b8e13ec6cf85288d9700fc063857b0d7b0af471d801105aa343c7fc905487cb00141eac4fb05a216e46dc439f9566210a184c4fb1175034e27d8505104100fe184803f01a635aa0e7c57f0d6a187461240d38ace15fc35a861d007e108461286bc80f715ec399403f81a6144406382cf0af62ac419e807b031e0ca418483f50b061aec32b803f039e24ec49683e509f624fa0e7c03f0b061aec32b80d30a22031c167857b15620cf403d818f06520c241fa86bd073e073c1ea83e587d60dcc18c81d303a2323a0e7c1cf09f627220e7c5830d6a18745c386bb0cae15ec2888ab106520fd41f5837303a6073c664830519810e7e01f85830d6635d435a81b701a6144406382cf0af62ac419e807b03ba0c246ec89f2807f160c35a865901a6144406382cf061200fc3f486cb0a0a394c2c186bb0b8e1ad432c857b07ca3d041cf46cb8af624c41f386ca807f141435e8309007e0f5640983d4807f15ec06986bd0a222ac42c186b50a0a1aec32b861d0652159c5c383e71a8a00fa35ec0c701a60b3c18487d70d7a22bc45988ad1ae610bc1f286b50cb214442bd86cb8a0a1b2c18c46bd861239fc35e46cb84920e7a35ec5670afe1aec32b830901a614442bd8ab106521af43ea881d1e451af618486cb0ace15fc35e867d0fae3aac0b884688e672f741cfc2210432018c0c7839f1eba088a365c5670afe0c243eb80d3018e0b3c47486b50cb214442bd8cfd1b3e0c6412482210432018c0c7839f04460ca448c423f847e1882069c30901a61f2412485590d9610bc4098733125a2f445ff4733885e204c5608f0c8d970c241fa80d30f9201fc12486cb0e66216449d87ed126206841f3806516bd1cce2b3857f0d6a18746798eeb11191b2e74d8cfd1166367c3b140d386121b2c39980d296ff159c78e8cf28f930c244498b7f0e661f24446c88d085e204c7868852911b1f3442c888d08923c323e4c57b049e068415e8c988e67160c35a861d0e6639843e48e729cc31f3442c888d08920f525bfc5590fae2dfc74d8d9f1dca093c420842f108d367e1f38eab11b91f263f485670f911cce0d08cf30fd21cca365c3091dd61684282850710aa222c43e85670d952dfe5bf87d71ce535a61f38f5899fb14144744b7799fa2dda655ccab161e074c6764c6d859e3c6a184c30908421b0e26784068613031c55a8309018e343c2bd82bd0b72367c07b84cf14e10c262bd82bd018e3a7c6368d2f1cc23f2c589840306121b0c60acc15177931b6267840b093e15ec06385b9057a3a7c24185ab095a35a419a8c6d14e13a7e2bd84eb1d3d034e00280d304922d3a069c57b057a034c74fccad19de074c58940d39d3e120c2bd82bd01a63a8620584cf801e31b2069c90f1916133c7b185570136034a74fc57b057a13ac00280e51fe53a6e474842f11b13a3e22b8536958314142838ac110f939660698d069ca7204c7394e3187c237a26d9c7e11b6607aa669c95310c6396446a4bb189d612aa572c5b90b55217627d885c94cb142428588548fdf385435985610fde2cfc71047ef8ff610743f747f7884e334a2fdca650fed14b6283850510c5024602f805b010a0244296417f8bf605fa39cc0c50e722b9243dc25310f507e60fc8fdf1d6507de7ef81f68ae315c47e6420b9762260a019c033041521ee127887a9763356c5d88fa28f93394c77884450f912fde5fb810115b9389e04e81229c03141c28288948d1f13ec3474d139a3a38c46894dfb906e11244fe45278a4e2e4c54b481d87d60f9c40e4def9efa3e3a6b4c5a720220b5c07b4c918cda1b12637c3e11d3d2f8629b8b8587c2246a491cb8512452b06217888c95232b04086810315212b06560810517c12efe62180a08397027c0e54a3d947a32445404b95963a31bc0838bbe85d70bac1ab49218f26404421f45279df62e54293491592420b7448a895480f701ec10c4c9d9ad232726aec5050a0627e26a4c5b50b35347e1f389a09a13287c2268a129a0f3a8c21f4cd5905e2d3c4fa4cc397b6085a65ece57186d303e6ac8d0916950a1e6078d07050e33225e8cbd1125930c66fd8478971b019465e4a3d947a041c5c6431b86364112616cc31153d308e6618c2306d60d9c5a04c2396520db46a347b398ee2ca40808c2283d330b43d98a9a82cb120c0b2419983d20662661cd491aba0da45a24c9d93960fa44ee4c919ef22a7a618cc3106d2308a5e8c3e91261011e0238e4717a12b8e572835d15c52ab66438aad16892d665ac8faf15b6074464e4b5999862d646484cd199a22ba2372c6e5060d3346668835f19a91b961788c551bde0ff2259c6e51f990c6e18d84b29a1f02e47474c9f993e2d2a684c3631ac1297e7668a5f0e7933f60138c689833))))) (q (q (q (ReplayFast.packedGroup 6 0x361218acdb9130d0b9e785837d177d096e01f825a84df17540d38fcd12e9096e26785271d41086e045821b061901fe03f803f1c2a1ad435d8683036e171c13780050c963d447e6802f04b623a428d87b1051b0c547f7425b9c2a1ad43418f51036e11fc35d85c704b509be00a807f0b720b3c28183e484b7146c1c7407f802a00fc70a86bb0b8e23ac03f88fd145a001203fc03f11d60b3c2dc800509fe36e200ac25b007e005465f8b3f00fe1754431407f997e385435a86830baa069c24b832d10c1005612d803f00fe0a3470a86bb0c0e00540d1824f03b6013c46c4015851a385435a86830ac2068c20c87ab002a11ec2bd88e109da15e4127905904de38da146c8431c2a1aec32b8841086a0cb4749425b807e0b9c12d83271c2a1ad430e803f0af613b4146432785ce2cfc47588df086a35a212dc25b05cf220c4478e150d76171c39e88a2851b0b440d08281189203540a280cf17ed096e70a86b50c3a158459f8e210fba40943fd41298a3e349a03fc03f0252096c2b08e150d6a1acc30e866f00fe0c9c65f81a31b02152414688e9115e0b9c473428d8ac2096c70a86b50c3a01fc65f8803116623cc14688c0864f00fc094825b1c2a1ad430e807f064e0bf44214327807e04a412d8e150d6a187403f8561100618f432e884684b7385435a861d04b60c9c447425b9c2a1ad430e856104b61434401863d11fa2e1c4a5425b913e11141cf41298af61af412d803f0af61fbc0d182bd025232b212dc57b04b63ffc15e8e3b00220b54369844b1a1e415212dce150d6a187401f849d00fe096a24ece150d66189c2dc857b1092216c447826b167e127416882bd11321484185449d85861f3a22dc24f03fd0e7e59f86f2864f23ac679893c84b70bf437987c50892210a03fc50b14ca14240898842807f00fc02f818900fe120c36a8091088101fe0c4803f04b6108481d807e84b706242c186b50c3a00fc2bc84831e0e155c13484410816035413e800504b62acc35d85c706071cf442042919e0e01fa116c24f03423262100c335067a3c1c13b87310dc2155a0c4c189064e017c2bd85bb1b1e06242bd84390459062602f857b064e062404883c7067a1cc437086ca8313017c2b0857f0d761acc34885c71aea06241488561112638842bf86b31aea1aec2e386b5036e102c06a82010606238c39e89971c3625a2181c005148e25744b58d6f10d50a4602f857b045a100c1938731188603cc27582c1182a2c4a116c05f0ac215fc35d86910b8e1acc6ba822d0313158421a8fff0312095c46a422d8af6017c116425b873e0012100ccd30402238c80389a4831306244c889990976265a116c4eb058234ba0c4c42903110806448897311da2dc44d14189935a26742ef8505133901ee04f8da880bf017c210807b1c8e38ac6d2872081b313ec7a7407b80f6017c01f857b1c8e0a443e4407b807e15ec03d8511059e0864110845b1f96120c394891880ff1104202407b80be3ffc03d850d058608b2038ce590aad017e03f82d109ea00fc2bd825b06061444558833d066a017c02d820100e2007424e407180e2008c12380d909d5017e2888259043e017c2758188860715ec03f825b060613d224ec43909b90c0e72b8c590abe1d8a12dcab5007e01fc27a857b1a1e16e423c8f0b05a2092439889250b561d64370903908062ec43d18269207203542c186b50c3a09f45a7800480ff13d401f807f09060c0c12d86d51d3a017e28882cf043e017c24186d50af21c3419a87cc860700fc03f84f51dee07ae2208ea080ff13d42bd807f0a220b3c12d8259156213ac74e8f9103d6087a03fc89309ea09242bd807f19aa39ca03fc30309ea01fc2bd84eb16ee3a82181c5b909ea0c0c77b8d0f08f216ac750857b09d600fc19e83350806127413b8557054228f23b1c45306fe10f2095ce230256138227ac76305a215ec27a881d1562169418844f58ec600fc27a857b1e0e110455885a505a215e424187d68f9b09dc2ab42918af2120c008829117f11d8e01f84f509061d8c28882cf0432088436a87299d3a0cd47118579011a3a5439447638ec615ec2dc87cd103a2ac4410c5a90621207627a803f0fdb3c1c22047cd8b7200fc27a84830af21f342d487d7861a0a4614885568f9b120c2568335067a3c1c37a40d984ea036227ac3270af600fc3e483f509d63c1c27a84eb01ca0cd421c83551aca000c12b47c985a216e40088f0b17f20a4414d84eb0b561f2427ac4f508151f2624e855688b71444167845b04311d8e2c186bb0b8e224c7298e730fae20bc2fd826d0a362acc2b08f1f0f621f32193c57b09d6133c1938e9914791b2e275824688b713ac5588f911b650c660b3843e845b10d4216881080f710d44e0403f80f600fc06382d10612116c55a85110ec63c441e3890f045a385408b86b50c3a18c46e38eb101aa077420382190842092418c8a5917a1116e03d86cb08b60c242bd8d6b1cde160c739890f0d6a045c31887c91226111448b47c98f92111449f82cd10a91f264a682cd10b11d8e4578561100622ca399c4451dc908b64898917122211141164659888a1bca22dc8af107622cc22d88b0890f13ec39944618e1a37121f2cdb900090f1e36a81cf9cc6102a03dc3e50ace01ec21081ce80f73c1c01f89250e621b8424380c705a20f942b3857b0afa) (q (ReplayFast.packedGroup 6 0x2e4c7af8ed68d3734cc5788c1685630df427582b1086e1a6a158c4eb0562165471542b185a216e427584e70562372c738869f9862086c1fc464f89f614144e440c381862d621ffc44d07fd176e2268af5118914ee1e88b2c83d30a0c07685db0b2a07a429d8e19166231ec0838bc683d337841aa80a5003e03d40f445db8bb637841aa80a5003e03d461645db8a76386463f8bc9020e2cd229dcc2b0b2a309a234c171088e11a2006c00d1d01019e29d8067034e21322e8ce4d061914ee03388a48a6315d46f2450b8a0e3da226bce1d03364022232c0ed2062332a1decfe707790ede6188bf8872715d429842458906138c2ba8d8b073a027c1228d9d09ad0d2e8388c0080bf017c46d42e183360052164c24f03761744679422f85ba08ba0f7c2dd09e5017e02f887f0726274a0abc3370591017e02f89d103de26440ab85b713aa078c4e9415783de264416781571e36273a0f7c96300be11940ab89cf04da0b644da8a290b62066c36b86df0c62192445590131c6620440ee824903de21fc2888d7082af055c4b1405f92c6236c02f89cf02af069c136873713a502a62858f6880971254025405f80be13ec4e9405f85c2138c4ea8a5d00be145c05482e109c6275446d8a3102ae132c2bc8283090612c43be87790a7214dc1248253049609546bd870b02ba0f042ee85db061e193c171834b1c12066c39c439392c60bfe12788b685c3120c170887f0a22129c054877f08810b8605488db00be145c12781a120b2275461a89910e5e258a054c05f0a2e1df43bc892f05fe21fc283824f11b615740d08cf30c42186c31286150b8e35d40ff856d0b6216bc2d1853b05c205741e0839308ae02a46c642ff925e0edc27189d51ab61ad430e82ff03362e1c46d42ff876e138c17f89d4876f1444497848300be091c2538f910336236c2e589d50aea3be43a040a381460b7434f428b84a62fa202fc9f31322274c46d828b049e21fc4e6892f00be2a844e7405f925e0edc4ea88db1aaa3eec02f43b78a22120c2ba84d709c60edc0c184d9073a027c6d149cd932213ec46d855d0a3628fc4e78c350a22275470a870b0d6a1aec2e385370cca115c7ab89cc947f069c3c886890c4a38244b1428b93e626444e984fb11b60a2c28d80d90a7227543518c350d061e444e7428b93a613ec46d828b0a36036429c89d50d4615d43418791139e120c709428b925e236c0dc826b13a60a2c16e8962851715b46f8828a93e7274c28d825309f614e435586491c66258a45bc1a1116e39b481249c185b63f3c79a49b58a36274a43bc25310ed268e2ad855d11bd21de127887689ff13fc7a248ab8c92189431b88aa835b40fc46441ab835a06ac011494d856e15dc160494b889a37f249fccfb166a074466b493d818a33da492c63d02f2246e72488d1034221da404c5b718b50c56404831502e226d21dbc4e3048d018602d8061076d041608181051599182e305879e9233094c39749138a320262471c0770e0e3b6c5318c328bb317646ce44158aba105246ac167000d055e2648156913f066c33dce1d007d0bfe7dd803e82173404062cce5180e103c60140c3913e030c06281cd0e72104c54440c595b2104c54340c3818a074c0e88bec807b030c08582ff0cf600f217fc10b05fe299a44fc89f08262fc45288a8c91772a445d940bd817a2d62438c25310e107e612681f8915f027c7274217831e0f2410b489f8e72326a448cb9b158e03f45f2488f8aee3522446cda31a311f86605810106be30320c4c1890c9b0cdc0bd43df87be397a298c4e30b311096288800d035a01d43f043ff8c9a35e4212853107fd218e2258dac90b70cdc1e348599cf61e2421e48558f1202946f083b28f9315dc3e4482f866e13f2410cc1d1a9d1fee283851f0ff520761948c6e9007141c3fdcef51ed11fbe22686128fbb119c6f084a68c27118c309879e8faf31cc0e747cd8932073a3e4c5b51e651f160d381a310811ec63818c75144d1eae0d38f9e8ecf069c00241918aee06441544643801e190a3a3c6390e8d1d8e06d87d08eb3188430d86151c0607fc6e790688e531694410471f942216ca369ca1d088a27f235ec9911bfe266235cc0cf0632341a206cff109ba0ce406f840c8ce73e040fe466f8d1a1a1448d86a507c2359a2f0cd950bc20ee2305c60b154919664f6834713f9195e28d80048c9719f43fb41bf837e3a2a155d0331c460aaa2ffc0931b39177e281851b17c1175636b85c18c3a18c416b407380e61c7a2ddc51b03fa24a45c286d68abf17fc18545498af639ba293c3ab03890006000852180421d9a16bcdc70ce641a20b1c16305ad14765c380048a1b111c37944f58c3a044a25dc0b31b19079606d81e4871f1ad435d81b70b8e0e3a24ec47d198d1066203812f17ae1012156c50105590f9628286b8873f13ec6dc4327810a36ea18ac2f31aed0aee27d851c84df140c51f41538ad6170203fc153080d005603f803f1c2a1ad4341801505760c54193865904dd0c9e70a86b50d0617543c88982862b0aec70a86b31aea1aec2e38561062a19644fb851b1be63a3c71043159c2a1aec2e389ef142e1cf44eb401584b6385435a86310c3a1a0c03f8015059e00fc2dc82bb064e0c540d3826f0d063f3424b832d12d50c9e2dc82cf1b8e035481c8145022e41a416a8bf90422) (ReplayFast.packedGroup 6 0x2ee42ca8bca821f187c08789850222066c6c3803e822305a40878985050e04444c085630afa1ad430e81970c3e01744b7810f130a259414381111302158c2be86bb0b8e04a20cbc8c119b21fe20b4c10f130a259414381111302219c12785630afa1aec3038fd68223043c4c282870b061ad430e88c1021e261430f84830cf6066c088857904f609a42ab4111821e2614143861f122e159c2be86b50c3a05a4088898082d307a4087c16912ae23044b2804f12f2065c4c08859021e0d1c15a8b0a832f2594027861f0906138c144896f07ea0f9c5a04169832e0bcc143861f02d20d0445086b88683245c179861f02d226040dd825312ca25bc1f385050a7e1a94302804f03b1065e1298965050e187c2bb87e112f2013c450896f07ce141429f86a50c0a19540ec837103720d041a38197130122864b2804f12f2094c30f850f066e060c4c083471142229e57d8595160922861798cdf04be22bc53a8357120a2b123f0c61f12ca0a1c02786b909c62d1235cc965009e25e412982f313020d1c58088af06ae2cc2143c28712c9187e105898512fe2ff4460420b841623044bf89650c3e02dc43381a9092a180c7ec461f918225fc4b289570b93013c0d3825303b617e43014287885625e2105c96512fe25bc19685091182069c24b86830d461cf44c14113865a14240d38a2b0225044624181110cf507a64c2820b122d043e4c0891712f2043c1a3842b03d105a648b89570906138c4c18f3513821b5c433861d0222091a087c169021d04460cd8b871181043e4bc891701da043c2d385b712ae248c30f8c09023a1fe2087c979122e03b40878de7182210ac4b2410f92f2245c076900b0ae610844b286b90ff23c5c06d810f0c36188c45086270b923864201800f051e044460587e103720da46c482868d731ae46048e0f124505a6805891712f20b542f386290c3a3c5c3fc816905d216dc168902b0abd228648b897901da24845c147938f2610fa43fc51f1b6121de20285b91b0638ac168837d07561a7a000c0011985218e4e4896110fa0bfc46c485b92fa03b448e483f98fe31dc1af8acc8bb7146c2ed483181b620c241bc43f0816307456b47ef8fde1684549449d8a06147c24e8f210a6d20461298b568ffb38ac39083e110c51f7e32b85da846b138c11a47bf9dca0f8470841f9806e3a0a0f0c1e103f112b624284ac8f631ff480487de8eff333458344818a36144c240411d9c3204723b9c51f005519d6213844d0ce91c7e14483371686073a38ec1e1058e3b02109c4fb0a36084a389c031019604f4070416b82d611ca388c8211c3905261698077029202b236acb1503a233c2369d06116291b1e0cd823c8d630b6428d856b1bc5197612f81b10da6197412786b08cbb1b1c36a85030da606c412f82c11932094c32e883e8da7246c12986d28e0f068c42246d590ee1b4e12f82c109da33ba363c25f036221ec03386b1858232622fec779000916f627d8507114104065f98ad502023112139c6a30a1507be28081e104e607ba2a8cd051696074c65d45458b52169455e87288003006400044f389e610fc0678bfa89e731345708bfb020e39145d5448188fe01dc53b83e10f610b1e28d85a1058e13cc31b85450901025e12781a3012d120636f81fc88b7168428d8e8f1be50cce0728d34829305240ee8aa6864b0b6419242d784da0b642d08525090216f427986d70c62370464b42b988fe168438e854709e509fe0d0824d0d461a94355861d0c0a192414081db020e38d211ac5750b2d03e664986c680bb2ce438882d30d62032c02e80770bfa1c4416986b10196017403b845b167608d45ed871105a61ac4065805d05ae154438986d30e0e09fc36a85850666047c27586f51c0e031c07c900f057229e2383c71105a61ac4065805d00ee116a369c71105a61ac4065805d00ee17f622d80ac85af0b5c785807705a61c4435880cb08b71c1c0d542d79e16216a0c9c19313150ac62fe9069033618c410c86411ba109861308dc68327242c16b8193137a0ac412888a685af064c4de82d905ee192436942b1832626f416c845b05a61c7c158863705ad0ac60c989bd05b21b7c56982b08da71b7c0c989bd05b20bdc320863120d2045c0c989bd05b21b4a38fc193137a0b64485861b1aea380c83481170da73fec38f445b832626f416c890b01d220da166c2d900ee0b34320861d0c62371c5269068859b38cc12486b11676045c47c42b1942216c2156c50719e60684310861508b5028e2b680a283270ac43bf8193114e262c4858dc70c36380c6ba86210d26289456981e1055a112c3b9419383261dfc158898b059a242c6e386210d0e09b43df8dbd0da6238c51087911449064e48582b103262884512823f88fe40a20c9c2cd121628940c988a70a2207120c9c2cd1316371c0c9823e8eff13ec51242b181aa41b416680d505a2051406782b114790b3616689fd0a0a262c485826d1bf61dfc41b42cd9316289416688a705fe242a166c8371216262c1368a25059e144c27d82cd0eff036c6de42cd888e2b9450e41f985b207e211fc26d03c20b34163811705aa2fe4168814501aa051c05a80631eca09242dc877f114e01f42838e71144206a411f82808eff2fe416881470efb08440e247798aba199239cc4fb20010dce32a837284c70e8413183f5070e))) (q (q (ReplayFast.packedGroup 6 0x30c41fc880901162df207fc3b70cee138c1fa805f05a2372c08e804f0ffa00ac50089e7065a0f9c59e8a9901fe05a44a147fd88620fac59e467787ea017c4f58a03009e0f9c3fe43b78962017c1db869f0cee139a34fc2d10b6e372c59c800307ea2ccc34f4003800637846114677876e16dc2888d82876f101c02f8dcb0a8619dc02784b101aa1ae442b826b037603c40eb81a7113208cc2db83b700be222c1f3889707ea1ff62188b3c8d73068414086210c0e3f7233bcdcb116237d4053467587560fd2330ce671c49190e6ee86650cc118b66688ae306d60d9466745fd8bfa350c1b28b2a8bfb0d741b58b3683970d541ab8021039505a613581688a87150c08c45e386fe2a5a2e8c24f1719150e6e58de689d3190c6ce44a9929a36ba231c1a1113110b627d86f2884710d4216805e85fb0bf40024159812605641ef43fb83a6329a130c24f1edd091e0dd893a82a738240874071889a01c40a98173884e0f920a9c17108aa054c038838107f60fa4519415380e20e041f48455089a18b2038c44700e21b3433b87f680e305cc1ff80711446203c6ff407182e601c4223844d002a0fac21185db08c6054c33b82d9137202dc65885fc82e701c4223844d02e60fac21185db08c619dc30e8261000905ce0b982d905ba0ffc226856b048e1b5c2d78dff133224dc4f28c3504ad091e038861d04c2111c0b88675000905ce4078e0a80e3091c0b98070848f111c12388d9148a0052123c447089a0fac21184630cee1b342f188ea80e31ff4223812500e2263c1f584230bb62692038c6b9090615d427184550b6e30d411684a9048e150c2d484e90ba201c23fec3ff088e27fc0b8867487ff111c1ff46b98ffa1ae44e38f47101f192c36e46b98ffa111c1f586b90846176c4fd47fd903e203c35cc4230d711fe67e680048fdf146c50d46138ad20fac54985a10c251f86116823c83c314040f047db8906150a3c3c233007d03e627d8e150ac2146c06c86f30d762e8c31d870b045211242e380f90a6d1cce12980d88e570b74770471d8072003c0708c51093203320ccced7086e1014487811f0b6a3d6c2d58e1101962ccc0978f071b1e0cd437084a5093e0fe426e8daf0116154c2ba85770392066235cc3eb0ad611343f7460d9ef6382210bc3a9042d0c9e2dc832687e713ec306403180620fca358c5071d7516fe27d8928864f0224193413981b6111c09c447382f20d2a122c11d181108b627182451bbe1444820417382e60d2a0f2c3e90e65055e16884f68207385435d85c70a3e18ec517887f1b2e2e8c08140f981660f0407c4115802a07940ab892d022a24e401f8e150d6a187435841158a0a15742718935022a24c41f484450801045627189350ad2147c08a87e70a0a16d421b8d8f080a1ff442984a304be0adc11641158a0a157422486f30cca24e435186d709c624d428f84010f3e04541f0844b08e624c20abc0150e3a16fc27189350a3e055c42980b7123e2e047c241578aba055c40145bf927213ac241889f066e0a220f2c1e5127215842bf86b50c3a16fc01f86b18336382448845bf8e3e1f9c06d828103360a5c0c441e583ca1ac435c872b0e3a1f9c06d8e6910a615742df81a10f0d1c7602e88530e3a2442395c91102ae0174429871d85fe24da0abc15716d11ae60f286b1056e0e4c49a851f06651ac62ae85b70b6a247c49881791f62190432a86650e3e2da232ac4fb126d07962ae892d0a0a07942db85b5123e24c40bc84450a450796496850503ca1f9c06d84491b7a09b448841e5925a363c42981a103ca36bc7f0843710ee253225dc0d51dad07962828931088a063448840158976265446f805f0ad619544f0857f0d6a1acc30e8d750d62275c2dc896704da40240cd81e5002a20546e98b3911051ac66ff89de8cab017c32a89330976265446f89a31896372c4b389d7084211341f289c5016e220c17f89de8cab259c2ddc5c300bd158e7e2805e8977259c4ef842580be0dc612986b08683252c02f410382ba0f0411484ba81e3046c55d8ae90212040c53580f1151100ae002851b068223f423f8371005623a21b8c65503de0dc405b890286e30d0447e81ef0caa0b3c2bd83710a262f621a0c3410caa158c61a8903084a07ba2b1c1ef0a2219542b18adf12050d061a089031166146c789810e868307bc1a088fd0a222b7c32a4341916623cc2b9834109f607bc289810f05ba16ea32ac0050a3613ec46786551b26394232ac253119d116623e85030a3e1b5c36c86db0d061a142e38aa508b20d6c29b461f92261ab22a1c57509c61d0425541ef8caa15f4481861f119e195c4238005021e025c47e8c35116635340f782dd0a861c7232ac657108e001447f810f1dfe09ce0db82728c3f211c002861f11fe29bc087461f800a211c32b8fe911fa15f448184e305e6097c127829711d20fd446e83e719fd15f60028ab3108d10960878e150d7e192458f8425169a233a212c4830e5615f43ed82c311d210941bd86f48afb385435d85c700ba23a4002873d11b9158e47f81e300090dc648188f30aca23a4002851b06e10d06474851b06810e3e5908f0307062e921b8c47f0a0a15fc1c78a7e868311fc015c02b11b90a262028c8d08150a1e51e8299172907a64578e7c832f304c7044181849e06846098dd282d3140c0d381808223) (ReplayFast.packedGroup 6 0x14402a805702763b7c16c86310c820bdc17c824d02f21c3a09dc051021e1bfc02980570e2e05e412681a103ee38d2071c0510e021d1402a805708c61c62028c13b05a60144071805d0a2629b40a38ae70242008c115824902960354101810f0e8a1d5c3a4850302f23f0a101c38700561c644a5872681c7038c10142058e8a117438c41419d6e1c6209dc05500b2015c0a0807701c704ec071420380aa016402b81418ee21ebc766869d0c6e3b7c087413b80aa016402980570ce2198c701831b0eb63b7c3ba40e380aa016402b87690f2a3b3434e86371dbe1d32043c1fb0b6a04ec59c80e3086e021a071c5b516721e0402c805300ae05044258b6706462d9421d8b6b019e2d4420b876d0f421d4c3d382d901c6146c15c414180a601640a082d3151608145ae820316de016402981d314b5050616981470b6a10ec78c413b83f604ea043c5b51c222ccc043413b80aa014c02b813b0e321bf438b86b10c1e380c76f413b886e04ec0a08a8b09f211a43a282eb0c321aac2da825101d703ac23c42eb80a6015c358413b828211a409d875308561d220a0c6ff09760e1a09dc5b508d21d1409d8575046a165c129825f0362068469f413b8e921d4c02a805302760bac1a38b7b028230f2234c05500ae118e0d0875e83f707ec1cb8419886e006a1f2c6350d26015c02c8ecd0f810ef622e873a870f3b4422e41fb872e07ec08787530e9215ac22683eb0e721d6a0fdc5b7070e07ec02a805900ae11743af86330c6a36dc33386931b8e191c06a8ecd0f2a3b6c3b387b4870f016402b802b070e1eba0fdc1fb0e4e360c03886e8872f016402b873b0f821d841c3c45d063b0e5c31a431b80b2014c02b86711d963b32165ccbf03da15f470a86b31aea1aec2e3800508b62c9a004c00915dd079616581e486030c7462842799bde224210ccba9043108ae71f8220834716043944169983a06ca086c27b005504160118f0501c103fe0158af302e21f4a061caad020a043203fc5a31b7a18941368281034221b2037ce39062100f63b1884c8063061c1154029834e1d2a00dc40500de00f401485b7046a006c6278b93070e150c018858b1b9609e42ab403d806201bc2db90151b0500c66e58029006201fc2db85970aea0fd4072800304ae00f203fc06f05a216dc03f8405094a16aa03fc4050a4200a401d833e80df01bc03f40b98c7a05c4077406f82ea00a44878404806301bc0148031156a1062018c5b708f22ccc01483f9011600c46e58de700de13a461880b9046a07240618b9d1c963b5a05cc029083201be01485b7017100f667083c90aa100a605b80ff007a16dc1198dcb00620c0403781e700521dac561884081ff08cc037802b1b9603fc808816881ff01bc0158dcb124201fc07f8169816e01bc0188dcb02d220f41f6883a82d302dc0d8803100de372c0f38029034603b40be88c280df01bc20281690742375a037c06f0b6e11e20b4c16900dd0c068088474807b06c45ce850f038a392c6e5803c83b3063c1e4821880df08cc0ec84070062372c70c86a9016e079c0d080290ed601ba117c08b1c850766203803105a216dc73880d5045e09ac0ec842b002a109c4ed80b7077a06c403741d9845e372c2db803105a204747388d7d0ed606c400a87c503b108be2db82d11ce200c46e5822f1afa06c401481d8845f10ac213893083b3372c70c8fa8825b15741f2410d953e04345f540b99c562ccc1fc85b71c561c841688dcb011602e45be830c81ff0b442db8e7081e310c41f584688063101c01880f10b6e15d42cb805f09c603fc6e5800f080a3144027812d128a09ac0c080b7113104b66e580f10b6e15d42cb84e30062017c07f804f0d5238640d38ab88063101407f80f10b6e15d42cb84e3080e1aa400788f50a06017c02783290072314407080cb03b210c401580b70fb21c1c0188a4f154604b46cc41d995b602dc38341d7834e2e9a089c0430e11042616e80a681e3017c08980ff1b96013c07881d7037603546e58109038e007401ec0f50079042657481091575075e45880db0fd503c602f804f022603fc2a18dcb01e2075c0078355001a071c0ec81bb0fd6250c218817115910766006805f0c5a2bb4574858b1f8210c438e8acf005608cc6fb41d7809e29f454084310b16250c0dd8c8514d503c608985431b96075c45881bb00be013c07881d91bea29ca0ecc05f009e372c08988b1037603fc0078355045e211412781d90c0219b47d18004845f003c2db82cf1e3602dc62884e70635075e02f804f022603fc6e5822f0fd606ec13581d7034e06844128ab50f9508be02f804f1b9608bc18086b910ad0c066e5894908c60a0431086871f9a0c02231cdcb034e0c0655a8944845f372c2a1805f009e044c0dd826b1e2e03c40eb86210c360684303862703b209242db830d059e08bc432411380be118c20388f701fe372c4a389eb0226282402785b7080a00e40708c6d13d623dc413830111362e740d08065149d118e07f840511ee209c06d8329066e282452b80b711350ede28d8a0e81ff0edc2db8dcb00be03fc2cb857511ee251c34f826b009e060444d40ff80be372c07f852702ae144c28781b1009e19dc2188adb08c61c1c47a4463834e118a33bc02b128628145508a008a4f03fc0b4ce2b0a4e101207fc5b71b9603fc3908e2b1666)) (q (ReplayFast.packedGroup 6 0x36428d863b0e1608a429483c10166010c37884630cd60fbc2f582ef0a0e205a021ce150d761a4424680f9008612f417787850a0f080408a43d58e3600141ea80f90fa90f5600283d50a0e210400280c711920944602820111c1141e28882d3000a2b9439988c885970b2c00a85070a5a150c39f805d0f05150e16580150a5a141c1b8854300ba00fc02f84230336159461f86508a870b2c00a85071b0e204a296c2cb002a141c1b88e150d6a1874296854310260abc76d80d503420a022a1c543007e2d54328454396860cdc0e78e1d03360a22296c507059600546c387828a4f15646e486f68a0f0b2c00a83710ab2385435a86651b0e193a165c3711c2a1ad4366850706e2385435d85c70d6a0b2c28985df0a4d0b2e70a86b31aea1aec2e382cb110e116c440452795060012283c3711c2a1ad4246855915d6199459183711c2a1ad43418f51065211fc3c186b300be15942a68650855f0abc44043cb866a06aa1b8c05f0796266c4b6837113c91416275871e8a03141475c43cb92da0f2c444852711c90f2e4b689e511ca14041e58ab513b90f2e4f283cb1036111c472855d0b8a1b5c6ff805e879725b428389dd11ca14b44f2850100ba272c28d83ca8a5b2224293c2ff13c9141e472896d0b72279417f88891b1e1406136890d002912ee16982cc890f141c27d886a88bb2c7c7048486815f02bc22e44ad906200aa0f8cb6303e22d6c5b644a9801e2e22214c63d02a50f962bd83c7840213aa1dbcb1f0d822172101cddf173a080c71382c48627100c746415382a600aa08ac115115909361898a09076e09340c9803f033623dc70a83c70d69093621489ad11ee0edc4f5824d0336017c282825304821a8c1e3c61d07c90c0e2548fe0849b09341898a090a221e941e3833d095a12ec41383030b223612181c2d30a220c0c7c885ab0b26137225dc3b713d6112402f8429135a23dc2ae9004878f0c4c504805f085226b447b855d076e27ac12687a5078e209c2249004895b10a44d688f7049a12b41698827121225ea256c05f049a0c4c50485110852013c2568ecf1c5112b602f8429076e27ac64581e907ce2c321dbc8f7085226b44bd83131412093402e8909104d0c4e21489ad11ee172402f417f82fe0c4a126c89b11ee068402f8507085226b4126804f03b6182435583b70a7110a647b8a0f095a12ec21487ab141110a616784290b6e3c6a25dca0f097623dc2ae8bb7113512b647b8429003614040d384ac8a0312ec47b842900361cdc256ca09095a10a42db8447088a209c4f582d11ce112ee47b826d12f510a647b84291412069c0c984291412385435a8683097510a60c988f70852226c16785011406144457245018a0228240c985270ac2385435d85c70a5a27ac19b805d104e10142238421124e283a296ca2d141d149e44d842911ed14060c988f71c2a1ad434181a709773f3450744ad886e280a0c4c1890f9a19ea177c26b0ace172c0cd803f05de3b6a214ce150d6a18740d083e59c1225ea089c15d02250c8e2c8859316890b8e2ca8b468227044c171430f8a0e06840c64303866a12b2148ccb3187e14b473942018522385435a861d090619ec0cd8e0904020c0c5a1875d0e9e1bb421187e48607120c33d819b0522385435a861d06050806187805d04010c0e241857908820c0c2ab42018522385435a861d090619ec0cd85790aae0804181c2691e6e102a148c4830cf615e414888211686120c386805d1db6003c37a429185220c0c1f288cd1192232c21483e70dc50c0e0028323090615e470a86b31aea1aec2e386b5036e37cc06c844b04920c0c7838dd9087e110420581dd0e26240410e4323890619ec70a86b31aea12842888005064612ea181c303108512ee8108df287b316e41cf4291852238543598d75084600142dc82131c6237ca148c57b08720a42187c4830cf615e44104113861e0f62028c0510225040e028810281f3014407c446980a233d2231c05119251176028865e887701442eb43d980a217721bfcd5f021d0c8e191820907b2377c1bf43e584a2036400243cb8a0a157422283e91e0507661d481d8877b0f2c20543979ce2139a1c3c1a10ba10c761c985a504790c6e598859516690c166be83f485ef036c52541f3914e2c020f8cb6303e207cc64c42eb860a097a15cc2cf0b6e355c6ed9018840b2bb459a84b716950436015900b0219080e6ef8b9d0bc507ee2b686ae83ef146c41c416b865239ba0a4c0d5029105067f784db0b5d04ee7a4846d026f1c4c21f406591e21f8c032884c81c7003401b82c1156a06ba043c41700bd0166235850f08360cdc41b813f087d015e2808ea680a3014402b857f0ac2014202bc05700b2015c00240598d6a18c422e875a80af014402c80570d9e385202ac62f1c65014e1e58eda80a3014402c805700a6015437d831d010d015602a805900ae111c0718ea50bde17b43498e031d9a3b7c3ad40e383f6015402b87450eea13ec0a0405380a6038a043c05103f6015402b86eb1dbe1bba029c05900ae3b3434e863700a201540438edf00a61baa043c1fb0409014e02c80571d9a1a7431b85f300aa014c76f871702de021a071c1fb072e015402b875b0eea1ebc76f82d90c6e1e9c36f856b0b66112c21b816a810f036c09b405180a21d8402883e5077901460fd808701c6) (ReplayFast.packedGroup 6 0x12c04380e5086e0452025c0b3014e012c16780630052042400a408780c6012c2b480a701660b3c01785b7091a171434683f31f46021a059c0a700c600142ae80a90c9e272420083e90452276a054c02f014e02dc02540a7814e03e40548819133207844b540a989f603e42ae80630b8a1a8c34684b104ae12f429c86a7039a06344a840a7814e12c4025856900c600bc072825702ae0ad407c80a90962095c02580630aba1a9c52280b30c9d02a6053802f0962018c025856901ca095c0ab82b500520b4c545899901520fd45b08d610b2216aa0abc02f00520b4c5458a3b0666139c02e864f07ea34ac3538b610b6e190a08ac3f50aba010c521410989f6156c30f40a9809601742408014814f012c16984b1005207640ab81150152042405382db133102a603180a8822b055c57b41098a4a06ec03184b101ca13ec7d18a35192102a649b87ab0229021e15a81148097012c043825105e6018c25880e504ae200c12f8a36810f2b44025c04b01522104017801b086e00ac02f851f010e3d1a054c04b005e006c02f84370b6e018c2588029015222047a386dd0cfa1fdc6c187c68153157412b880280972324025886e80c702a40318029005e210456f80a901f323240d68f84815302a4084806310c202a41418029005e029c56f8bce8167017400a40a980c612c401780a910a603e4437801b0b6e055c059815d055d055e0148157005d03e60318ad1015300a40548d85005203e40dc89110fce07847ab891e837306e405986c2837300bc258815d886e08cc7aa40f99386204c01780b701f102a601785b50b6e02a44e180f9971e078416b8818815300bc2db85a7015200bc2db85b50b4e19440ea8993088a263a054c05d002a12044cc82cd12d5018e031804b809602a428f802f040e142c12781a1022a1a8c35286a10c3a18146ba902504f6409c37c895104d206e416a8bc08153018c28f827f0a15018e28f804b0ad200bc45688bd00c6232402f80871e8e312c01540878db6171c285406384a24122025c5690376147c28586a50d4218ac3428d750ba612fc3cf854b010e0a3a014c04b0052232445e84250009012e02580150052018c4cc85a90b4a3c6c4378261116e2542031c5a9005e012c00a850f0b4a3c6c03180a9088a112407c888103321f1a07cc5a9005e012c00a825100c602a4222850f0b4a3c6c01481a104be03e421b8303046a12840728257194102a62d485a50096005478d850f10c5018e2d4804b002a00a42d28f1b0a1e157427c8261102202a40318862815316a42d28f1b10c1018e2ae84f90b521ab430a81a1070e07fc20a806301aa052c3fa404b815200a4025886f13321c941368950809702a402588870a3605720f0d00711561b7a0eac2d90baa401a025c04b03520944397851b12d505763e28f0881f32204591899303c21942054c51301f20574054418588fe0e3a081c0ed0205057607c8513005213e40d387910d061a8c28d874b1f8e2d8207cc02901f226645a9896a81f303e414181ed121a151c28d81a70ae23c2439a85e902ba061207cc02f086e03e2081cf35201a3b4a07cc02f091a144c07c84070f1a101401c844b065229a43058575126903e613585a500be00a45e78464805300bc00d84370052144400a80f90a260014054cb23148900a607c8029020602a400a8937110e0b241358cf313c6186c313802f00be08b407685731a7a1f6a054c10301f200a401784f9034e079449b8887092a2e2c1278207055a180c351862113c6018c0ea80a90a7e1a1c0dc851707c20e6424b847b06522bf46ca83b483cb123428a4103800a03e628d81030052079404b89b7108222b428980f883cb040c01481150e560b7436c862b0ac5040e45e8103002a16a42d28f1b005204540f2861d19e621820f2c103002a143c2d485a51e36146c017801b09f21a8c285853710fa0fa421b88808207146c01484f9020622b40d387910e9612cc34386830d46142c4298513125a0e14774410381f2146c28987c51f9a1a0c351850b1542210207cc56d09f200bc55088d901f2020c225900107063c0207cc47f0a36006c51384371b3d00a608180f90a22268c00a85a9005e144c15a85a509f208a401489c903ca276a014c02f0036108401489b7008600ac2ed805e805322f41bf802884531064017410381f2144400a802f0a26006c21b8b230ca226dc3c140f9805e355c15a85a90b4a13e407c83930a1e127c12b80e510c628ec68a81031006190c2b4888482070e541c4838d16f2348c1d28d2a81f300bc15a85a90b4a00543e2805f06160b542d284f90ad617a40028887092a093c35186d70a7e16cc70583e1089611dc4ed40b3805e10dc40940439d5600aa017c3710ab200bc37b8371059600bc5f38527085a00543278ab51c2a1afc324899900ba0bec40c402f86e2168402180151c2a1ad434180f90ff200147a8802f1c2a1ad434186bb0b8e06dc05940f986e2010c541801481673d4428d828c8087010c1b882cb07aa385435a861d016600fc0cd900904f6152c07c85b905a20e7c4b540f99c2a1aec2e386b5036e16844b5851b0a521ccc2788385131d02ce021837105960f54246837105de1c7c1e3811480870dc416583d5091a16842b080430f162064224810313c60bbc28340439c2a1aec2e386b5036e0f5424685a108aa)))) (q (q (ReplayFast.packedGroup 6 0x8a2025ce150d76171c0be89b900962682115c17d142e1ccc4d9422982fa261c3998958844715ec417825a842b116c37942138a1e15ec19b80150402215427582c11a25082e01981cd8af60732053ce090336029c01f41e5955200520ecc9731c1223b20e8c3b907760f34581841b186d02463ff8b4d1015006600c8090827704ec202417d9c2a1ad40db817d0a363f9426d8fee82fb140c17e4165865a00520b1c6f5057904e61b18cff03a2336a037ce1d1db608cc2ca81648023243c2054001956a10641688001002216e415e813900de0854276822282731df40004011802208447ab400185a205f42dc8df9028e058c0798001083213b415e9018800316e416885ab1bf240e4785837d034616045fc829b05ca000202fc1d903ca241c4c4883501b6371c6db81d9137604e4136855d1d2e27e400a8e6b00be229209cc989120e04e40ec81e583ca26ea09cc1391069079610981e504162624483826d143208a413e861b1aea28346ff8a2283cb082c50c89f9088a283421381e48277100c09d413984da036c13e86230cfa17c450c8139022e2864506842704ba10fa114c07705a603540a5420b8416084e452890714460bfc4c4420b9312288c16889070a3605f482687b90416112c2278451141a16042b58bf90b5e0b542ea420ba0aa082c1098bf9064e0964173421387c20b4416a85c10a69082e04f808d05cd07be2638dc7022e186c2e6843e83cb27e41f48a230bb628320ecc2f30e5a0764179872d1c190766511863f1aea07f42b58a0c80ab015464b40738456088403983af0a8104c627d8a0d0ab2108c28d82130262160c22b8e1e83ab14f400a419986423142004c0090e3a0fc423c4189831226ac4668955136e26ba0c4c1d5133a23342ae89af031200541f381d913522a742248199100907662228a9c83ab06244d7851b0a1e0cdc0c180e510aa00540c4804f1a963cfc2fe82e2839b08042824189831226c20a4ce091b8e066c0a44189831207544d54189818e385435a861d119a07343b782010312066c704895483ab15ec4d789b11c2a1ad43418fcd034e23320e6c805119a036c5238954837723ec06d8828837318e420541ad802a129c60c8d13090a120c7434181802a30646898043879e13a2019c1ad00660604101857b057a031c0d68033030205c400a8ab507ea010c25184eb036a06e421c84088373369c266404387ea00545898d2906da010a0d6c033030205c42bd80c71db608cc0068699156a10e20c6c059036901f62f083cf1c79010e0c0819b00861b042b087e906123882019c18d030205c42bd8015018e00cc55a842307ea0af421c8349094634ba019c18d112600540638033000a10d42c186bb0b8e2d3c294872304921c540214033831a0604063819b0af6137c06a840708720b446d585b9207201f40198e04831b05c428781810336005406381c516860cdc0e7805d031a07bc26b810e831b063419b842f0b0639cc35d86b30b8e35d4144845b000906361db842f0b7906060b8803f1f761fcc326417d8b722ce20b8c57b09da00542bd82bd1cc905b62bb859882bb06d400a415788b21e7a08acde10809043619a833d04ed042604382531e9503e60d380f881e310c400a40eb8652182a059c10703b502a61f38014814f1e1c20f8eda810f069c2fc406382e203c433c85e5165d017e027818080971cf400a402f86ce0052014c51b1319005601780630832012c4a8802900be00bc03185b5086e08d40538253002a140c043404b8052012c02f80a71231012e014802f0aea018c6d7802900be00bc2718015136e2662014c04b132e012c054896901662214017802900c616d46c240b385b2325402f40a9805e018c21b805f0096205c0548449138e3b5c20280d504660ca400a89e3034e30ba054c02f00c610dc02f804b0aba094c08487be810f17e435180ea80bf017c017804b11c215d403185b5086e006c3dd405f80be00bc03185b5086e312c464825308ea112c6fe88bc80c7021c03180a91192017c0bc834b117902a60318087005200bc2db88bd00be01c46c187d480c7012c031802f0152265c4b4826d00be16dc04380291b06205c06d827d0c96188a031c0b30152021c0318015014e17e436b86bc8167021c01780a900c6005401485b71b06291422389c3136e2062031c02f00c600a461a823d09c6120c0c187650076410437a40a98152012c0598968821313ec4f140a980c600a401780a9014e021c00a80f98a06094c2fc8a450c821a8c22f853e814f00a4017819b047a029a059c08704a60d02043c02f00c6012c4ec8029010e0054054c7ed0305021e015810f136e276a031c02f00c600a404387e10029021e01780870152069c24685b70052017c6c1802f016624c4086820b0c360b7418b40b381661f9c488860d0fed02ce0b680ed02fa1fd2054c02b115a017c1f688bc810f021c48f85bb12a1029e0d38014810f029c0178087005609ac031802900be02cc30e80a9170e1b1c00a40b385b618a42f340a9814e021c27a802a810f029c043806305b600bc0148f8704a638345cf86410c8a18742e380a9002a08f40cd851c81531b3422b853e814f24c40bc893100be0d2c48840878caa018c57f802f005208f40cd84fb05160012031c04b13b224d402f83ed12d1012e05480b30a4a029c017801b0962) (q (ReplayFast.packedGroup 6 0x6b202cc0590af23eec25488211f76120c5a181ab019a3b6a02ccedb066e3eec14b801502d608cc15e8da700b213340da416b82d6361c115416b802a00cc12b800502d6146c23f870307223bbc1f586810d120dd41358d750c4a10f413e844b0a8e16ba0b9c9b70009054e2b785190cdd052662f859518f504e641f80148007000c00a40e9880629c2038c18b02d1017e01584c7021d004630e86310291001600881ff00be03a4169807102fa0014166813881d301c40be81cd02720b640748004802304e40388381000a05cc2b5817d05b207bc06a8c21081600442108329002a045c1f390690dce18cc083837280bf054c038817d02720b64038817d192a0012019c03300bd00a60198028837700cc0dd426b806612b2032c03300c909860198f72807b00cc01e41f7806607da03fc03300fd0976019885a832700cc0c940678066019a12dc03320390966019865884af00cc614425580663272128c0331c01092e0198d5c849300cc5cc4241806621ea11ec03315a508b6019900e845700cc4fa422980661e6a111c03312f908660198a06842b00cc47d42138066257a105c033128108160198894840700cc4784201806627b20ffc03313fd07f601989a683f300cc3cb41e38066208a0ecc0330fa107360198838838b00cc46b41af8066231a0cbc033117105f601989be82e700cc5094171806624aa0a9c033115104e6019898c826b00cc4bb413180662032092c0331001047e019889c822700cc42640f380661f8a069c0331051031e01987f0812300cc82640718066263404880710002287c0028a131a121574063817313fd031e0198091000234245098a1f0f8601dc5738a6d0872011c00a84dd0b86184c4a7848b032501c6019898d1072031c50f80711425031e01988390122263455a8e6b0d1e27fc22482f70009024601980051152024402f81a917322634127826f010e065c351853f014f0da400a409180663374048898d000a09b445480a705aa068412787591ba5029e01980a719ba02442dc82d1131a001413688a917f209246e986210b8e39c44ff80b384820052053c0a70066287c2228d8713fd029e019800511520c3c4c64091806620e44c6800504da157406d827d0c4a14044ff8edb066e003434c84fc8097093c1298878807f094c4284033809600cc100803f024a044a01fce150d6a1874048804b0ab200fc08f8223014e108c2b0819b02a602cc61f87a90bf6031a01fc0910096034c098803e81a7024402581310405031e2ac80d30cc902ce70a86bb0b8e1ad430e8005145a078c0ec40a7807e066c22e40918166012c111804b014e031c1f28c1d0122029c0d7818704be20844a6901a814f16e40488e150d6a187402580f30de6121c0538b1e81e7024402581130b42385435a861d0c2203cc0028139049e0684140813503fd04e6053886a81e7168470a86b31aea1aec2e382151be502460258ab50166012c0638e150d7e192435b855901e604e40488e97042625d209cc73303c608044ad40f3818e012c70a86b50c3a03cc39981e3014e080446940f39c2a1ad430e804b014e0012059c04b027203cc00a800102e2108c0594171807e066c70a86bb0b8e1ccc39e88cb2012254a059c03f03360014804895d1c2a1afc32486bb0c0e15841298fb101662be2079c0f30273082c02541138096044c76d8033023e07340fc8222826310cc119411f866e15ec7378033156a084a089c04b0af6044c08f8033156a0804160801509d6399208fc04b007e044c0cd857b002a00cc1008859023e0fd407284eb0f62147c607411f9e0e1cc41e58e6e8227012c01f8c1d0336385435a861d0ac220846ef81af030e044c2a484a509460054019828507ea15e40a98aa901ca108c1758291127e111409c820503b1044e09880f3809600fc6ef82c5023e30740d781870af6224c41087310336385435a861d01e6044c205801500660a1409e820101ca13ac0278d4b0f660814530865703b20e543bc4113894a128c0e281128263012c101803e8227097c160901a81b33a0c205404b82fa012c06c811310662acc3e7411381b205f4089884915660012089c5611c2a1ad430e842302fa036c8278281034221a206cc17d01b2012c4198e150d6e15ec2ac8113002a13b474b89f70a26013c25c8b12822705f44198a1702fa0ffc50540d99c2a1acc6ba86bb0b8e15840be801502e20a0c09887551be603640fe8733057609541258112826304c400a821907b20364124873309f6385435d85c70a521acc6ba86b5036e05f41148d1f2012144c82e8dd8843338543598d750d76171c2d38df309f608567188528826338543598d75009605f409884fb1bfe14344124131809605f411584fb10560b3c0b88e150d6635d406c817d03c6285412486b5036e15e416189ef0a2637640ee821880970854025817d0262001411689868263085402582511c2a1acc6ba817d0af608f41168131021d08f670a86b31aea05f42bd802b026337fc098422d9c2a1ad4318861d2012052417042158096094470a86b31aea1aec2e386b50c3a32c41168429042a08f2128ce150d6a187416880010b7208b41cf823d82fa001481288a2845b05f44c38ab310d1012e2bd865d009608a60be80050e662342025c04b1c2a1ad4318861d029208a2025c04b1c2a1afc32482531c66) (ReplayFast.packedGroup 6 0x3a420c80cf02ee10fa00cc08d17aa0572004c4e30aea02dc01184cd0aae2fd423d81690032165420380c9056e0acc00480bc828b04ec63c400981aa165416985a70652138c2ba8e2d04723a14004804f015a03fc2498806815b1edc5638157158900662ba85a70b36100c00c8a7080470cc419c80b70a2615d42d588730b22163c20380ad0046032408c40ad803a06540c5815b015a3d82068cc41030e099a00cc4e308163b7406881690031034600e848b01e900662d385750b360b4c1bd82cf09c600640f6802301a213342608bf509e6051407b8e2d1915051621b84e30aea12c414182ab028a053407f81a7003d053655f8c6b18be314c0a0817f029a13bc1d08c60828b201c0278abe80fb01f41fa4129835e2c4a093c5550aa613641ee834c8227314420240fb81f6345c07ec0e3161503ee0ab813b1619036e21e848b0f1102fe102820305fe04d205ac43f088610142278e2e8103120400240798fae031a032c23d01ca0fd412a84b109d63582028cab5006b00d473581930066002c02881a7041901460198193009b081c08940358066092c01a81930016075c03140358326147c00580330326092c03386690d061a8c1068113006a3e5201ec04d202200f42dc82bd0abe16a416882bd023204a45388699080604045588066809b00f42dc82bd0abe0b440268e99087d0136538839b087d00f67268451057a0c1c0b0843e806b02a4101401f809e2b5200bcca715aa0504654400b8016005c06a8bbb14e1002e2dc80d5083200d400b801f037615ac005844b007a0134031818501b6078a026c05304a201342ae80db03ee3952026c20300ca02a45b9403d81aa106400b840b1db613b40cb403588d60132005c0d5002e29c400b80d5003e16e4720800b004e0b3c03c8081016a3b6c01e4027862216ac05a82110a89007e1688145019e29c200bc5b9002e11dc06a8419057a007c05f8351147a13b427580351db615e45928dd509c20a4c3d1401f9776005e2dc80d508320134179845508d6009c72080cf2022059c00b801f054206e473b80fb020e03f40288b3481fb13b422084ea80a3041c14e80d516822adc1438aed01620efc093814f00a21b4207dc8d5006a016e6418c7f02822b3201ac49909d9009e06a840b01aa39e42dc804d08d609e451e8027083216e425a8d82804f106406a8a3d037602a4013803501fa2b1404c819309da120c76d833d0452058a01aca8502822f8a013c41901aa06ec51e810701f6009c54a8a490132016c01a8193039a120c0b141cd883213b20b1cb8902c5061620c800501522ad4205803306521c0a01ec419007a0c1c16a80331596014c7f18184836f2f345da853317a5039e05c880701fe30bc07341b598ae10f20d4c033034e018c0334197832e2c4c0d48d2f02760d4468e41af828234a20cbc19703532c4c6348403020e2ef20cbcd291a5e038c589418d80c6015e02b8112830b014c10a8b1f0ad6195c6ee40578cae015a00ac36f002905f61a1801482e70d1400a416f86b600520b5c3e30029055e1b0801482a70d7c00a414186c6005209dc365002904961b58014809f013c00a410386560052079c3eb002903ae1ae801481c70db400a40a38856005204cc3470029020e27d852880c7195c0418063006600145658b1f0132061410140998cae020c0318033000a2c7c56586ad0a262c841ba85f5153a207404c408380a6005400280630066020c240820280c7018c10180a3005611141f48215084e1f7a051c1af00c6080c2888f57002a07141f382d9042a15ac04bc5bf0009018e32b8063156a071402e80f3042a15ac0b788b5035d018e02e80f300563b6c00a80d500c5015e12d8005035e028c0cb8057000a06bc04b8033090615e412d871104060854071801480af064c139805680ff157403f40e38ad60f9c39c84db14bd031e230840481070f9c19680598e060012029c05900a6031c24580830892080c78380e30816110400a80db006605a45d740e380b2133a063c05901061124101820b024a107430d8f16810701640f180e3018e020c35180150e7a0012071c0591e0e014c09280e303d600ca071c0f300b2078c069c16504dd020e0798083026205ac30e808719e600cc55a81d88107034c081800480b30054029816b06f20dec6ce805900660cdc7dd8edb0466038c0c64059800a05ac2d080830ad60162041c22302e6085202cc51b08fe020c07583290d420ef402c852906ea0f846f48694825300740068e8c81d735d43458140810711fc2478eef0d020dd46ba8ed50879016609d840a80a704a402c8015032600cc029800510b208f407280eb068e047c10a81570352112c04184b28253064c2d085690a3e054c00a83e7025236b4351844b036e10f41ba84ff0009054e0c9851f01ca005412c885909d63562029c01500a604940b58153156a05f2092c135089204920bec1930b4205f4224820303c207f20bec1930ad2078c098851f07ce0c920a9c015032600cc272847d10b21dcc00a81930402185c24e8329041d014e00a85130326014c11180590066054c00240eb89ca3562029c00502d6144c7ab80150326168402983751e8a306c34b82d90d0a15bc0c44053887a014c1de844b01d600ca02cc05902f906b600a83370a1e12bc76d80e31a2505f60b583370a1e13f42758edb01c6))) (q (q (ReplayFast.packedGroup 6 0x6427b8017202a0ae201ac035002f000400b8f3a806b000400c804d006a10646d084e7036231a405c8cac809b000400d8019009a162400b84e709320cd419e855700a20156783827680a3000400c801b009a005c27384a30b1232146458001003600640268589002e139c24c84031c9a0222026c00100323cec6f081e48033102c000801b0032005c01a800f06aa165420c85b702ba01341fa8e69197a1b92026c001003600642ca8017006a003c1aa815d0002006400b8035083216dc27383f500de39a402a40438e0a10f200cc001003600d400c858d030100660008419006a355c02682cf00a2010c1fa801902f63b6c02ac03701b1006609c81b101720062028c05100c5006600c8adc809b000420c8d570b6e013402a82f1061a0c1465e4055809a01460298d9507b610f2026c0011aae018c0008d57000210642db83fd186e086a01ac0010036106401a804d1aae01442c68055013a3154031c5d900a7014c02cc0671a8d014e0298b2902de2cd202ac001003601442c6804d1aae00d4210805500c60164033816f014e0c6a033cd5102a62d0202cc001003601442c6804d1aae0162031cb291a8e05046a080599b2a09c402bce770879015600085b71b0610641fa800108323a241d1843c80a7029c0a08d4080a300040268d5705a216dc2af8001006a01340288f3b013a0d5c0ae4051800201342db82d11aae106462a855e809b000416884190b6e005c026839707e90136000801b05a216dc2ca8017006a05741ab83111cae363c273403580020b4427b8001003600d46ab82d1023a011e2018a3c806b000400b9014806700042ba84e307261d0479e4029960e328c0e98ce6803332d40a98cae802b347480d8cdf0251002e63f8c89081e321a002c001088608cc1318404800300cc031855d0002002c002801500ba3b6c02980d50b8a13ec28d8a4b0d4614e41298212802b00cc031800101220054109801900a60bdc09840198016011c0008015000a07f40198f070152146c1098029022e04840fd87d7006a05c40638f91091613aa00ac0050066018c00585110032014c169801505b209b416381dd0562045c014c047001600cc28880b5087e11b46c2401580660b4c00580471e0e04d40548035080e1014097801501ba0cd408686e103561e8c3654019812200cc031855d0cca1a8c00c8135005202a429b401980660244031855d0d8a380c33286d70d460b6464b8117009a00641004035801600cc6c782d30a22000420d846d087a10fc6ca80cf00ce100c13c40338002090412f8001058200b60278afa802b000402b40119b2a10f2005c00b006a00440198063005a088c09a80a302ca02a400a80870ca500b6031803500a200cc16c8055040207e42b5803d00b2040c04b82d902d614cc01685b080b300cc02882d90ce6001202ac03302ca02a402c40518002071401a81fd00660594109850900a100d601a80550015019e160815c80ab0204019405183522fba008c01100aa00040c6803300ce01540c68b530065004602a8035001606340008011097618a40c48cb7013205c4028819280cf034c0fe40558446019c02a80990325019e01a800100160b4c02bc22d05d2000415f825d048901560c68033034e015409a805180ae00d400580770a260b4c6da80510365015e2bc8001003a09d416081be80ab00cc28480010426063433f86a5003101362b58ffb0b6500f66fe877700a900b636b86df0c3a18c43248e091b8e39d483482f9033e00b406b8225029e02ba01ac00b00a6019c019400b8cba00060008057000a011c0058035047e00ca01ac035008e0004005804d00a600f416885b91ce21e8c05f8269015209f431085c70105013627d807e8003011c0318001156a0132033ca4500c50146289833900ea074460e8220808f014412a83f50872011c0278b3c80a3361c0284065961e34440a98d1880a313b421c8047009e2d12026c053009900d601a806b00a214440c984eb0fba019c032406b806a13ac03580e5047a32ec03684671bc212aa036c19309d6356404c82150342047a035c19309d6377c1aa806d013201ac10a406d809e2cd2035cddf06aa00d4275806700d6002c0cd806d0326047c102851f013202a46ac86611aa101b612782810c42181c02781da80d7064c27583f504aa29046a88099023e080410c84450ff5019e38f8233035a10e2026ca45006500d601a8193009a018c0c9803308fa0e640d4878f0d120ddc130404d806611f40338249009a124434086891aea189470482610f3d009e04d8dc28033094c05940178832005c00d83f5016e32f42ca857509c606c4183814d1915005e00d85950b6e009c201801705a2052a00bc01b004e100c00c84e30b2a15d404282cf00d6005c26181631b45005e0d880e9019e01b40778016810b006c01384030032138c2ca85b70aea0c2c27b814d0a8a35f45c980851d160c4a042c2a514e1009e00c801b0b2a16dc2ba815d09a2130c04282cf1afa025418582390816033401384cd0142003c63e82c481430b3c52980df028e058405083df069e366c06d82f08297009c0a5408582ba15146c1808509d2058e04e8089800e29c2042c15d1b2a0ecc267401989c6006c2ca85b7010a02240468019080605746ca84e905a2360c0d18027076a14520a6c2a317e9006600d85950032) (ReplayFast.packedGroup 6 0x33b2018c0130062025401280a5007605bc675403b806200940528d1b1a32005c2088793181900c60098055017e021c04a80928047147c3f74017827a005c011402f80f2060a009c025005e019c03684e7002608cc0b44013804a019c03680a500b200bc27384a30026322a017c0df0075009605f808701a6029c00bc161028e01b4022802f1b46005a009c013004a063c0328057017e052c043803104cd015e009802500ca046c1d481cb18763e8402b807f00fa00a428f812880fb342c03e8c16804b004c012806582b2058442f4025827a008a009c065018e04f40438089004a16942d3813501563b3c268802302b2058400980fa815704d410f821d02b2058411b80131d7a03ea032c18f042e02fc0a580870b4a169c61c80d080b3016403240a7817e021c049c0d30045023e09d8afa80fb104c098407989e61b5436984b71ecd018605482530171008e011803b80760156033806c8077009405283f500b20cdc2738d1d02762c4a011c0bf010e169406d80250046132403e806d00aa038c5554023817e021c2d385a501b6052c01280590046005c0368c551d120fd41d682210076015e58583fb19d500ee09d8b1115f6103c0b740238a4200ec19f80230361009602b80bf01b6021c2d285a7004a01846768ce300da31541fa807d1d1201946968023012501860b0814700da0116030888d005d009602b80db099234640128e1700c201b2012c05701b6132468c8045099613cc0a58ced044e2c3c0328061015601b462a83f502ca3a241c083ad18ca34846968b7502aa0f14049802500f101fe3cc83a91955015e02b8d2d02ee009c03f80a11a6234940bb80270142023c744853b02ce0bd409b81c90e86043202bc0a702c2051c02b806c814f03942258799195637ac2d6409382de1134073407f804e3bca033c02f00c2378407e8d18805f019c01780e31611019e68880a7161d01860ab8141161d016602c8b0b024a343202cc0eb02762c2202bc057161e029c0a08d1106a6346202bc02f01c6055c58483531615015603680e315f500e602a803901c6055c58b4055963234dc09d8d3a80732c6c0a08d38802f038c0ab8b0a801302b4071814102910006036807f00ae058c00b80d90002020402a840509820a5414f81891d2a047c05e400180da01fc02a808102c6005c02b80d9080a0a7c01c816b00b23fc400084c31b46024c37a400180ae01b403f816300aa020400d801702d6101402c8ff1091600e419480d9028a041c2aa806101c20004004406181ba090c08285a900c101660cc83010aaa0a4c083405780da020402a801b00fe0244201805900ce365402b81270369015e6ca87ad00ad019e14984d480ab019c08a807f00da058c00b806701b201542734145958e0514640405581b2020401c8499066a01542ab406780fe2164036809100ce100c6a3401b803a006a0c4c4a30175045608a81d4830f143c273401780da035c0278b40802b005c00a40e7802e21d2004c01701cd000600480008047008c000414982920002056c0ad000100fe00b803e8097005c025416d82da00020c2c0171249060e00b831483030c8c000417f83e600020bdc31d000101ee00b807a82e3005c67c416f802e21c20b5c235000103fe00b80fe82d3005c0f4416584c600020b1c0171299058600b88ae82b3005c716414f8f9200020a5c5310001051e00b8cde827b223c00041398726000209bc191000104d600b88728267005c4914131802e2452095c017100d04a600b81328243005c427411f802e08ea08ec0171235044e6d780008223005c6df410d802e407a083cafd0001040e0c1800081ef2a2c00040f5802e1b22077c0171b99037e2cf800081b7364400040d98b2e000206bc5910001034e2da8000819b162400040c98b0e0002063c577000102fe2ba80008173005c4cf40b7802e268205ac01705d902ce00b82e8815f005c4d940a1802e099204dc01711a1025e2718000812b005c12f40918b2a0002044c59d0001021e2cd8000810b163c00040838b260002040c017056d01fe0008bcd022201fc5e2813b14f501fe03f8de1002e2f3403f8a7b09a22eb46d188af0f3901fe0008bcd02222f0c0928a7a80f307b432d4075802e0622037c113080d01b66318b0d020e311c5dc80c91c822eea035c04f1625010e04e808d013e0f4402140638002108409c859502921edc0a98c5c80b739e4008405199722b7409d8cb4809b16940388050806b0004202803505a60374783804d0b4a161402d8079094601460ca805080b7101401a82d301be3c1c0388051032a103426e830109ce12240954051802e1dec10f8027026d013601a80dd01be363c6c28b3900021014783901518a231c42ba815b105a10f462b859b0526056201ac01700020b4c2da8437080a1e041818a8b167202d409e8e1118622c9480a8c510aea1484661401d886e000200dce11000100666538ca502a62b5200bc001006a006c00b85950b1a0ad400c804d01ea03dc00e809b013a070c6d18f8c809b000400c801b009a005a01ac0010036005c15a8035059e16dc2ca80191afa3c6c5c980f5008d00d601a8e4d0002006c00c8017006a16546f0809b00a20274201852f00b6327c08381b680a3000420c8c54809b165402340358002005c15a801b0032165420180f71479005e0008035059e)) (q (ReplayFast.packedGroup 6 0x22ec0fa82d903bd002600f8405080e003c06381891c8a00240f3400d803e04bc2028f07018e0c7c1d08277009201ba004c01f080a101c0ba813f006a005c08e4007801e000400380c702260024006843f019e004403a804f1691004621f8117018e044c08782d900be0354008400d801e031c08981bd0003003c06380030036000406c8009001a100c0098a3d019e059c75140138006031c06c800d0806005421f40099b2a004c21e4001800e006c007802b021e031c00f8407080a03540c4805b00020024058800b01de391401c82d905be01d402780a303ce2a6c598819d034a05f40b984688017007c0978405080e000c21f843d15ae04fc18f80170b560e9c0374007800e007c0058019087e10f40678d95008e003200cc00b000e007c22a8013001a100c00c84550016001c00f8013001a100c1eb845302ce28f200cc443002b033c51e401387b6365462b400b88aa06f421f84550022032c0058c550245004621e8ee70815002e21e843f08aa000c09f8ffd07e9001e22a8003000e101c202812f000a19d421f85ab027e2b5a003c40701aa03cc000400587a23a241fb8c568007003c001804f00ea009406980190186001c00e80f1002a2c72001c02900320084202802901a6004c2d28ead00323fc4012833904ee000c47780cb005a009c0bb80a1000a094c00840038046009400c8013046601c42d285a701a63784001814718aa0eb47448051001608840c240298032101a010c013003208cc01081b1023a00a4016c0d30026169475680191fe204bc13b8405004a08cc011843f087a032c0b2815b000500a600c8e4503cd008601280190042006400982330b4e034c011843f087a01342374013804a00640098407004339140614013804200a400980a30059004e2d380d3004600642268f2d080e10fc21e8405025e033c065831f08de09dc0ad804d06aa02540738012805b009400c8d62804301d401085030ab6034c016802b11ce111440888be805b01d401085030052034c0168df713ce04245228385071a0cbc502402d80ea03e4010c02901a6008403a89e911ea28042fb84450aba05e42914029804a034c2d2801920820fd40148d7f0006075419d84408043028c0698021015e026c05b844d025900860698021005623ac129844d088a0e2a010c0d3005a094c010402d8aba05e4239847112e100a601280d30b4a006482083f50006082408185ff0881001e0c08006804b035c00340238192001a00fc091000d007614c80068033020c0034017800e035c6a94013927a042c06287508023340c67f80e31609003e0408006801b001c0ea809100a5001e006814f000e004400680c7009e2afc09580ff034e01c456a4007801e025c24180130046001a009c011001e003400c8013055201ec00e8016802700440079019012e13440098a710d52100c08080630256069c07f4019801e006400f8023813a004462a84e903c9007e00984d118aa03a40ae4019801e0274008800d172e006400ec0970061006604e84e906990046008800d001e006400f8c55003a001c262816d0b4e1d1a00fc01f02be0c6200fc01d000e131426981e4800f00340638006803b0034063801c8033003c008800d0552004c5388403203200340638013010a025c26880bb02ba018c00c83f51672061200eccc5000d005e00680b501ea07045d08b968023005c00e81e51bda004200ec00f003a0034063814d00f603bc2058da3087e033c0b8854f020d00760078013012e100c0ae84c309a2003406380bb054e00746454017845e315405a400f801e007c00b80f300da02941fa8c55045e14ac6d081b91d121a6c01180250a3e060a012cb43001a031c0e78e5b00ba377c2ab8ae704ed008e62f8c67082e2f7a00bc0e50046005a010c03d021d007e126851f01ca005e0278b14802b0b64087400f809e139c589400d9242003c006801502710036010800f001a005c00ec09505a607b40368013009e00540358a71151e2afc201804102a202c40ae8b0909a2132427987bd078608c421d85cf1d22397452a4017804201b400b801d001a007c012804f00c22bea00fc1b10c7a007a012c2d30a2601dc0394021802e007400780bf001a0fd40a3822f004200940388b3a804b06c431e81008043025c0bd839d2035007600b801d04a603cc0368147005900760068017003a03cc036814707ea013c00a8afb1672093c01f401d80ea03b40278a8e802b004c042806a801f005c00a83f500da003c279811b079230ec00e4015801a005c00980b3002a35b41e481c90752071c7a1808b013e00a401083fd06b204840ae81f10762079404285ab028629c200ac013004a2ce403b805d0a2602145c880150a422aba012c4f30166004c21080950efe406c645812109ce061c6ef84a32086093c0bf8ceb02a633a200ec06d01e604cc51c400f815203cc12389f0801b00740098017001a022c04681c906ae29c4201802502ba051c645901b006e126c06680c0801b007400b8a710026003c201800d06aa0574031814707fa0f4c017401d802e00740198a710d5200940b08c8a806329c4012c013001e100c3548d9d02ba051c645401d802e29c4006c013001a100c0e1808b013e13a41fe815c802f0074009c013002e404408c40138026025401280310076011404c804a808b004c0b7403b811e) (ReplayFast.packedGroup 1 0x1e000406380030086001c00f800b080e10147228189000a00342218175027e1c4c01a80f7002e3e941d583f9164a0024088806903ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25764 : (runProg 6 (evenMask 217) (s25764,get4 s25764 0) p25764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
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
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h90 h93 h100 h106 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s25764 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4977 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R Z5796 u107 107),Z1105,Z1105⟩,⟨(R u57 Z2097 57),Z7227,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3508⟩,⟨⟨Z298,(R Z5251 u100 100),Z298,Z298⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z6746 u52 52) u68 68),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),(R Z7479 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩,⟨⟨(R u12 Z551 12),(R (R Z5399 u90 90) u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1637,(R Z6835 u68 68),Z1637,Z1637⟩,⟨(R u62 Z2781 62),Z7727,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4203⟩,⟨⟨(R u1 Z825 1),(R Z5567 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1924,Z7042,Z1924,Z1924⟩,(R (R Z3094 u28 28) u64 64),(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5008 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1128,Z5855,Z1128,Z1128⟩,⟨Z2242,Z7269,Z2242,Z2242⟩,Z3568⟩,⟨⟨(R u71 Z333 71),(R Z5294 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1377,(R Z6763 u68 68),Z1377,Z1377⟩,⟨Z2599,Z7521,Z2599,Z2599⟩,Z3826⟩,⟨⟨(R u109 Z632 109),(R Z5434 u107 107),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1695 65),(R Z6857 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7755 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R Z4270 u90 90)⟩,⟨⟨(R u20 Z875 20),Z5602,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1951,(R (R Z7080 u52 52) u80 80),Z1951,Z1951⟩,(R u62 Z3191 62),(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5196 u90 90) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),(R Z6681 u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z7398 u80 80),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3615⟩,⟨⟨(R u1 Z392 1),(R (R Z5333 u90 90) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z6784 u68 68) u80 80),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2640,Z7583,Z2640,Z2640⟩,Z3866⟩,⟨⟨Z686,Z5462,Z686,Z686⟩,⟨Z1765,(R (R Z6876 u52 52) u68 68),Z1765,Z1765⟩,⟨(R u57 Z2933 57),(R Z7801 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4322 u100 100)⟩,⟨⟨Z961,(R (R Z5654 u100 100) u107 107),Z961,Z961⟩,⟨(R u7 Z1986 7),Z7145,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3326,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5223 u93 93) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z6729 u52 52) u68 68),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2472,(R (R Z7447 u28 28) u80 80),Z2472,Z2472⟩,Z3670⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5358 u90 90) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u63 Z1571 63),(R (R Z6808 u28 28) u68 68),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2665,(R Z7632 u52 52),Z2665,Z2665⟩,(R Z3927 u100 100)⟩,⟨⟨(R u71 Z745 71),(R (R Z5521 u93 93) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,Z6955,Z1823,Z1823⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7848 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4415 u93 93)⟩,⟨⟨Z1032,(R Z5696 u100 100),Z1032,Z1032⟩,⟨Z2030,(R Z7193 u80 80),Z2030,Z2030⟩,Z3425,(R (R Z4948 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4986,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1113,(R Z5802 u107 107),Z1113,Z1113⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z7248 u28 28),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,Z3515⟩,⟨⟨(R u71 Z320 71),(R Z5256 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1361,(R Z6751 u68 68),Z1361,Z1361⟩,⟨(R u121 Z2547 121),(R (R Z7486 u52 52) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3783⟩,⟨⟨(R u12 Z559 12),(R (R Z5408 u90 90) u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1654,(R (R Z6840 u28 28) u68 68),Z1654,Z1654⟩,⟨(R u62 Z2789 62),(R Z7737 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4210⟩,⟨⟨(R u65 Z843 65),(R Z5575 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1929,Z7049,Z1929,Z1929⟩,Z3105,(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5027 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R Z5961 u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2250,Z7275,Z2250,Z2250⟩,Z3574⟩,⟨⟨(R u7 Z338 7),(R Z5308 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,(R (R Z6769 u28 28) u68 68),Z1388,Z1388⟩,⟨(R Z2608 u122 122),(R Z7526 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3830⟩,⟨⟨Z654,(R Z5439 u117 117),Z654,Z654⟩,⟨Z1712,(R (R Z6861 u52 52) u68 68),Z1712,Z1712⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7761 u28 28) u52 52),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4287 u90 90)⟩,⟨⟨Z882,(R Z5618 u107 107),Z882,Z882⟩,⟨Z1957,Z7096,Z1957,Z1957⟩,(R u126 Z3208 126),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5202 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R Z6714 u68 68),Z1182,Z1182⟩,⟨(R u62 Z2368 62),(R (R Z7409 u52 52) u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3619⟩,⟨⟨(R u65 Z415 65),(R (R Z5340 u90 90) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6789 u68 68) u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2645,(R Z7592 u28 28),Z2645,Z2645⟩,Z3875⟩,⟨⟨(R Z703 u110 110),(R (R Z5477 u107 107) u117 117),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1779,(R (R Z6881 u52 52) u68 68),Z1779,Z1779⟩,⟨(R u57 Z2945 57),(R Z7813 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4375 u93 93) u100 100)⟩,⟨⟨(R Z968 u84 84),(R (R Z5659 u100 100) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),(R Z7156 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3337,Z4926⟩⟩,⟨⟨⟨Z269,(R Z5229 u93 93),Z269,Z269⟩,⟨Z1235,(R Z6734 u68 68),Z1235,Z1235⟩,⟨(R Z2480 u64 64),(R (R (R Z7451 u28 28) u52 52) u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3677⟩,⟨⟨(R u12 Z499 12),(R Z5366 u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6814 u68 68),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7689 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u71 Z751 71),(R (R Z5527 u93 93) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,Z6978,Z1831,Z1831⟩,(R u63 (R u57 Z3029 57) 63),Z4427⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5719 u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u56 Z2044 56),(R Z7199 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3443,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4993 u100 100) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1118,(R Z5809 u107 107),Z1118,Z1118⟩,⟨Z2196,(R Z7253 u28 28),Z2196,Z2196⟩,Z3528⟩,⟨⟨(R u71 Z325 71),Z5263,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1368,(R Z6755 u68 68),Z1368,Z1368⟩,⟨(R Z2582 u52 52),Z7497,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3789⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5419 u93 93) u100 100),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1658 u80 80),(R (R Z6845 u28 28) u68 68),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u126 Z2816 126),(R Z7744 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4235⟩,⟨⟨(R u65 Z851 65),(R (R Z5589 u100 100) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R Z7058 u28 28),Z1937,Z1937⟩,Z3115,Z4526⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5040,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z6149,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u12 Z2260 12),(R Z7285 u52 52),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3591⟩,⟨⟨(R u7 Z343 7),(R (R Z5318 u90 90) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,(R Z6773 u68 68),Z1392,Z1392⟩,⟨Z2613,Z7547,Z2613,Z2613⟩,Z3854⟩,⟨⟨Z665,(R Z5447 u100 100),Z665,Z665⟩,⟨(R u106 Z1743 106),(R Z6865 u68 68),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u56 Z2881 56),(R Z7765 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R (R Z4297 u90 90) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5623 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1969,Z7123,Z1969,Z1969⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4666⟩⟩,⟨⟨⟨Z194,Z5209,Z194,Z194⟩,⟨(R u56 Z1197 56),(R Z6719 u68 68),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u109 Z2431 109),(R (R Z7421 u52 52) u80 80),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3651⟩,⟨⟨(R u65 Z427 65),(R Z5346 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1542 126),(R Z6794 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2649,Z7608,Z2649,Z2649⟩,Z3879⟩,⟨⟨(R u7 Z710 7),(R (R Z5509 u93 93) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6905,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2955 121),(R Z7825 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4386 u93 93) u107 107)⟩,⟨⟨(R u20 Z976 20),(R (R Z5675 u100 100) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2012 71),(R Z7170 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3373,Z4935⟩⟩,⟨⟨⟨Z290,Z5236,Z290,Z290⟩,⟨(R u57 Z1245 57),(R (R Z6738 u28 28) u68 68),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2497,(R Z7461 u80 80),Z2497,Z2497⟩,Z3719⟩,⟨⟨(R Z540 u76 76),(R Z5371 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z6819 u28 28) u68 68),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2740 u61 61),(R Z7696 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z4073 u100 100)⟩,⟨⟨(R u12 Z771 12),(R Z5536 u93 93),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1843 u52 52),Z6988,(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u57 Z3033 57),Z4443⟩,⟨⟨Z1079,Z5733,Z1079,Z1079⟩,⟨Z2058,Z7204,Z2058,Z2058⟩,Z3456,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4998 u100 100) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,Z5841,Z1124,Z1124⟩,⟨Z2209,Z7261,Z2209,Z2209⟩,Z3534⟩,⟨⟨(R u71 Z329 71),(R Z5279 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1373,(R Z6759 u68 68),Z1373,Z1373⟩,⟨Z2589,(R Z7512 u28 28),Z2589,Z2589⟩,Z3806⟩,⟨⟨Z620,(R Z5426 u93 93),Z620,Z620⟩,⟨(R u1 Z1674 1),(R Z6851 u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u56 Z2826 56),(R Z7750 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4263 u90 90)⟩,⟨⟨Z859,(R (R Z5594 u100 100) u117 117),Z859,Z859⟩,⟨Z1947,(R Z7075 u80 80),Z1947,Z1947⟩,(R Z3119 u122 122),Z4546⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5052 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),(R Z6549 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R Z7297 u28 28) u80 80),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3610⟩,⟨⟨(R u71 Z370 71),(R Z5325 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z6779 u68 68) u80 80),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2633,(R Z7562 u52 52),Z2633,Z2633⟩,Z3861⟩,⟨⟨(R Z675 u30 30),(R Z5452 u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u106 Z1756 106),(R Z6869 u68 68),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7778,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,(R Z4306 u90 90)⟩,⟨⟨Z917,(R Z5639 u117 117),Z917,Z917⟩,⟨(R Z1975 u110 110),(R Z7132 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3306 126),Z4688⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5215,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1210,(R Z6724 u68 68),Z1210,Z1210⟩,⟨Z2459,(R (R Z7442 u52 52) u80 80),Z2459,Z2459⟩,Z3661⟩,⟨⟨(R u12 Z451 12),(R (R Z5352 u90 90) u100 100),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨(R u63 Z1557 63),(R Z6799 u68 68),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2661,Z7623,Z2661,Z2661⟩,Z3883⟩,⟨⟨(R u7 Z719 7),(R Z5515 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u107 107),(R (R Z6936 u28 28) u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7832 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4403 u93 93)⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z5688 u100 100),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u71 Z2019 71),(R Z7188 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3384,(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨Z294,Z5242,Z294,Z294⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6742 u68 68),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7469 u80 80),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3760⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6827 u52 52) u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2772,Z7715,Z2772,Z2772⟩,Z4103⟩,⟨⟨(R u12 Z777 12),(R (R Z5552 u93 93) u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u109 Z1899 109),(R Z7000 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u121 Z3059 121),(R (R Z4477 u100 100) u107 107)⟩,⟨⟨(R Z1098 u30 30),Z5741,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7216,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3472,(R Z4972 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4979 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1106,(R Z5797 u107 107),Z1106,Z1106⟩,⟨(R u106 Z2177 106),Z7241,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3509⟩,⟨⟨(R u7 Z317 7),(R Z5252 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R Z6748 u68 68),Z1341,Z1341⟩,⟨(R u121 Z2535 121),(R (R Z7481 u52 52) u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3776⟩,⟨⟨(R u12 Z553 12),(R Z5401 u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1643,(R Z6836 u68 68),Z1643,Z1643⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7728 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z4205 u100 100)⟩,⟨⟨(R u1 Z827 1),(R (R Z5568 u93 93) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1925,(R Z7043 u28 28),Z1925,Z1925⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5010,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R Z5858 u117 117),Z1129,Z1129⟩,⟨Z2247,(R Z7270 u52 52),Z2247,Z2247⟩,Z3569⟩,⟨⟨(R u7 Z335 7),(R Z5299 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,(R Z6765 u68 68),Z1378,Z1378⟩,⟨Z2602,(R Z7522 u28 28),Z2602,Z2602⟩,Z3827⟩,⟨⟨(R Z646 u93 93),Z5436,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1698 65),(R Z6858 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7758 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R Z4271 u90 90)⟩,⟨⟨(R u20 Z877 20),Z5603,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1953,Z7082,Z1953,Z1953⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5197 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),Z6685,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z7400 u80 80),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3616⟩,⟨⟨(R u1 Z398 1),(R (R Z5334 u90 90) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1458,(R (R Z6785 u68 68) u80 80),Z1458,Z1458⟩,⟨Z2642,Z7584,Z2642,Z2642⟩,Z3868⟩,⟨⟨Z695,(R Z5474 u107 107),Z695,Z695⟩,⟨Z1767,(R Z6878 u68 68),Z1767,Z1767⟩,⟨(R u57 Z2935 57),Z7802,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4342⟩,⟨⟨(R Z964 u84 84),(R Z5656 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),Z7147,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3328,(R Z4716 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5224 u93 93),Z247,Z247⟩,⟨(R Z1232 u120 120),(R Z6731 u68 68),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2475 u64 64),(R (R Z7448 u28 28) u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3671⟩,⟨⟨Z493,(R (R (R Z5359 u90 90) u100 100) u117 117),Z493,Z493⟩,⟨Z1574,(R Z6810 u68 68),Z1574,Z1574⟩,⟨Z2694,(R Z7633 u28 28),Z2694,Z2694⟩,(R Z3939 u107 107)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R Z6972 u28 28),Z1825,Z1825⟩,⟨(R u57 Z3020 57),(R Z7849 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4422 u100 100)⟩,⟨⟨Z1044,(R (R Z5698 u100 100) u117 117),Z1044,Z1044⟩,⟨(R u56 Z2036 56),(R Z7195 u80 80),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3433,(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4987 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z5803 u107 107) u117 117),Z1114,Z1114⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R Z7249 u28 28),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,Z3519⟩,⟨⟨(R u71 Z321 71),(R Z5259 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z6752 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2548 121),(R Z7491 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3784⟩,⟨⟨(R u12 Z561 12),(R Z5410 u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1655 u80 80),(R (R Z6841 u28 28) u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u62 Z2790 62),(R Z7740 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4218 u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z5579 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z7050,Z1931,Z1931⟩,Z3106,(R (R Z4497 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5036,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R Z6001 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2251 12),(R Z7276 u52 52),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3575⟩,⟨⟨(R u7 Z340 7),(R Z5314 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1389,(R Z6770 u68 68),Z1389,Z1389⟩,⟨(R Z2610 u122 122),(R Z7527 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3832⟩,⟨⟨Z657,Z5441,Z657,Z657⟩,⟨Z1715,(R Z6862 u68 68),Z1715,Z1715⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7762 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4288 u90 90)⟩,⟨⟨Z897,(R Z5619 u107 107),Z897,Z897⟩,⟨Z1962,(R Z7097 u28 28),Z1962,Z1962⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5204 u90 90) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z6715 u68 68),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2401,(R Z7412 u80 80),Z2401,Z2401⟩,Z3620⟩,⟨⟨(R u65 Z418 65),(R Z5341 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z6790 u68 68) u80 80),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2646,(R Z7593 u28 28),Z2646,Z2646⟩,Z3876⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5488,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1790,(R (R Z6883 u52 52) u68 68),Z1790,Z1790⟩,⟨(R u57 Z2946 57),(R Z7817 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4378 u93 93)⟩,⟨⟨Z969,(R Z5661 u100 100),Z969,Z969⟩,⟨(R u7 Z1996 7),Z7163,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3339,(R Z4928 u107 107)⟩⟩,⟨⟨⟨Z270,(R (R Z5231 u93 93) u117 117),Z270,Z270⟩,⟨(R u57 Z1239 57),(R Z6735 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2485,(R (R Z7452 u28 28) u80 80),Z2485,Z2485⟩,Z3689⟩,⟨⟨(R u12 Z500 12),(R Z5367 u90 90),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6815 u68 68),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z7690 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u12 Z759 12),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1833,Z6979,Z1833,Z1833⟩,(R u63 (R u57 Z3030 57) 63),(R Z4434 u107 107)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5720 u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u56 Z2047 56),(R (R Z7200 u52 52) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3446,(R Z4957 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4995 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1119,(R (R Z5812 u107 107) u117 117),Z1119,Z1119⟩,⟨Z2198,(R Z7254 u28 28),Z2198,Z2198⟩,Z3530⟩,⟨⟨(R u71 Z326 71),(R Z5264 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1369,(R Z6756 u68 68),Z1369,Z1369⟩,⟨(R Z2584 u52 52),(R Z7499 u52 52),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3801⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5420 u93 93),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u1 Z1663 1),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2818 126),(R (R Z7746 u28 28) u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4255 u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5591 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1939,Z7061,Z1939,Z1939⟩,Z3116,Z4535⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5043 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z6329 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u12 Z2261 12),Z7287,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3593⟩,⟨⟨(R u7 Z344 7),(R Z5320 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,(R Z6774 u68 68),Z1393,Z1393⟩,⟨Z2626,Z7548,Z2626,Z2626⟩,Z3858⟩,⟨⟨Z667,(R Z5448 u100 100),Z667,Z667⟩,⟨Z1744,(R Z6866 u68 68),Z1744,Z1744⟩,⟨(R u56 Z2888 56),(R Z7767 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5632,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1971 u110 110),Z7124,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4675⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5210 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z6720 u68 68),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7424 u28 28) u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3653⟩,⟨⟨(R u65 Z430 65),(R Z5347 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1546 126),(R Z6795 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2655,Z7613,Z2655,Z2655⟩,Z3880⟩,⟨⟨(R u7 Z713 7),(R Z5510 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1814 u100 100),Z6906,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2957 121),Z7827,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4387 u93 93) u107 107)⟩,⟨⟨(R u20 Z982 20),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2013 71),(R Z7172 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3376,(R Z4939 u90 90)⟩⟩,⟨⟨⟨Z291,(R Z5238 u107 107),Z291,Z291⟩,⟨(R u57 Z1248 57),(R Z6739 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2501 u110 110),(R Z7463 u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3756⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5383 u90 90) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,(R Z6821 u68 68),Z1606,Z1606⟩,⟨(R Z2741 u61 61),Z7708,(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z4074 u100 100)⟩,⟨⟨Z774,(R Z5537 u93 93),Z774,Z774⟩,⟨(R Z1844 u52 52),(R Z6996 u28 28),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u57 Z3034 57),Z4451⟩,⟨⟨Z1082,(R Z5734 u117 117),Z1082,Z1082⟩,⟨Z2071,(R Z7205 u28 28),Z2071,Z2071⟩,Z3458,(R Z4966 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5000 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,(R Z5843 u117 117),Z1125,Z1125⟩,⟨Z2210,Z7265,Z2210,Z2210⟩,Z3563⟩,⟨⟨(R u71 Z330 71),(R Z5280 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1374,(R Z6760 u68 68),Z1374,Z1374⟩,⟨Z2590,Z7515,Z2590,Z2590⟩,Z3808⟩,⟨⟨(R Z621 u45 45),(R (R Z5427 u93 93) u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u1 Z1675 1),(R Z6852 u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7751 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R (R Z4265 u90 90) u100 100)⟩,⟨⟨Z864,(R Z5596 u100 100),Z864,Z864⟩,⟨Z1948,(R Z7077 u80 80),Z1948,Z1948⟩,(R Z3120 u122 122),Z4548⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5193 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),(R Z6565 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u109 Z2336 109),(R Z7358 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3611⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z5327 u90 90) u93 93),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z6780 u68 68) u80 80),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2634 u52 52),(R Z7566 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3862⟩,⟨⟨(R Z676 u30 30),Z5457,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1757,(R Z6871 u68 68),Z1757,Z1757⟩,⟨(R (R u56 Z2902 56) u64 64),Z7787,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u20 Z926 20),Z5641,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1976 u110 110),(R Z7133 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R (R Z3315 u120 120) u127 127),(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5216,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1222,(R Z6725 u68 68),Z1222,Z1222⟩,⟨Z2461,(R (R Z7444 u28 28) u80 80),Z2461,Z2461⟩,Z3663⟩,⟨⟨(R u12 Z452 12),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u63 Z1560 63),(R Z6802 u68 68),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2662,(R Z7625 u52 52),Z2662,Z2662⟩,Z3884⟩,⟨⟨(R u7 Z723 7),(R Z5516 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,(R Z6949 u28 28),Z1819,Z1819⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7843,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5689 u100 100) u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u71 Z2021 71),(R Z7189 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3385,(R Z4945 u90 90)⟩⟩,⟨⟨⟨Z295,Z5245,Z295,Z295⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6743 u68 68),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2507,(R Z7470 u80 80),Z2507,Z2507⟩,Z3761⟩,⟨⟨(R u12 Z547 12),(R (R Z5388 u90 90) u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6829 u28 28) u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7716 u52 52),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z4107 u117 117)⟩,⟨⟨Z782,(R (R Z5554 u93 93) u107 107),Z782,Z782⟩,⟨(R u109 Z1902 109),Z7018,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z3071,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R Z1100 u30 30),(R Z5743 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2080 u120 120),(R Z7217 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3500,(R Z4973 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4982 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1109,(R (R Z5798 u107 107) u117 117),Z1109,Z1109⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z7244,(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122)⟩,Z3510⟩,⟨⟨(R u71 Z318 71),(R Z5253 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1355,(R (R Z6749 u68 68) u80 80),Z1355,Z1355⟩,⟨(R u121 Z2541 121),(R Z7483 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3778⟩,⟨⟨(R u12 Z555 12),(R (R Z5404 u90 90) u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1650,(R (R Z6837 u52 52) u68 68),Z1650,Z1650⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7732 u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4206 u100 100)⟩,⟨⟨(R u1 Z828 1),(R Z5570 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1926,Z7046,Z1926,Z1926⟩,Z3102,(R Z4493 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5023 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),(R Z5864 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2248,Z7273,Z2248,Z2248⟩,Z3570⟩,⟨⟨(R u7 Z336 7),Z5301,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,(R Z6766 u68 68),Z1379,Z1379⟩,⟨Z2605,(R Z7523 u28 28),Z2605,Z2605⟩,Z3828⟩,⟨⟨Z652,Z5437,Z652,Z652⟩,⟨(R u65 Z1701 65),(R Z6859 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2836 63),(R Z7759 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u20 Z878 20),(R Z5604 u117 117),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1954,Z7084,Z1954,Z1954⟩,(R u126 Z3201 126),(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5199 u90 90) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),Z6705,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2362 62),(R (R Z7401 u28 28) u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3617⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1461,(R (R Z6786 u68 68) u80 80),Z1461,Z1461⟩,⟨Z2643,(R Z7586 u52 52),Z2643,Z2643⟩,Z3873⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5475 u107 107),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1770,(R (R Z6879 u52 52) u68 68),Z1770,Z1770⟩,⟨(R u57 Z2939 57),Z7808,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4371 u93 93)⟩,⟨⟨(R Z966 u84 84),(R Z5657 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z7153,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3333,(R Z4921 u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z5226 u93 93) u107 107),Z267,Z267⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6732 u68 68),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2477 u64 64),(R (R Z7449 u28 28) u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3672⟩,⟨⟨(R u12 Z496 12),(R (R Z5361 u90 90) u100 100),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1584,(R Z6811 u68 68),Z1584,Z1584⟩,⟨(R (R Z2713 u100 100) u120 120),Z7639,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z4054⟩,⟨⟨(R u71 Z748 71),(R (R Z5525 u93 93) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,Z6975,Z1827,Z1827⟩,⟨(R u57 Z3021 57),(R Z7851 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4424 u100 100)⟩,⟨⟨Z1046,(R (R Z5703 u100 100) u117 117),Z1046,Z1046⟩,⟨Z2041,(R Z7197 u80 80),Z2041,Z2041⟩,Z3434,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4989,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,(R Z5805 u107 107),Z1115,Z1115⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7250 u28 28),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3522⟩,⟨⟨(R u71 Z322 71),Z5261,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R Z6753 u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2560,Z7494,Z2560,Z2560⟩,Z3786⟩,⟨⟨(R u12 Z564 12),(R (R Z5413 u90 90) u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1656 u80 80),(R (R Z6843 u28 28) u68 68),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u62 Z2792 62),(R Z7741 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4226⟩,⟨⟨(R u65 Z847 65),(R (R Z5582 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1935,(R Z7051 u52 52),Z1935,Z1935⟩,Z3107,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5037,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R Z6013 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2252 12),Z7283,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3579⟩,⟨⟨(R u7 Z341 7),(R (R Z5315 u90 90) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1390,(R Z6771 u68 68),Z1390,Z1390⟩,⟨(R Z2611 u122 122),(R (R Z7529 u28 28) u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3833⟩,⟨⟨Z661,(R Z5443 u100 100),Z661,Z661⟩,⟨Z1724,(R Z6863 u68 68),Z1724,Z1724⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7763 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4291 u90 90)⟩,⟨⟨Z909,(R Z5620 u107 107),Z909,Z909⟩,⟨Z1963,Z7102,Z1963,Z1963⟩,(R u63 Z3231 63),Z4655⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5206 u90 90),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u20 Z1193 20),(R (R Z6716 u68 68) u80 80),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u63 Z2407 63),(R (R Z7413 u28 28) u80 80),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3635⟩,⟨⟨(R u65 Z421 65),(R (R Z5343 u90 90) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z6791 u52 52) u68 68) u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2647,(R (R Z7595 u28 28) u52 52),Z2647,Z2647⟩,Z3877⟩,⟨⟨Z705,(R Z5490 u117 117),Z705,Z705⟩,⟨Z1791,(R Z6891 u28 28),Z1791,Z1791⟩,⟨(R u57 Z2947 57),Z7823,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4379 u93 93)⟩,⟨⟨(R u20 Z971 20),(R (R Z5673 u100 100) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2007 71),(R Z7165 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3341,Z4930⟩⟩,⟨⟨⟨Z271,(R Z5233 u93 93),Z271,Z271⟩,⟨(R u57 Z1242 57),(R Z6736 u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2486,(R Z7457 u80 80),Z2486,Z2486⟩,Z3696⟩,⟨⟨(R u12 Z503 12),(R Z5368 u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z6816 u52 52) u68 68),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z7693 u28 28),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u12 Z764 12),(R (R Z5530 u93 93) u100 100),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1836,(R Z6982 u28 28),Z1836,Z1836⟩,(R u63 (R u57 Z3031 57) 63),(R Z4435 u107 107)⟩,⟨⟨Z1076,(R Z5723 u107 107),Z1076,Z1076⟩,⟨(R u56 Z2049 56),Z7202,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3451,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4996 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1121,Z5838,Z1121,Z1121⟩,⟨Z2204,(R (R Z7255 u28 28) u52 52),Z2204,Z2204⟩,Z3531⟩,⟨⟨(R u71 Z327 71),Z5266,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1370,(R Z6757 u68 68),Z1370,Z1370⟩,⟨Z2585,(R Z7502 u28 28),Z2585,Z2585⟩,Z3803⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5422 u93 93) u107 107),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u1 Z1666 1),(R (R Z6847 u28 28) u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7747 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R Z4258 u90 90) u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5592 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1942,Z7063,Z1942,Z1942⟩,Z3117,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5045,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),Z6445,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u12 Z2262 12),(R Z7288 u52 52),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3594⟩,⟨⟨(R u71 Z363 71),(R Z5321 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,(R Z6775 u68 68),Z1427,Z1427⟩,⟨Z2629,(R Z7550 u52 52),Z2629,Z2629⟩,Z3859⟩,⟨⟨Z670,(R Z5449 u100 100),Z670,Z670⟩,⟨(R u106 Z1746 106),(R (R Z6867 u52 52) u68 68),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u56 Z2894 56),(R (R Z7768 u28 28) u52 52),(R u56 Z2894 56),(R u56 Z2894 56)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R Z915 u90 90),Z5633,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1972 u110 110),(R Z7126 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u126 Z3302 126),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5211,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z6721 u28 28) u68 68),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2454,(R Z7437 u80 80),Z2454,Z2454⟩,Z3654⟩,⟨⟨Z440,(R (R Z5348 u90 90) u117 117),Z440,Z440⟩,⟨Z1553,(R (R Z6796 u28 28) u68 68),Z1553,Z1553⟩,⟨Z2659,Z7614,Z2659,Z2659⟩,Z3881⟩,⟨⟨(R u7 Z714 7),(R (R Z5512 u93 93) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6920,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2962 121),(R Z7828 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4397 u93 93)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5678 u100 100) u107 107),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u71 Z2016 71),Z7181,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3380,(R (R Z4940 u90 90) u100 100)⟩⟩,⟨⟨⟨Z292,Z5240,Z292,Z292⟩,⟨(R u121 Z1276 121),(R Z6740 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7465 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3758⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5384 u90 90) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1614,(R Z6822 u68 68),Z1614,Z1614⟩,⟨(R Z2743 u61 61),Z7713,(R Z2743 u61 61),(R Z2743 u61 61)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u12 Z775 12),(R (R Z5538 u93 93) u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1871,(R Z6997 u28 28),Z1871,Z1871⟩,(R u121 Z3046 121),(R Z4455 u117 117)⟩,⟨⟨Z1088,Z5736,Z1088,Z1088⟩,⟨(R (R Z2077 u100 100) u120 120),Z7211,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3469,(R (R Z4967 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5005,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1126,Z5845,Z1126,Z1126⟩,⟨Z2212,Z7267,Z2212,Z2212⟩,Z3564⟩,⟨⟨(R u71 Z331 71),(R Z5283 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,(R Z6761 u68 68),Z1375,Z1375⟩,⟨Z2592,Z7518,Z2592,Z2592⟩,Z3809⟩,⟨⟨Z626,(R Z5429 u93 93),Z626,Z626⟩,⟨(R u65 Z1689 65),(R (R Z6854 u52 52) u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2828 56),(R (R Z7752 u28 28) u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u20 Z866 20),(R Z5599 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1949,(R Z7078 u80 80),Z1949,Z1949⟩,(R Z3121 u122 122),(R Z4594 u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z5194 u90 90) u93 93),Z88,Z88⟩,⟨(R u71 Z1167 71),Z6673,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z7379,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3613⟩,⟨⟨Z387,(R (R (R Z5328 u90 90) u93 93) u100 100),Z387,Z387⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z6782 u68 68) u80 80),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2635 u52 52),(R Z7578 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3863⟩,⟨⟨Z683,Z5458,Z683,Z683⟩,⟨(R u106 Z1758 106),(R Z6874 u68 68),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7798,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,Z4317⟩,⟨⟨Z943,Z5645,Z943,Z943⟩,⟨(R u7 Z1981 7),(R (R Z7135 u28 28) u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3319,Z4703⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5218 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1229 u84 84),(R Z6726 u68 68),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2463,(R (R Z7445 u28 28) u80 80),Z2463,Z2463⟩,Z3665⟩,⟨⟨(R u106 Z473 106),(R (R Z5356 u90 90) u100 100),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u63 Z1566 63),(R (R Z6804 u52 52) u68 68),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2663,Z7627,Z2663,Z2663⟩,Z3885⟩,⟨⟨(R u7 Z725 7),(R (R Z5517 u93 93) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,Z6953,Z1820,Z1820⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7844 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z1023,(R Z5691 u100 100),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R Z7191 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3388,(R Z4946 u90 90)⟩⟩,⟨⟨⟨Z296,(R Z5247 u100 100),Z296,Z296⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6744 u68 68),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2509 57),(R Z7471 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3762⟩,⟨⟨(R u12 Z548 12),(R Z5397 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1633,(R Z6831 u68 68),Z1633,Z1633⟩,⟨(R u62 Z2777 62),Z7723,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u1 Z814 1),(R (R Z5557 u93 93) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u109 Z1908 109),(R Z7038 u80 80),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4479 u100 100) u107 107)⟩,⟨⟨(R Z1101 u30 30),Z5745,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7223,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3501,(R Z4974 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4985,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1110,(R Z5800 u107 107),Z1110,Z1110⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z7245,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,Z3512⟩,⟨⟨(R u71 Z319 71),(R (R Z5254 u100 100) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R Z6750 u68 68),Z1358,Z1358⟩,⟨(R u121 Z2542 121),(R (R Z7484 u52 52) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3780⟩,⟨⟨(R u12 Z557 12),(R Z5406 u90 90),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1653 u80 80),(R (R Z6839 u28 28) u68 68),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7736 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4208 u100 100)⟩,⟨⟨(R u65 Z840 65),(R (R Z5573 u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z7048,Z1928,Z1928⟩,Z3104,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5024 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R Z5957 u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z2249 12),Z7274,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3572⟩,⟨⟨(R u7 Z337 7),Z5305,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1386,(R Z6768 u68 68),Z1386,Z1386⟩,⟨(R Z2607 u122 122),(R Z7524 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3829⟩,⟨⟨Z653,Z5438,Z653,Z653⟩,⟨(R u65 Z1704 65),(R Z6860 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7760 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R u20 Z879 20),Z5606,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1956,Z7090,Z1956,Z1956⟩,(R u126 Z3203 126),(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5201 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),(R Z6713 u68 68),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 Z2364 62),(R Z7407 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3618⟩,⟨⟨(R u1 Z402 1),(R (R Z5338 u90 90) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6788 u68 68) u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2644,(R Z7590 u28 28),Z2644,Z2644⟩,Z3874⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5476 u107 107),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1773,(R Z6880 u68 68),Z1773,Z1773⟩,⟨(R u57 Z2941 57),(R Z7810 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R Z967 u84 84),(R Z5658 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),Z7154,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3335,(R Z4925 u100 100)⟩⟩,⟨⟨⟨Z268,(R Z5228 u93 93),Z268,Z268⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z6733 u68 68) u80 80),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2479 u64 64),(R (R Z7450 u28 28) u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3675⟩,⟨⟨(R u12 Z497 12),(R (R Z5364 u90 90) u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1585,(R Z6813 u68 68),Z1585,Z1585⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7688 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z4056⟩,⟨⟨(R u71 Z749 71),(R (R Z5526 u93 93) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,Z6976,Z1829,Z1829⟩,⟨(R u57 Z3022 57),(R Z7852 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4426⟩,⟨⟨(R Z1072 u117 117),(R Z5718 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u56 Z2042 56),(R Z7198 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3437,(R Z4954 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4991 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,(R (R Z5807 u107 107) u117 117),Z1116,Z1116⟩,⟨Z2194,(R Z7252 u28 28),Z2194,Z2194⟩,Z3527⟩,⟨⟨(R u71 Z324 71),Z5262,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R (R Z6754 u28 28) u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2581 u52 52),Z7496,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3787⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5418 u93 93),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1657 u80 80),(R (R Z6844 u28 28) u68 68),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u126 Z2815 126),(R Z7743 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4227⟩,⟨⟨(R u65 Z849 65),(R Z5587 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1936,Z7057,Z1936,Z1936⟩,Z3114,(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5038 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),(R (R Z6021 u52 52) u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,Z7284,Z2259,Z2259⟩,Z3589⟩,⟨⟨(R u7 Z342 7),(R Z5316 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,(R Z6772 u68 68),Z1391,Z1391⟩,⟨(R Z2612 u122 122),(R Z7544 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3835⟩,⟨⟨Z663,(R (R Z5445 u100 100) u107 107),Z663,Z663⟩,⟨(R Z1734 u42 42),(R Z6864 u68 68),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7764 u28 28) u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4295 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5621 u107 107) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1966,Z7103,Z1966,Z1966⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z5208 u93 93),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z6717 u68 68),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u109 Z2429 109),(R Z7419 u80 80),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3645⟩,⟨⟨(R u65 Z424 65),(R Z5345 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),(R Z6793 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2648,Z7605,Z2648,Z2648⟩,Z3878⟩,⟨⟨(R u7 Z707 7),(R Z5504 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1803,Z6903,Z1803,Z1803⟩,⟨(R (R u57 Z2948 57) u61 61),Z7824,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4380 u93 93)⟩,⟨⟨(R u20 Z973 20),(R (R Z5674 u100 100) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2010 71),(R Z7168 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3372,Z4931⟩⟩,⟨⟨⟨Z288,(R Z5235 u100 100),Z288,Z288⟩,⟨(R u57 Z1244 57),(R Z6737 u68 68),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2488,(R (R Z7459 u52 52) u80 80),Z2488,Z2488⟩,Z3716⟩,⟨⟨Z519,(R (R Z5369 u90 90) u117 117),Z519,Z519⟩,⟨(R Z1604 u127 127),(R Z6818 u68 68),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2735,(R (R Z7695 u28 28) u52 52),Z2735,Z2735⟩,Z4071⟩,⟨⟨(R u12 Z770 12),(R Z5535 u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1839 u52 52),Z6986,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u57 Z3032 57),(R Z4436 u107 107)⟩,⟨⟨Z1077,Z5732,Z1077,Z1077⟩,⟨Z2052,Z7203,Z2052,Z2052⟩,Z3455,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4997 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1123,(R Z5839 u117 117),Z1123,Z1123⟩,⟨Z2207,(R Z7256 u28 28),Z2207,Z2207⟩,Z3533⟩,⟨⟨(R u71 Z328 71),(R Z5278 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,(R Z6758 u68 68),Z1372,Z1372⟩,⟨(R Z2586 u52 52),Z7508,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3805⟩,⟨⟨Z599,(R Z5424 u93 93),Z599,Z599⟩,⟨(R u1 Z1672 1),(R Z6849 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,(R Z7749 u28 28),Z2825,Z2825⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5593 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1946,(R (R Z7072 u28 28) u80 80),Z1946,Z1946⟩,(R Z3118 u122 122),Z4545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5049,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),Z6529,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2280 106),(R Z7290 u52 52),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3596⟩,⟨⟨(R u71 Z364 71),(R (R Z5323 u90 90) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z6777 u52 52) u68 68),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2632,Z7557,Z2632,Z2632⟩,Z3860⟩,⟨⟨(R Z673 u30 30),(R (R Z5450 u100 100) u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u106 Z1755 106),(R Z6868 u68 68),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7777,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5634 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1974 u110 110),(R Z7130 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 Z3303 126),Z4686⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5213 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 Z1202 56),(R Z6723 u68 68),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2456,(R Z7440 u80 80),Z2456,Z2456⟩,Z3656⟩,⟨⟨(R u12 Z443 12),(R Z5350 u90 90),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1554,(R Z6798 u68 68),Z1554,Z1554⟩,⟨Z2660,(R Z7616 u52 52),Z2660,Z2660⟩,Z3882⟩,⟨⟨(R u7 Z716 7),(R Z5514 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6922 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7830 u52 52),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,(R Z4399 u93 93)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5687 u100 100),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z7184,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3382,(R Z4941 u90 90)⟩⟩,⟨⟨⟨Z293,Z5241,Z293,Z293⟩,⟨(R u121 Z1277 121),(R Z6741 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z7466 u52 52) u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3759⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5385 u90 90) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6826 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2744 u61 61),Z7714,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4094⟩,⟨⟨(R u12 Z776 12),(R Z5540 u93 93),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1893 u45 45),(R (R Z6999 u28 28) u52 52),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z3048 121),(R Z4470 u100 100)⟩,⟨⟨(R Z1097 u30 30),(R Z5739 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2078 u100 100),(R Z7213 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3470,(R Z4968 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5007,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,(R Z5848 u117 117),Z1127,Z1127⟩,⟨Z2214,Z7268,Z2214,Z2214⟩,Z3566⟩,⟨⟨(R u71 Z332 71),Z5292,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,(R (R Z6762 u52 52) u68 68),Z1376,Z1376⟩,⟨Z2598,(R Z7520 u52 52),Z2598,Z2598⟩,Z3823⟩,⟨⟨(R u109 Z629 109),(R Z5431 u100 100),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u65 Z1692 65),(R Z6856 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7753 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R (R Z4267 u90 90) u100 100)⟩,⟨⟨Z873,Z5601,Z873,Z873⟩,⟨Z1950,(R Z7079 u80 80),Z1950,Z1950⟩,(R Z3123 u122 122),(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5195 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),Z6677,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z7388,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3614⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z6783 u28 28) u68 68) u80 80),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2638 u52 52),Z7581,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3864⟩,⟨⟨Z684,(R Z5460 u117 117),Z684,Z684⟩,⟨(R Z1761 u100 100),(R Z6875 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7799,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,Z4319⟩,⟨⟨Z958,(R Z5648 u117 117),Z958,Z958⟩,⟨(R u7 Z1984 7),(R Z7143 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3321,Z4704⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5222 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6728 u68 68),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2469,(R (R Z7446 u28 28) u80 80),Z2469,Z2469⟩,Z3666⟩,⟨⟨(R u106 Z484 106),(R (R Z5357 u90 90) u100 100),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u63 Z1568 63),(R Z6807 u68 68),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2664,(R Z7628 u52 52),Z2664,Z2664⟩,Z3886⟩,⟨⟨(R u71 Z742 71),(R Z5519 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z6954,Z1822,Z1822⟩,⟨Z3018,Z7845,Z3018,Z3018⟩,(R Z4414 u93 93)⟩,⟨⟨Z1025,(R (R Z5694 u100 100) u117 117),Z1025,Z1025⟩,⟨(R u71 Z2023 71),(R (R Z7192 u28 28) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3390,(R Z4947 u90 90)⟩⟩,⟨⟨⟨Z297,(R (R Z5249 u100 100) u107 107),Z297,Z297⟩,⟨(R Z1312 u28 28),(R Z6745 u68 68),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2512 57),(R (R Z7472 u52 52) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨(R u12 Z550 12),(R Z5398 u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1634,(R Z6832 u68 68),Z1634,Z1634⟩,⟨(R u62 Z2780 62),(R Z7725 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4199 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5566 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1920 u117 117),Z7040,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4480 u100 100) u107 107)⟩,⟨⟨(R Z1102 u30 30),(R Z5748 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7225 u52 52),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3505,(R (R Z4975 u93 93) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25764 ok25764)
