import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s35519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94565113888779) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 7379517379178834346028) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1103492968776024076) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 6493992585651732906004) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731907717) (lf 1117002668079775816) (lf 9731907717) (lf 9731907717)) (node (lf 24741897609229) (lf 900819986804178998) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 134702523875376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2007269) (lf 7453223280784909303834) (lf 2007269) (lf 2007269))) (node (node (lf 1712273) (lf 8412490002516081475612) (lf 1712273) (lf 1712273)) (node (lf 12282388643) (lf 9371846814931498893376) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 8191029983444245594120) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 936849888703545382) (lf 3293449) (lf 3293449))) (node (node (lf 10537361555) (lf 94565113888808) (lf 10537361555) (lf 10537361555)) (node (lf 864795044787617948) (lf 9150621005030519259220) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 69825498701911) (lf 6272568601973985820684) (lf 69825498701911) (lf 69825498701911)) (node (lf 3342703) (lf 999913478834339920) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597573) (lf 1116992772475125814) (lf 1597573) (lf 1597573)) (node (lf 6778298373) (lf 900814489246040108) (lf 6778298373) (lf 6778298373)) (node (lf 1026930679425286276) (lf 1103500665894404116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 60480320782378) (lf 882806691967041556) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 80999653353768227677749252) (lf 123154362794070) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 1116992771199778870) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 134706147819630) (lf 6376005711) (lf 6376005711)) (node (lf 17114783975) (lf 7305793443383040573466) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 8265006121918684200988) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 8486529200181396406336) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 7453250292487068925960) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277079) (lf 8781623047872106397734) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186381) (lf 1008908577555300392) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405495) (lf 1144040757645852758) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510329936) (lf 7305649320498383061004) (lf 6510329936) (lf 6510329936)) (node (lf 954848892238331932) (lf 7969903274725300846660) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1409392645) (lf 1035930178205564986) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 94565114232876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 1103490770692259866) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718415) (lf 6493992586751244533782) (lf 17114718415) (lf 17114718415))) (node (node (lf 647199) (lf 1144037459110920203) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 7822284280641524072506) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1103500669920936016) (lf 16040714439) (lf 16040714439)) (node (lf 1941725) (lf 7231916400593078714404) (lf 1941725) (lf 1941725))) (node (node (lf 10256777031044682629126) (lf 954848890023739420) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651826838) (lf 1035937872303800392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601495457864) (lf 7674701293364533772296) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3195179) (lf 909828291610361904) (lf 3195179) (lf 3195179))) (node (node (lf 1302679) (lf 1008916274136809512) (lf 1302679) (lf 1302679)) (node (lf 9371810785588751548574) (lf 1117018059967381604) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7181459491) (lf 7231889365801174908940) (lf 7181459491) (lf 7181459491)) (lf 102258474024971))) (node (node (node (lf 73735) (lf 1116998268757737483) (lf 73735) (lf 73735)) (node (lf 26391030824968) (lf 9372062976718496792620) (lf 26391030824968) (lf 26391030824968)) (node (lf 110514274869385) (lf 1103475378334548006) (lf 110514274869385) (lf 110514274869385)) (node (lf 811091) (lf 999900282413105174) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 139647305891946) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 1144016568389910586) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839167571) (lf 6493920521460625080328) (lf 5839167571) (lf 5839167571)) (node (lf 140204243140798) (lf 7969876235535350530084) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1220745) (lf 9150611967044938924060) (lf 1220745) (lf 1220745)) (node (lf 103916399583387) (lf 1008922871206690900) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967005339) (lf 5534689831825006821388) (lf 14967005339) (lf 14967005339)) (node (lf 3162443) (lf 909831590682116158) (lf 3162443) (lf 3162443))) (node (node (lf 1581213) (lf 7114244136) (lf 1581213) (lf 1581213)) (node (lf 12953559225) (lf 1103490769484300296) (lf 12953559225) (lf 12953559225)) (node (lf 1892455) (lf 7231979437793722482700) (lf 1892455) (lf 1892455)) (lf 136348502523944)))) (node (node (node (node (lf 548869) (lf 837769590141796363) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 8486322023603420708908) (lf 15235080355) (lf 15235080355)) (node (lf 6778560579) (lf 1103512759985618956) (lf 6778560579) (lf 6778560579)) (node (lf 1892581) (lf 7969732111551181389844) (lf 1892581) (lf 1892581))) (node (node (lf 106507) (lf 116554004594699) (lf 106507) (lf 106507)) (node (lf 26391299260428) (lf 900819988146356278) (lf 26391299260428) (lf 26391299260428)) (node (lf 113263322349706) (lf 1103492971191943216) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147495) (lf 7453232287984164061210) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 9371720694350722990108) (lf 1812111379) (lf 1812111379)) (node (lf 837769598262853778) (lf 8486457142587358347328) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311307415701) (lf 828752500516749320) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293453) (lf 7231979452087373643814) (lf 3293453) (lf 3293453))) (node (node (lf 6862900449933387776138) (lf 864791188308672552) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244511) (lf 9372062998708729348180) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913288357382309134366) (lf 8781325796003048243212) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 9060024331) (lf 1071978769453793374) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1204363) (lf 864793387331960843) (lf 1204363) (lf 1204363)) (node (lf 94569074278532) (lf 900814490588217388) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630279) (lf 1103478675795738646) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 7453367392674450538516) (lf 15906676909) (lf 15906676909))) (node (node (lf 702640716170477700) (lf 9329000534) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709976289488486540) (lf 9150593966940080570422) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 1103490773510832196) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 828753601907441700) (lf 2039929) (lf 2039929))) (node (node (lf 5704425477) (lf 9150449837458353291292) (lf 5704425477) (lf 5704425477)) (node (lf 101717107859607) (lf 9150620994035402981440) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 7969786148149640167432) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195163) (lf 7969786166841337839658) (lf 3195163) (lf 3195163))) (node (node (lf 14832345229) (lf 1144016568389681192) (lf 14832345229) (lf 14832345229)) (node (lf 140200686117047) (lf 8486529217773582450784) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025179345) (lf 8191093036038052151308) (lf 123710025179345) (lf 123710025179345)) (node (lf 1008892084880637963) (lf 7969930297422576746566) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 9463472261) (lf 1116994971498381370) (lf 9463472261) (lf 9463472261)) (node (lf 127005338427555) (lf 8486511174787770613804) (lf 127005338427555) (lf 127005338427555)) (node (lf 40136939708425) (lf 1103473179177041956) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958125) (lf 6494001593950499291158) (lf 1958125) (lf 1958125))) (node (node (lf 1302673) (lf 1117018059967332359) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 9150449853951027707962) (lf 12819243183) (lf 12819243183)) (node (lf 6510223439) (lf 1103512765085892696) (lf 6510223439) (lf 6510223439)) (node (lf 2089087) (lf 7969786163542802956324) (lf 2089087) (lf 2089087))) (node (node (lf 10671546515) (lf 1026906483659030556) (lf 10671546515) (lf 10671546515)) (node (lf 16711622839) (lf 8412724213885960978504) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 7305793433487435923464) (lf 14564368585) (lf 14564368585)) (node (lf 3178801) (lf 7231979457584931782704) (lf 3178801) (lf 3178801))) (node (node (lf 12819095707) (lf 1117002666804314152) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 1144040757645885542) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 828759097855049740) (lf 15504007331) (lf 15504007331)) (lf 116557292929064))) (node (node (node (lf 1122439) (lf 954873081494143048) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 8412553067204515938358) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270279) (lf 1103489671985922086) (lf 14564270279) (lf 14564270279)) (node (lf 2023669) (lf 7453367393773962166294) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 837755296490520604) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 8486529196882861523002) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 7674512142180183867400) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 7969930278730879074340) (lf 3195139) (lf 3195139))) (node (node (lf 14563844233) (lf 9371981903129110954012) (lf 14563844233) (lf 14563844233)) (node (lf 102816351084699) (lf 1117009263874195540) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060556353690) (lf 6272559594774731063308) (lf 122060556353690) (lf 122060556353690)) (node (lf 3178833) (lf 891820490707484740) (lf 3178833) (lf 3178833))) (node (node (lf 15101075613) (lf 1035951066443415592) (lf 15101075613) (lf 15101075613)) (node (lf 1597507) (lf 1103503963624030216) (lf 1597507) (lf 1597507)) (node (lf 531485236082262086) (lf 7305793435686459179020) (lf 531485236082262086) (lf 531485236082262086)) (lf 819749699509993516)))) (node (node (node (node (lf 286739) (lf 954863185889493046) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 7822257251347178405932) (lf 1351717) (lf 1351717)) (node (lf 6778691653) (lf 1103473178103300116) (lf 6778691653) (lf 6778691653)) (node (lf 16711999689) (lf 7231871355800711905300) (lf 16711999689) (lf 16711999689))) (node (node (lf 1155211) (lf 1035944471588290644) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 8412670160794827784246) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436383245) (lf 1103512762401538096) (lf 5436383245) (lf 5436383245)) (node (lf 8523800663) (lf 7231889373497756303386) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 8412535038512355262492) (lf 12013707411) (lf 12013707411)) (node (lf 294932) (lf 1008911876090413120) (lf 294932) (lf 294932)) (node (lf 9002984002601856041108) (lf 8191093033839028895752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 7674728331454972461094) (lf 3260687) (lf 3260687))) (node (node (lf 1946370060) (lf 1008906378532012072) (lf 1946370060) (lf 1946370060)) (node (lf 69823350956087) (lf 1117015860944044118) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862815) (lf 7305604284502109274124) (lf 140202833862815) (lf 140202833862815)) (node (lf 85770966990876) (lf 8781532989073698357310) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 1597587) (lf 954865384912748602) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 8412670155297269645356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 1103492969447112726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438291535) (lf 7969885233938512265236) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 139275) (lf 139646433148939) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 9150611981338590085174) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 1103512763743715396) (lf 14027448523) (lf 14027448523)) (node (lf 991320) (lf 7969741127546529169444) (lf 991320) (lf 991320))) (node (node (lf 14295474325) (lf 8265042150715703230492) (lf 14295474325) (lf 14295474325)) (node (lf 100617327796375) (lf 954873077937373256) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 891813890416492552) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195173) (lf 1071957877793341482) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 1008911876090232872) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 1035951066711900256) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305041) (lf 828753600296828940) (lf 15101305041) (lf 15101305041)) (node (lf 1116978478555529244) (lf 8781623065464292442182) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 10000375941) (lf 954868679756480519) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652230) (lf 8486529189186280128556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852101) (lf 1103486373316771876) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941713) (lf 8191102048734865047574) (lf 1941713) (lf 1941713))) (node (node (lf 1433739) (lf 126450951569419) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 9150485882748046737466) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502259728) (lf 6124949611188743929864) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826907979838) (lf 909828290805055524) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 10134659209) (lf 1144000075715493916) (lf 10134659209) (lf 10134659209)) (node (lf 34638576050203) (lf 8486529204579442917448) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 7969885227341442498568) (lf 16711885001) (lf 16711885001)) (node (lf 3309887) (lf 7969876242132420296752) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 1026937269984591912) (lf 14966841503) (lf 14966841503)) (node (lf 4362584112) (lf 1103463281693196296) (lf 4362584112) (lf 4362584112)) (node (lf 55531914428452) (lf 855785093665898508) (lf 55531914428452) (lf 55531914428452)) (lf 123154362794024))) (node (node (node (lf 1122313) (lf 1008916277022687304) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 7822284278442500816950) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 1103500667102363686) (lf 14027399365) (lf 14027399365)) (node (lf 2023651) (lf 8191246163922941165590) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 85767678656540) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 9371981919621785370682) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 6051207670890045292552) (lf 1744981) (lf 1744981)) (node (lf 3285391) (lf 828759099599880230) (lf 3285391) (lf 3285391))) (node (node (lf 1777849) (lf 819749693805658152) (lf 1777849) (lf 1777849)) (node (lf 846779546229620890) (lf 1008922871877861460) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843421) (lf 7231790286609372577804) (lf 1843421) (lf 1843421)) (node (lf 3277145) (lf 999906881764573252) (lf 3277145) (lf 3277145))) (node (node (lf 15101075601) (lf 125351439925288) (lf 15101075601) (lf 15101075601)) (node (lf 13356277955) (lf 1103466580496564236) (lf 13356277955) (lf 13356277955)) (node (lf 15504007335) (lf 8781541968785162420236) (lf 15504007335) (lf 15504007335)) (lf 900814492802809900)))) (node (node (node (node (lf 1106053) (lf 1026920779659116598) (lf 1106053) (lf 1106053)) (node (lf 3020234789) (lf 864785692227010604) (lf 3020234789) (lf 3020234789)) (node (lf 125908377215173) (lf 1103489670777962516) (lf 125908377215173) (lf 125908377215173)) (node (lf 136354878750920) (lf 7969741118750436147220) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1155085) (lf 1117009265149542484) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 9371900852629469298742) (lf 97318390243469) (lf 97318390243469)) (node (lf 5369266188) (lf 134703731900490) (lf 5369266188) (lf 5369266188)) (node (lf 7986667575) (lf 891813891624452122) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 9371765730346996776988) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 1144019866924793920) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775721031) (lf 7969741112153366380552) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 8191246172719034187814) (lf 3195157) (lf 3195157))) (node (node (lf 10537361549) (lf 1116992771199516712) (lf 10537361549) (lf 10537361549)) (node (lf 34638576148511) (lf 1117018059967332438) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 6272631652368769122316) (lf 1843297) (lf 1843297)) (node (lf 900805696441352220) (lf 8191327250706466537534) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 872488965) (lf 1008908580172857402) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 9371900847131911159852) (lf 56628540153895) (lf 56628540153895)) (node (lf 927851487757353094) (lf 1103512760656707606) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503584176538181550126) (lf 8191327227616722354196) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 385035) (lf 123154631311456) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 9371981917422762115126) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1103512763877933126) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 7453250307880231714852) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1237015) (lf 954848888681562140) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 954873079279550536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 999900281473581064) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 8781623050071129653290) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 1116998268757737512) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833775) (lf 1144037459111002208) (lf 140200551833775) (lf 140200551833775)) (node (lf 6913040483) (lf 8191102043237306908684) (lf 6913040483) (lf 6913040483)) (lf 94567328481320))) (node (node (node (lf 13221666949) (lf 1008911876090232843) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 9150620983040286703660) (lf 26940786663433) (lf 26940786663433)) (node (lf 396360752573235268) (lf 1103496268921569316) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 130857723101360) (lf 855785094336987158) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1695879) (lf 1144040758250029158) (lf 1695879) (lf 1695879)) (node (lf 8781505959783715651750) (lf 9371900854828492554298) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027399313) (lf 7010393326728413020168) (lf 14027399313) (lf 14027399313)) (node (lf 140204310257855) (lf 1071957877390688292) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1777815) (lf 9150593952646429409308) (lf 1777815) (lf 1777815)) (node (lf 32438948806682) (lf 9150620998433449492552) (lf 32438948806682) (lf 32438948806682)) (node (lf 14967087259) (lf 8191291192222633558024) (lf 14967087259) (lf 14967087259)) (node (lf 3227975) (lf 8191291214212866113584) (lf 3227975) (lf 3227975))) (node (node (lf 1581215) (lf 1144030862041055272) (lf 1581215) (lf 1581215)) (node (lf 106115691389105) (lf 1103473177297993736) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 936849886958714892) (lf 15906676933) (lf 15906676933)) (lf 125353654517800))) (node (node (node (lf 9740205138888510980100) (lf 1035937874786959432) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837765199679471754) (lf 864791191127326774) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13490495625) (lf 134702523826218) (lf 13490495625) (lf 13490495625)) (node (lf 1859763) (lf 8781650060673777647638) (lf 1859763) (lf 1859763))) (node (node (lf 1187977) (lf 1116978477548240924) (lf 1187977) (lf 1187977)) (node (lf 483379) (lf 900825484362317888) (lf 483379) (lf 483379)) (node (lf 48384216547396) (lf 7231799291609604079624) (lf 48384216547396) (lf 48384216547396)) (node (lf 3178761) (lf 855785095410728998) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 94563771711528) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 1026937270387376212) (lf 12685107357) (lf 12685107357)) (node (lf 15101304989) (lf 7969660049559096819724) (lf 15101304989) (lf 15101304989)) (node (lf 3162479) (lf 999907981276201030) (lf 3162479) (lf 3162479))) (node (node (lf 2885984291) (lf 1144040757645852712) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 1103478675124649996) (lf 13624729795) (lf 13624729795)) (node (lf 16577781927) (lf 7305586274501646270484) (lf 16577781927) (lf 16577781927)) (lf 1008900883859898412))))) (node (node (node (node (node (lf 90117) (lf 1116987273641295883) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 7822239236948668891180) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 1103496267310956556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 828752501322055700) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13490004101) (lf 1144024265575612488) (lf 13490004101) (lf 13490004101)) (node (lf 26941055082509) (lf 8265042165009354391606) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1103486374122078256) (lf 1663051) (lf 1663051)) (node (lf 2007253) (lf 6272640667264605274138) (lf 2007253) (lf 2007253))) (node (node (lf 14027202705) (lf 8486276978811053899804) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 954868679890862144) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785989) (lf 6272586614173472079880) (lf 121510330785989) (lf 121510330785989)) (node (lf 3326217) (lf 972878685722574886) (lf 3326217) (lf 3326217))) (node (node (lf 12550643867) (lf 1116987273641295912) (lf 12550643867) (lf 12550643867)) (node (lf 1564735) (lf 9371981933915436531796) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 7231799293808627335180) (lf 53332690001951) (lf 53332690001951)) (node (lf 3252619) (lf 1071971072872398928) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 1144014369970962486) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 8265042159511796252716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 1103466581167652886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 58830449360938) (lf 891813891221798932) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 95118293082253) (lf 123154631229526) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 1144014369366655030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 1103492972131467326) (lf 7449747535) (lf 7449747535)) (node (lf 17114783927) (lf 7969885237237047148570) (lf 17114783927) (lf 17114783927))) (node (node (lf 1946329107) (lf 8412580074508629049372) (lf 1946329107) (lf 1946329107)) (node (lf 105015777091751) (lf 1026926275271098432) (lf 105015777091751) (lf 105015777091751)) (node (lf 4353854988144777773126) (lf 828759097586614280) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3293463) (lf 828759099868315690) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230797) (lf 1026922976333217832) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405487) (lf 136347495776342) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332622901328) (lf 7453223273088327909388) (lf 53332622901328) (lf 53332622901328)) (node (lf 85770967367708) (lf 7969930296323065118788) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 2483200005) (lf 102261695397899) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 1116987273641639980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1103492969715548186) (lf 1646665) (lf 1646665)) (node (lf 17114718383) (lf 828752501456273430) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723245044590002182) (lf 1035953267681312868) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 864793388808405050) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1103503968455868496) (lf 16040845519) (lf 16040845519)) (node (lf 1941693) (lf 7305703376888051138596) (lf 1941693) (lf 1941693))) (node (node (lf 10256777044238822162438) (lf 9150539909450900865052) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 109958277021768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900407449987498056) (lf 7969849198544423469064) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260715) (lf 936849889374634032) (lf 3260715) (lf 3260715))) (node (node (lf 1564831) (lf 1026930672914726952) (lf 1564831) (lf 1564831)) (node (lf 9371810785588751483038) (lf 1144039658134257764) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789635) (lf 7305676342096147333132) (lf 15369789635) (lf 15369789635)) (lf 102263909990440))) (node (node (node (lf 188423) (lf 1144019867529101376) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 7379535399074901999670) (lf 1400875) (lf 1400875)) (node (lf 119311039013063) (lf 1103478676869480486) (lf 119311039013063) (lf 119311039013063)) (node (lf 811059) (lf 7305766419586253045782) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 1144050653854679160) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 8412724206189379584058) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933443) (lf 828743704423596040) (lf 5704933443) (lf 5704933443)) (node (lf 140203706269886) (lf 7674737337554715590692) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1515669) (lf 9371972895929856196636) (lf 1515669) (lf 1515669)) (node (lf 105015911276715) (lf 1026937269984608340) (lf 105015911276715) (lf 105015911276715)) (node (lf 14966939803) (lf 5682263784414951669772) (lf 14966939803) (lf 14966939803)) (node (lf 3195211) (lf 936853188446388286) (lf 3195211) (lf 3195211))) (node (node (lf 1843357) (lf 136347495612456) (lf 1843357) (lf 1843357)) (node (lf 12953559217) (lf 1103492968507588616) (lf 12953559217) (lf 12953559217)) (node (lf 56631493189671) (lf 7305766414088694906892) (lf 56631493189671) (lf 56631493189671)) (lf 136347495235595)))) (node (node (node (node (lf 155659) (lf 837769595577647158) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 819749697295401004) (lf 12013887651) (lf 12013887651)) (node (lf 5704851525) (lf 1103464382010146836) (lf 5704851525) (lf 5704851525)) (node (lf 16711999717) (lf 8781388850795878055956) (lf 16711999717) (lf 16711999717))) (node (node (lf 221195) (lf 116557561380948) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 9150485880549023481910) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436432453) (lf 1103496269726875696) (lf 5436432453) (lf 5436432453)) (node (lf 8121147479) (lf 6494019610548032061466) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 7822239228152575868956) (lf 1812127763) (lf 1812127763)) (node (lf 409636) (lf 954868681233039424) (lf 409636) (lf 409636)) (node (lf 121510330671253) (lf 7305649318299359805448) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 7674701309857208188966) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 900819985864507432) (lf 1286173) (lf 1286173)) (node (lf 69823350956091) (lf 1026943867054456918) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321423) (lf 6051225687487578062860) (lf 15101321423) (lf 15101321423)) (node (lf 100064618266635) (lf 7305793463174249873470) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1335435) (lf 900822189115768890) (lf 1335435) (lf 1335435)) (node (lf 125355869642914) (lf 9150485875051465343020) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630687899719) (lf 134702523662358) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 7674728321559367811092) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 136348502523990) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 9371954895824997842998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 1103492972534120516) (lf 6375989319) (lf 6375989319)) (node (lf 8121139288) (lf 7231871364596804927524) (lf 8121139288) (lf 8121139288))) (node (node (lf 10182981046450943836164) (lf 9371810766343270563868) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 9371981922920320254016) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 8191147077034557440008) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 882806693443436586) (lf 3244315) (lf 3244315))) (node (node (lf 103914386137229) (lf 900825483422728232) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200686117039) (lf 1026943867457142880) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321433) (lf 8781388846397831544844) (lf 15101321433) (lf 15101321433)) (node (lf 1008892087766876188) (lf 8191291226307494019142) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 10000343173) (lf 1144016568389681163) (lf 10000343173) (lf 10000343173)) (node (lf 819750800901554310) (lf 1008900881645305900) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 1103475378200330276) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958097) (lf 828753600967917590) (lf 1958097) (lf 1958097))) (node (node (lf 1433745) (lf 1117018060974129252) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 8265042167208377647162) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 1103512765488545886) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438225983) (lf 855785095276511268) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12282159251) (lf 1035913683047989276) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 8486511190180933402696) (lf 16711688377) (lf 16711688377)) (node (lf 16711885013) (lf 7674728314962298044424) (lf 16711885013) (lf 16711885013)) (node (lf 3211569) (lf 7305766433879904206896) (lf 3211569) (lf 3211569))) (node (node (lf 14966579355) (lf 1144024264971190312) (lf 14966579355) (lf 14966579355)) (node (lf 4362584112) (lf 9372063008604333998182) (lf 4362584112) (lf 4362584112)) (node (lf 1035953273856082082) (lf 7305703363693911605260) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 116553870016523))) (node (node (node (lf 1237127) (lf 109960223178824) (lf 1237127) (lf 1237127)) (node (lf 96218878664867) (lf 8486340043499488362550) (lf 96218878664867) (lf 96218878664867)) (node (lf 119310502125705) (lf 1103490771497566246) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007267) (lf 7674728322658879438870) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 864776894657396764) (lf 3288473609) (lf 3288473609)) (node (lf 12953460911) (lf 9150611983537613340730) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 7969660047360073564168) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 8191327236412815376420) (lf 3227907) (lf 3227907))) (node (node (lf 14564139157) (lf 1116978477548781596) (lf 14564139157) (lf 14564139157)) (node (lf 855787295844221098) (lf 1144030862041071700) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122060556288154) (lf 6493920523659648335884) (lf 122060556288154) (lf 122060556288154)) (node (lf 3244369) (lf 909834889216999492) (lf 3244369) (lf 3244369))) (node (node (lf 1581201) (lf 1117015860944044072) (lf 1581201) (lf 1581201)) (node (lf 4765294659) (lf 1103512759717183496) (lf 4765294659) (lf 4765294659)) (node (lf 531485236082262054) (lf 7969876222341210996748) (lf 531485236082262054) (lf 531485236082262054)) (lf 837764092583575563)))) (node (node (node (node (lf 548883) (lf 100064618528822) (lf 548883) (lf 548883)) (node (lf 2751766563) (lf 8412553061706957799468) (lf 2751766563) (lf 2751766563)) (node (lf 117111478853827) (lf 1103475377126588436) (lf 117111478853827) (lf 117111478853827)) (node (lf 2040037) (lf 7305658332095684329492) (lf 2040037) (lf 2040037))) (node (node (lf 1269899) (lf 116557561544788) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 8486457137089800208438) (lf 95119232770189) (lf 95119232770189)) (node (lf 5369315396) (lf 134702926594110) (lf 5369315396) (lf 5369315396)) (node (lf 8523800631) (lf 7305676349792728727578) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 8486322014807327686684) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1026926274868330560) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 828753600028393480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 7969876236634862157862) (lf 3293455) (lf 3293455))) (node (node (lf 15944663597068) (lf 1026920777309929512) (lf 15944663597068) (lf 15944663597068)) (node (lf 69823350956079) (lf 1144037459110920278) (lf 69823350956079) (lf 69823350956079)) (node (lf 17114587343) (lf 7453178237092054122508) (lf 17114587343) (lf 17114587343)) (node (lf 85771235426332) (lf 7674737351848366751806) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 1597603) (lf 102263641784378) (lf 1597603) (lf 1597603)) (node (lf 125355869642884) (lf 8486457131592242069548) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217785703672605851654) (lf 1103496267982045206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291503) (lf 8191246162823429537812) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 253969) (lf 1026943869403299936) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 9371972910223507357750) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 1103496271203270726) (lf 14027448519) (lf 14027448519)) (node (lf 16712130777) (lf 6494019616045590200356) (lf 16712130777) (lf 16712130777))) (node (node (lf 14295408773) (lf 8412616103305648078876) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 8265096218100487585864) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 909828288926007304) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162407) (lf 7969849217236121141290) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 1026926274868150312) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866551) (lf 9150621011627589025888) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101272273) (lf 7010510422517748121612) (lf 15101272273) (lf 15101272273)) (node (lf 1116978477548142603) (lf 8191327260602071187536) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 11074117765) (lf 105562176667712) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1026915280154820652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1103489671851704356) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941681) (lf 828755799991205910) (lf 1941681) (lf 1941681))) (node (node (lf 1695883) (lf 1117019159478976519) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 9371846811632964010042) (lf 12819226791) (lf 12819226791)) (node (lf 14027448521) (lf 6272523563778688778248) (lf 14027448521) (lf 14027448521)) (node (lf 69826371108926) (lf 936849888569327652) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 12416376981) (lf 8412724189696705167388) (lf 12416376981) (lf 12416376981)) (node (lf 34088820293674) (lf 1026930673317609544) (lf 34088820293674) (lf 34088820293674)) (node (lf 1117015867454554312) (lf 8191246156226359771144) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3350935) (lf 7969885249331675054128) (lf 3350935) (lf 3350935))) (node (node (lf 1302685) (lf 1035944469373550632) (lf 1302685) (lf 1302685)) (node (lf 532528) (lf 1103464381204840456) (lf 532528) (lf 532528)) (node (lf 6778552356) (lf 882806691430170636) (lf 6778552356) (lf 6778552356)) (lf 125351036780551))) (node (node (node (lf 40134925950981) (lf 1026930675263766600) (lf 40134925950981) (lf 40134925950981)) (node (lf 783720904639398026) (lf 864791189785149494) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912455598217) (lf 1103503965637296166) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023635) (lf 7674755344256643710998) (lf 2023635) (lf 2023635))) (node (node (lf 1187981) (lf 1008892084880736284) (lf 1187981) (lf 1187981)) (node (lf 864788446912544912) (lf 1116994970223198266) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972369429) (lf 6124994647185017716744) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293443) (lf 7231916401692590342182) (lf 3293443) (lf 3293443))) (node (node (lf 14564139145) (lf 864785690750451752) (lf 14564139145) (lf 14564139145)) (node (lf 855786745484361882) (lf 9150593983432754987092) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810645) (lf 7305577262904345001996) (lf 1810645) (lf 1810645)) (node (lf 3244383) (lf 1071964475802632260) (lf 3244383) (lf 3244383))) (node (node (lf 1008911880251736208) (lf 1117018059967332392) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13624713411) (lf 1103472078054785036) (lf 13624713411) (lf 13624713411)) (node (lf 16040911047) (lf 7969930265536739541004) (lf 16040911047) (lf 16040911047)) (lf 954857688331354156)))) (node (node (node (node (lf 1138821) (lf 100064887128118) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 8412580083304722071596) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182341) (lf 1103490770289606676) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 6494019607249497178132) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 24740957921293) (lf 1144030862645379156) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511117) (lf 1008906378532274230) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 134704134553680) (lf 1695823) (lf 1695823)) (node (lf 17114800375) (lf 909828290133966874) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013756563) (lf 837755299711893532) (lf 12013756563) (lf 12013756563)) (node (lf 531458844581576742) (lf 8412724209487914467392) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 52232775720983) (lf 8191102041038283653128) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162391) (lf 7969930279830390702118) (lf 3162391) (lf 3162391))) (node (node (lf 12684861595) (lf 1144014369366392872) (lf 12684861595) (lf 12684861595)) (node (lf 69823216705591) (lf 1144039658134208598) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 6493992581253686394892) (lf 53332690018385) (lf 53332690018385)) (node (lf 900805692213133323) (lf 7674737355146901635140) (lf 900805692213133323) (lf 900805692213133323)))) (node (node (node (lf 1409359877) (lf 1026922976333217803) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137507) (lf 1008900880974135340) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486430125394151096454) (lf 1103472078994309146) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718439) (lf 6272586621870053474326) (lf 17114718439) (lf 17114718439))) (node (node (lf 647179) (lf 1117015861950873696) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 1116992771199942710) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1103496271471706186) (lf 14966972619) (lf 14966972619)) (node (lf 2007277) (lf 7969759141945038684196) (lf 2007277) (lf 2007277))) (node (node (lf 47832446984211) (lf 8265096193911231774748) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 9150539933640156676168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 1071957875511640072) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309863) (lf 855785096081817648) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 1144019866924613672) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833759) (lf 9372063005305799114848) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181475939) (lf 8781397853597086302220) (lf 7181475939) (lf 7181475939)) (lf 100064618266664))) (node (node (node (lf 13221798021) (lf 1035933476472012864) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 9371981911925203976236) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 1103500666968145956) (lf 114912455614661) (lf 114912455614661)) (node (lf 974947) (lf 891813891356016662) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 136347495776263) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 1008908577555529786) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 5534689829625983565832) (lf 15101206673) (lf 15101206673)) (node (lf 140203773386943) (lf 7231979450987862016036) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416376969) (lf 9371954881531346681884) (lf 12416376969) (lf 12416376969)) (node (lf 105016045559979) (lf 9371981927318366765128) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832787659) (lf 8781587002582412951560) (lf 14832787659) (lf 14832787659)) (node (lf 3260743) (lf 8191327243009885143088) (lf 3260743) (lf 3260743))) (node (node (lf 1843359) (lf 123151745466408) (lf 1843359) (lf 1843359)) (node (lf 12953575609) (lf 1103478674856214536) (lf 12953575609) (lf 12953575609)) (node (lf 15906676901) (lf 972878683977744396) (lf 15906676901) (lf 15906676901)) (lf 126452897726504))) (node (node (node (lf 79791760605864921497911300) (lf 109960223342664) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 9150449851752004452406) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 1103489672254357546) (lf 14564335817) (lf 14564335817)) (node (lf 1728691) (lf 6272631660065350516762) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 1144000075715117084) (lf 11879456905) (lf 11879456905)) (node (lf 417811) (lf 8265042170506912530496) (lf 417811) (lf 417811)) (node (lf 48384216547348) (lf 7305586267904576503816) (lf 48384216547348) (lf 48384216547348)) (node (lf 3211529) (lf 882806693175001126) (lf 3211529) (lf 3211529))) (node (node (lf 10404098780955983101962) (lf 1008900880973791272) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559213) (lf 9150611997831264501844) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 8191020978444014092300) (lf 14832803997) (lf 14832803997)) (node (lf 3244399) (lf 1071965575314260038) (lf 3244399) (lf 3244399))) (node (node (lf 2886000675) (lf 136347495776296) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 134702523580428) (lf 14161600707) (lf 14161600707)) (node (lf 15503777959) (lf 7969669061156398088212) (lf 15503777959) (lf 15503777959)) (lf 1026915279751708679))))) (node (node (node (node (node (lf 155653) (lf 1116987274916986924) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 819749695953223724) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1103500665357533196) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 7305649324896429572116) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 900799099506311300) (lf 1144024264971190283) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26391299309604) (lf 8412616117599299239990) (lf 26391299309604) (lf 26391299309604)) (node (lf 12175328513094792527882) (lf 1103489672657010736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023543) (lf 828753601236353050) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 774704904928591900) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 8265096213702441074752) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 6272631650169745866760) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 999900283486847014) (lf 3195149) (lf 3195149))) (node (node (lf 12550660251) (lf 1144008871808172072) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244535) (lf 1117009263874359380) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701855) (lf 7453160222693544607756) (lf 69825498701855) (lf 69825498701855)) (node (lf 3187075) (lf 999917876880851032) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 1144014369366392843) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 8412616112101741101100) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 1103472078725873686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941733) (lf 936849887495585812) (lf 1941733) (lf 1941733))) (node (node (lf 95118293049477) (lf 125353386082390) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 8412724203990356328502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 1103500668712976446) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 7969930273233320935450) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704425491) (lf 8486367050803601473564) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091735) (lf 9150611986836148224064) (lf 105015777091735) (lf 105015777091735)) (node (lf 4353827965996922093590) (lf 7305703361494888349704) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3326231) (lf 7305703380186586021930) (lf 3326231) (lf 3326231))) (node (node (lf 10537312397) (lf 102261695397928) (lf 10537312397) (lf 10537312397)) (node (lf 106115691405471) (lf 139646433312854) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510280784) (lf 7674584201973245181964) (lf 6510280784) (lf 6510280784)) (node (lf 85767678558219) (lf 8191327254005001420868) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 4630683653) (lf 1116994971229945914) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952419553286) (lf 1144008871808516140) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453701) (lf 1103496268250480666) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452463) (lf 7969732112650693017622) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187979) (lf 1035953265466703883) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 8412580091001303466042) (lf 11879702699) (lf 11879702699)) (node (lf 8781650092566125297862) (lf 1103512764549021776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1810621) (lf 7453277329477995986980) (lf 1810621) (lf 1810621))) (node (node (lf 10256777044239291965446) (lf 9371900838335818137628) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 1117002666804428872) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930389) (lf 8191210127429340741640) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309867) (lf 972878686393663536) (lf 3309867) (lf 3309867))) (node (node (lf 1826975) (lf 1035937872303685672) (lf 1826975) (lf 1826975)) (node (lf 9371810785588483047582) (lf 9372063007504822370404) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789603) (lf 7453250294686092181516) (lf 15369789603) (lf 15369789603)) (lf 109960223064104))) (node (node (node (lf 319495) (lf 1144019866924613643) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 7822257256844736544822) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399367) (lf 134702523793446) (lf 14027399367) (lf 14027399367)) (node (lf 679987) (lf 8191210135125922136086) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 774704900767809564) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 8486511182484352008250) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704933395) (lf 7231790284410349322248) (lf 5704933395) (lf 5704933395)) (node (lf 3162371) (lf 7969885242734605287460) (lf 3162371) (lf 3162371))) (node (node (lf 1777813) (lf 1035913683316555804) (lf 1777813) (lf 1777813)) (node (lf 105015911276699) (lf 1035944469373567060) (lf 105015911276699) (lf 105015911276699)) (node (lf 14161633435) (lf 6051198665889813790732) (lf 14161633435) (lf 14161633435)) (node (lf 3293515) (lf 972881985465417790) (lf 3293515) (lf 3293515))) (node (node (lf 12953297041) (lf 139646433148968) (lf 12953297041) (lf 12953297041)) (node (lf 12953526449) (lf 1103496267042521096) (lf 12953526449) (lf 12953526449)) (node (lf 65428391780423) (lf 7453340366678639755276) (lf 65428391780423) (lf 65428391780423)) (lf 136348770959400)))) (node (node (node (node (lf 286731) (lf 864791188308672523) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 9150404810258172526636) (lf 15235113123) (lf 15235113123)) (node (lf 6778593349) (lf 1103466581033435156) (lf 6778593349) (lf 6778593349)) (node (lf 2040039) (lf 6494001592850987663380) (lf 2040039) (lf 2040039))) (node (node (lf 352267) (lf 1008922873824018516) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 9371846809433940754486) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436432397) (lf 1103500667773452336) (lf 5436432397) (lf 5436432397)) (node (lf 8121147447) (lf 828755800259641370) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 819740899860201500) (lf 10134659219) (lf 10134659219)) (node (lf 409620) (lf 9150539929242110165056) (lf 409620) (lf 409620)) (node (lf 9003002018649834406084) (lf 7453223270889304653832) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 8191210143922015158310) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 954863182198259752) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211759) (lf 1035951066443415638) (lf 35738356211759) (lf 35738356211759)) (node (lf 17114603743) (lf 6125012663782550487052) (lf 17114603743) (lf 17114603743)) (node (lf 102263909990407) (lf 7674728344649111994430) (lf 102263909990407) (lf 102263909990407)))) (node (node (node (lf 1597579) (lf 954865384644313146) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 954857684774584364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687883331) (lf 1103489670912180246) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438324327) (lf 8191237155624174780436) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 774704907479523466) (lf 136348770959446) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488437388) (lf 8486529194683838267446) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 1103496271069052996) (lf 7449731143) (lf 7449731143)) (node (lf 991350) (lf 7305658340891777351716) (lf 991350) (lf 991350))) (node (node (lf 10537312403) (lf 7822320292945868685340) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841255) (lf 1116998268758081600) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 855785093397463048) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 909828291207708714) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 954868679756480552) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200686117023) (lf 9150612004428334268512) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321425) (lf 6272640659568023879692) (lf 15101321425) (lf 15101321425)) (node (lf 1035913683047514123) (lf 8781587036667273412678) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 11074084997) (lf 900825487650652224) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 9150593961442522431532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 1103478676735262756) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958065) (lf 7674593214670058078230) (lf 1958065) (lf 1958065))) (node (node (lf 1695889) (lf 1117018059967332363) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 8412616119798322495546) (lf 11745452199) (lf 11745452199)) (node (lf 6510223433) (lf 5460866824533992112136) (lf 6510223433) (lf 6510223433)) (node (lf 69826908110942) (lf 882806693040783396) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 819742003734659206) (lf 85769021210652) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 1008916274808094792) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272265) (lf 7969876220142187741192) (lf 15101272265) (lf 15101272265)) (node (lf 3244337) (lf 8191210149419573297200) (lf 3244337) (lf 3244337))) (node (node (lf 12819095703) (lf 116554004594728) (lf 12819095703) (lf 12819095703)) (node (lf 532542) (lf 1144050653250650218) (lf 532542) (lf 532542)) (node (lf 6778798148) (lf 7453277316283856453644) (lf 6778798148) (lf 6778798148)) (lf 9060401192))) (node (node (node (lf 1368199) (lf 109960491614280) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 9150422830154240180278) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512009) (lf 1103492970520854566) (lf 13490512009) (lf 13490512009)) (node (lf 2007251) (lf 7969876227838769135638) (lf 2007251) (lf 2007251))) (node (node (lf 5435957257) (lf 900805692213231644) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 9371972912422530613306) (lf 12953460909) (lf 12953460909)) (node (lf 1728707) (lf 8191020976244990836744) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 8781623046772594769956) (lf 3252619) (lf 3252619))) (node (node (lf 1515657) (lf 1144000075715657756) (lf 1515657) (lf 1515657)) (node (lf 855787295844221082) (lf 8412724220483030745172) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 120960373571738) (lf 828743704692031500) (lf 120960373571738) (lf 120960373571738)) (node (lf 3342673) (lf 936856486981271620) (lf 3342673) (lf 3342673))) (node (node (lf 1843345) (lf 1144037459110920232) (lf 1843345) (lf 1843345)) (node (lf 5033730115) (lf 1103463281961631756) (lf 5033730115) (lf 5033730115)) (node (lf 531481387455791142) (lf 7969885229540465754124) (lf 531481387455791142) (lf 531481387455791142)) (lf 837764098019508268)))) (node (node (node (node (lf 548899) (lf 100064886964278) (lf 548899) (lf 548899)) (node (lf 3020202019) (lf 9150422824656682041388) (lf 3020202019) (lf 3020202019)) (node (lf 125907571876035) (lf 134702523645972) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876169) (lf 7453232284685629177876) (lf 1876169) (lf 1876169))) (node (node (lf 1400971) (lf 1117009264881107028) (lf 1400971) (lf 1400971)) (node (lf 130303739125901) (lf 954863183674900534) (lf 130303739125901) (lf 130303739125901)) (node (lf 5369315340) (lf 134703329247300) (lf 5369315340) (lf 5369315340)) (node (lf 7986798679) (lf 7453250302382673575962) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 819740901202378780) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 105560230510656) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834291348) (lf 7305658325498614562824) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326223) (lf 7674737338654227218470) (lf 3326223) (lf 3326223))) (node (node (lf 1946320908) (lf 1035927976698888232) (lf 1946320908) (lf 1946320908)) (node (lf 69823350956063) (lf 1035953265466703958) (lf 69823350956063) (lf 69823350956063)) (node (lf 17114587295) (lf 8781343810401557757964) (lf 17114587295) (lf 17114587295)) (node (lf 819740903416971292) (lf 7969885257028256448574) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 7158066364012550996100) (lf 102260353220619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 954857686116761644) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 1103500666028621846) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503516619794991923246) (lf 7674755343157132083220) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647185) (lf 1035951068658057312) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 1035927976967716918) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 1103500669249847366) (lf 14966989007) (lf 14966989007)) (node (lf 16712130745) (lf 828755800930730020) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525670533) (lf 8486403079600620503068) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 8412670170690432434248) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 936849886690279432) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211559) (lf 8191210146121038413866) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 1035933474257109032) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866543) (lf 9371981940512506298464) (lf 140200551866543) (lf 140200551866543)) (node (lf 1013431976714764496) (lf 7305658327697637818380) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1116978478823964700) (lf 8781623070961850581072) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 13221601413) (lf 105558888153099) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 9150611975841031946284) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 1103490771363348516) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906513073) (lf 7969786155846221561878) (lf 15906513073) (lf 15906513073))) (node (node (lf 1302663) (lf 1117019160485757030) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 954865382698156090) (lf 16040452263) (lf 16040452263)) (node (lf 15101206735) (lf 6493884492663606050824) (lf 15101206735) (lf 15101206735)) (node (lf 140204310388959) (lf 972878685588357156) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1237129) (lf 8486511165991677591580) (lf 1237129) (lf 1237129)) (node (lf 34088820293658) (lf 9150611991234194735176) (lf 34088820293658) (lf 34088820293658)) (node (lf 14967087315) (lf 8781541966586139164680) (lf 14967087315) (lf 14967087315)) (node (lf 3162439) (lf 8191246178216592326704) (lf 3162439) (lf 3162439))) (node (node (lf 12953313437) (lf 116555346772008) (lf 12953313437) (lf 12953313437)) (node (lf 106115691421873) (lf 1103466580228128776) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789637) (lf 891813890684928012) (lf 15369789637) (lf 15369789637)) (lf 125353386082344))) (node (node (node (lf 40134926016521) (lf 1026930675532202056) (lf 40134926016521) (lf 40134926016521)) (node (lf 837765199746654346) (lf 8412580088802280210486) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14564270277) (lf 1103512761730449446) (lf 14564270277) (lf 14564270277)) (node (lf 2023603) (lf 7969930271034297679894) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1026906483658653724) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 9372062984415078187066) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 6493929528659879837704) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163))) (node (node (lf 972878684649324680) (lf 900814488306286632) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953559227) (lf 9371954912317672259668) (lf 12953559227) (lf 12953559227)) (node (lf 1810589) (lf 7453151215494289850380) (lf 1810589) (lf 1810589)) (node (lf 3318163) (lf 936857586492899398) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 1144039658134208552) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1103473177566429196) (lf 14161584323) (lf 14161584323)) (node (lf 16040911015) (lf 8781650055176219508748) (lf 16040911015) (lf 16040911015)) (lf 94563771711499)))) (node (node (node (node (lf 1204357) (lf 1116992772206690358) (lf 1204357) (lf 1204357)) (node (lf 6778331173) (lf 9150449846254446313516) (lf 6778331173) (lf 6778331173)) (node (lf 1026937276696404162) (lf 1103492969312894996) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 60480320979018) (lf 7305703368091958116372) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1946263557) (lf 1144030862041055243) (lf 1946263557) (lf 1946263557)) (node (lf 130304007577741) (lf 1026920777310191670) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 134704671424600) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 936849887898239002) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 9150422815860589019164) (lf 14161240211) (lf 14161240211)) (node (lf 531454995955236886) (lf 1008911876761583680) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 48934106488855) (lf 6494019600652427411464) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 8191291208715307974694) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 864793387331960872) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216672799) (lf 126450951569494) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332622901328) (lf 828752500785184780) (lf 53332622901328) (lf 53332622901328)) (node (lf 900805696709787676) (lf 7969885260326791331908) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 2483101701) (lf 1026922978950807610) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 1026915279752052780) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035937878814244998) (lf 134702523695130) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911055) (lf 6125057705276382412822) (lf 16040911055) (lf 16040911055))) (node (node (lf 385031) (lf 1117015862219309152) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 9372062982216054931510) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1103500669518282826) (lf 16040714443) (lf 16040714443)) (node (lf 2007261) (lf 828759099465662500) (lf 2007261) (lf 2007261))) (node (node (lf 47832447049751) (lf 8412670146501176623132) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 1008916274136924232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438565960) (lf 7231979435594699227144) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326247) (lf 882806693846089776) (lf 3326247) (lf 3326247))) (node (node (lf 6375858207) (lf 954873077803057192) (lf 6375858207) (lf 6375858207)) (node (lf 7084410014100092207262) (lf 9150621013826612281444) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181492323) (lf 828755799320117260) (lf 7181492323) (lf 7181492323)) (lf 100059182333963))) (node (node (node (lf 7231862348606289805445) (lf 105562176831552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26391030841380) (lf 1116987273641803820) (lf 26391030841380) (lf 26391030841380)) (node (lf 119310502125765) (lf 1103503965503078436) (lf 119310502125765) (lf 119310502125765)) (node (lf 974931) (lf 936849887629803542) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 136347495776267) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 1026922976333447226) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322158224) (lf 6051198663690790535176) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140204243271902) (lf 7305793448880598712356) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14563860617) (lf 8486529180390187106332) (lf 14563860617) (lf 14563860617)) (node (lf 105016045559963) (lf 1117002666804592712) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832722075) (lf 8191327221019652587528) (lf 14832722075) (lf 14832722075)) (node (lf 3293511) (lf 882809992917844030) (lf 3293511) (lf 3293511))) (node (node (lf 15101075615) (lf 125351037157416) (lf 15101075615) (lf 15101075615)) (node (lf 12953575601) (lf 134702523547656) (lf 12953575601) (lf 12953575601)) (node (lf 15369543845) (lf 999900281742016524) (lf 15369543845) (lf 15369543845)) (lf 126453166161960))) (node (node (node (lf 9740205152082650513412) (lf 109960491778120) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055131685) (lf 9371810780636921724982) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399305) (lf 1103500667370799146) (lf 14027399305) (lf 14027399305)) (node (lf 1108019663920054450) (lf 6493992588950267789338) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14026940553) (lf 7822194192156302082076) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 8412616123096857378880) (lf 3959873587) (lf 3959873587)) (node (lf 46734747664404) (lf 7674521149379438624776) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227913) (lf 891813892429758502) (lf 3227913) (lf 3227913))) (node (node (lf 10404224882845061103626) (lf 1026915279751708712) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953559197) (lf 9371972926716181774420) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 8781316788803793485836) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 936859785516154954) (lf 3285391) (lf 3285391))) (node (node (lf 11208532131) (lf 139646433312808) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 1103489670241091596) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 6125057704176870785044) (lf 131407143526599) (lf 131407143526599)) (lf 1026915279751708683))))) (node (node (node (node (node (lf 286725) (lf 1144008871808172043) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 8412535047308448284716) (lf 12013854883) (lf 12013854883)) (node (lf 46734143692867) (lf 1103503963892465676) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076870067985174806694) (lf 7674584206371291693076) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 116557292945492) (lf 1138699) (lf 1138699)) (node (lf 24741830492172) (lf 8486403093894271664182) (lf 24741830492172) (lf 24741830492172)) (node (lf 13893198019) (lf 1103490772168654896) (lf 13893198019) (lf 13893198019)) (node (lf 8523817079) (lf 7231871359099246788634) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 9150359765465805717532) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8412670166292385923136) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237829) (lf 6493992579054663139336) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244301) (lf 1071957877524906022) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 837769590141796392) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244527) (lf 1144030862041235540) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393488019486) (lf 7674521151578461880332) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3219847) (lf 1071975470918910040) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 1144014370239397942) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 8486403088396713525292) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276696404100) (lf 1103473178237517846) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1941677) (lf 7305793440084505690132) (lf 1941677) (lf 1941677))) (node (node (lf 6346382602072256233604) (lf 126452897726550) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 1008906379203444790) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 1103512763341062206) (lf 6375989323) (lf 6375989323)) (node (lf 1144050661371723958) (lf 6272640672762163413028) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 5704491029) (lf 864776897476165660) (lf 5704491029) (lf 5704491029)) (node (lf 135802505339063) (lf 9371972915721065496640) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 7453277314084833198088) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 7453277332776530870314) (lf 3162395) (lf 3162395))) (node (node (lf 12684861581) (lf 1116994970222805032) (lf 12684861581) (lf 12684861581)) (node (lf 140200686117051) (lf 1144050653250650198) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101321437) (lf 7969732107153134878732) (lf 15101321437) (lf 15101321437)) (node (lf 85771235803164) (lf 8781623064364780814404) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 4630814725) (lf 1116994970222805003) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 8412724198492798189612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 1103500666297057306) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144045712428351662) (lf 8191093041535610290198) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1187975) (lf 125351439925259) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 8486367067296275890234) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1103503968992739416) (lf 1712209) (lf 1712209)) (node (lf 134156258083004) (lf 7674638258362913259556) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 84023517546408279781031942) (lf 1008892084881113116) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 1144024264971305032) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272277) (lf 8781505937789120135176) (lf 15101272277) (lf 15101272277)) (node (lf 3326251) (lf 1071957878195994672) (lf 3326251) (lf 3326251))) (node (node (lf 10671579287) (lf 109958276907048) (lf 10671579287) (lf 10671579287)) (node (lf 9371806279240076607646) (lf 1117019159479009382) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15504007363) (lf 7969759128750899150860) (lf 15504007363) (lf 15504007363)) (lf 109960491499560))) (node (node (node (lf 581639) (lf 954873081225707592) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 837769592020877366) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614601) (lf 1103486373450989606) (lf 114912455614601) (lf 114912455614601)) (node (lf 64877763379250) (lf 7305793441184017317910) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 3288473613) (lf 819740897712603164) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 9150593969139103825978) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1745107) (lf 7305577260705321746440) (lf 1745107) (lf 1745107)) (node (lf 3187075) (lf 8191246171619522560036) (lf 3187075) (lf 3187075))) (node (node (lf 12416360585) (lf 9150620974244193681436) (lf 12416360585) (lf 12416360585)) (node (lf 105015911211163) (lf 116555346788436) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060556353738) (lf 6124985642184786214924) (lf 122060556353738) (lf 122060556353738)) (node (lf 3342667) (lf 1071961177267748926) (lf 3342667) (lf 3342667))) (node (node (lf 15100780689) (lf 1026943867054456872) (lf 15100780689) (lf 15100780689)) (node (lf 869299194305118384) (lf 1103500665089097736) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61029808136231) (lf 8781505939988143390732) (lf 61029808136231) (lf 61029808136231)) (lf 139647037456424)))) (node (node (node (node (lf 548875) (lf 900819990092513334) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 9371765739143089799212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 1103472078591655956) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892553) (lf 828753600833699860) (lf 1892553) (lf 1892553))) (node (node (lf 614411) (lf 1008922874092453972) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 954863182332723254) (lf 97318390292621) (lf 97318390292621)) (node (lf 5033730061) (lf 1103503966308384816) (lf 5033730061) (lf 5033730061)) (node (lf 8523800679) (lf 7010528444612839030810) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 8264961085922410414108) (lf 10403094675) (lf 10403094675)) (node (lf 3355738132) (lf 9371900858127027437632) (lf 3355738132) (lf 3355738132)) (node (lf 9003002018649834406036) (lf 7969732104954111623176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 7305793449980110340134) (lf 3244303) (lf 3244303))) (node (node (lf 1946370068) (lf 100061329932328) (lf 1946370068) (lf 1946370068)) (node (lf 35738356211743) (lf 123152416637014) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202833862863) (lf 6272586616372495335436) (lf 140202833862863) (lf 140202833862863)) (node (lf 9060401163) (lf 7969876249829001691198) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1335443) (lf 954865381221548043) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 8265096202707324796972) (lf 125355399856260) (lf 125355399856260)) (node (lf 56630687948871) (lf 1103490770423824406) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324271) (lf 7674737328758622568468) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 774704907278172292) (lf 139647037456470) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1433647) (lf 1026920777712959542) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1103500669115629636) (lf 7449862223) (lf 7449862223)) (node (lf 8121139288) (lf 7674593222366639472676) (lf 8121139288) (lf 8121139288))) (node (node (lf 14295408787) (lf 900805693153017884) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 9372062987713613070400) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348809) (lf 882806691161735176) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293467) (lf 999900283755282474) (lf 3293467) (lf 3293467))) (node (node (lf 8117414155484147122316) (lf 105558888153128) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911309487) (lf 9371972933313251541088) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305049) (lf 6494001588452941152268) (lf 15101305049) (lf 15101305049)) (node (lf 85769020735499) (lf 8191327255104513048646) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 13221568645) (lf 900825487919087680) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 9371954890327439704108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 134702523777060) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040730801) (lf 7969741119849947774998) (lf 16040730801) (lf 16040730801))) (node (node (lf 1302667) (lf 1117018061242564708) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 8486403096093294919738) (lf 12819226795) (lf 12819226795)) (node (lf 6510223377) (lf 6051162634893771505672) (lf 6510223377) (lf 6510223377)) (node (lf 69826908110910) (lf 891813892295540772) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1237141) (lf 1116978477548617756) (lf 1237141) (lf 1237141)) (node (lf 1531963) (lf 9150593976835685220424) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 7674737322161552801800) (lf 16711950553) (lf 16711950553)) (node (lf 3309873) (lf 7305793455477668479024) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 1008922871206674472) (lf 14966579351) (lf 14966579351)) (node (lf 4362584112) (lf 1103458883646619656) (lf 4362584112) (lf 4362584112)) (node (lf 6778798116) (lf 7969786150348663422988) (lf 6778798116) (lf 6778798116)) (lf 5771689995))) (node (node (node (lf 1630343) (lf 1008916276754251848) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 7379562420672666271798) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311039013061) (lf 1103496269055787046) (lf 119311039013061) (lf 119311039013061)) (node (lf 2007219) (lf 7969885235038023893014) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 954848888546983964) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 9150620990736868098106) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 8781316786604770230280) (lf 1728659) (lf 1728659)) (node (lf 3260675) (lf 828755801064947750) (lf 3260675) (lf 3260675))) (node (node (lf 1777801) (lf 9372062967922403770396) (lf 1777801) (lf 1777801)) (node (lf 855787295844155546) (lf 8486511196778003169364) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122059885199514) (lf 7010429357724455305228) (lf 122059885199514) (lf 122059885199514)) (node (lf 3178841) (lf 972885284000301124) (lf 3178841) (lf 3178841))) (node (node (lf 1843393) (lf 1035953265466703912) (lf 1843393) (lf 1843393)) (node (lf 5033746499) (lf 1103464381473275916) (lf 5033746499) (lf 5033746499)) (node (lf 15504007367) (lf 8191246158425383026700) (lf 15504007367) (lf 15504007367)) (lf 864785690750451723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906381149601846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778298403) (lf 7822284272944942678060) (lf 6778298403) (lf 6778298403)) (node (lf 125908377182403) (lf 1103486372243030036) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040009) (lf 7674593213570546450452) (lf 2040009) (lf 2040009))) (node (node (lf 1663115) (lf 1117009263874179083) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 9150539923744552026166) (lf 103915728511141) (lf 103915728511141)) (node (lf 4966613004) (lf 134703463465030) (lf 4966613004) (lf 4966613004)) (node (lf 7986798647) (lf 7674611231267590848538) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 9150404801462079504412) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1116998268757917760) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587207) (lf 7674593206973476683784) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178773) (lf 7969885243834116915238) (lf 3178773) (lf 3178773))) (node (node (lf 10537361557) (lf 100062672109608) (lf 10537361557) (lf 10537361557)) (node (lf 34638576148527) (lf 125351439925334) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144037465621381278) (lf 6125057699778824273932) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 837755296490422283) (lf 7969930293024530235454) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1089541) (lf 102263910219834) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 9150539918246993887276) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 1103503964563554326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538449985582) (lf 7969930269934786052116) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 253963) (lf 123154362876000) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 9150620988537844842550) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1103503967784779846) (lf 16040730831) (lf 16040730831)) (node (lf 16711884985) (lf 7010528450110397169700) (lf 16711884985) (lf 16711884985))) (node (node (lf 954848892909928580) (lf 9150485866255372320796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322647) (lf 8486457146985404858440) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769429) (lf 972878683709308936) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 8191327239711350259754) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 105560230330408) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866527) (lf 1117015860944126048) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859683) (lf 7453232280287582666764) (lf 1859683) (lf 1859683)) (lf 94560953106443))) (node (node (node (lf 11074183301) (lf 1008911878707740736) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 9371972904725949218860) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 1103492970386636836) (lf 48933703852041) (lf 48933703852041)) (node (lf 1712305) (lf 8191147084731138834454) (lf 1712305) (lf 1712305))) (node (node (lf 1433735) (lf 1117019160754192486) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 9150539925943575281722) (lf 16040583343) (lf 16040583343)) (node (lf 15101206729) (lf 828739306377019400) (lf 15101206729) (lf 15101206729)) (node (lf 140204310388927) (lf 999900283352629284) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1515671) (lf 1008892085552283676) (lf 1515671) (lf 1515671)) (node (lf 34088820228122) (lf 9371972920119112007752) (lf 34088820228122) (lf 34088820228122)) (node (lf 14967087307) (lf 7969930263337716285448) (lf 14967087307) (lf 14967087307)) (node (lf 3211591) (lf 7969930285327948841008) (lf 3211591) (lf 3211591))) (node (node (lf 15100797085) (lf 1117009263874179112) (lf 15100797085) (lf 15100797085)) (node (lf 12953575613) (lf 1103472077786349576) (lf 12953575613) (lf 12953575613)) (node (lf 15369789605) (lf 909828289194442764) (lf 15369789605) (lf 15369789605)) (lf 125351036780555))) (node (node (node (lf 9740061023700435124228) (lf 1035937874518523976) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837764100167843978) (lf 8486367065097252634678) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119310502109321) (lf 1103478677137915946) (lf 119310502109321) (lf 119310502109321)) (node (lf 1859795) (lf 8191327228716233981974) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 85769020833820) (lf 14026940557) (lf 14026940557)) (node (lf 450611) (lf 7822320312737077985344) (lf 450611) (lf 450611)) (node (lf 48933972254741) (lf 828744803935240200) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 7969786164642314584102) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 954857684640038952) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 8486529211176512684116) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 7674512144379207122956) (lf 15101305045) (lf 15101305045)) (node (lf 3342687) (lf 972886383511928902) (lf 3342687) (lf 3342687))) (node (node (lf 2617548835) (lf 1117019159478976552) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 1103475376589717516) (lf 15235326147) (lf 15235326147)) (node (lf 16577781959) (lf 6051207677487115059220) (lf 16577781959) (lf 16577781959)) (lf 94567328825388)))) (node (node (node (node (lf 1335429) (lf 1116992771199516683) (lf 1335429) (lf 1335429)) (node (lf 6778363941) (lf 7822320301741961707564) (lf 6778363941) (lf 6778363941)) (node (lf 954873085387358340) (lf 1103496267847827476) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 60480320978986) (lf 7969786154746709934100) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 3020136461) (lf 1144030862913814612) (lf 3020136461) (lf 3020136461)) (node (lf 103915460010125) (lf 1035927976699150390) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 134705074077790) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 7453340374375221149722) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 9371783744745506291740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 9150593972437638709312) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641372183) (lf 828755799051681800) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 8191327237512327004198) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186389) (lf 900822184887795752) (lf 103914386186389) (lf 103914386186389)) (node (lf 96111964126363120197550110) (lf 1117019159478976598) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510329944) (lf 7010501415318493364236) (lf 6510329944) (lf 6510329944)) (node (lf 954848888546885643) (lf 8191246189211708604484) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 4630585349) (lf 1035930175722176523) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 1035922479141011500) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035941177416278150) (lf 1103489671180615706) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040911023) (lf 6272631657866327261206) (lf 16040911023) (lf 16040911023))) (node (node (lf 385055) (lf 1144037459715145824) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 7379562422871689527354) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 1103512764146368586) (lf 14966972615) (lf 14966972615)) (node (lf 2007229) (lf 7010555471708161441828) (lf 2007229) (lf 2007229))) (node (node (lf 10256632915856606773254) (lf 8486457122796149047324) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 1026930672914841672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449987498068) (lf 7305766411889671651336) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3162411) (lf 891813893100847152) (lf 3162411) (lf 3162411))) (node (node (lf 1302683) (lf 109956934729768) (lf 1302683) (lf 1302683)) (node (lf 9371810785588751548590) (lf 9371981942711529554020) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7181459523) (lf 7010528436916257636364) (lf 7181459523) (lf 7181459523)) (lf 100064886702120))) (node (node (node (lf 1105927) (lf 1116998269764829248) (lf 1105927) (lf 1105927)) (node (lf 22542538801160) (lf 1144008871808679980) (lf 22542538801160) (lf 22542538801160)) (node (lf 13490512069) (lf 1103512761596231716) (lf 13490512069) (lf 13490512069)) (node (lf 974899) (lf 972878684648833046) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 136348770959466) (lf 1695919) (lf 1695919)) (node (lf 35737416605713) (lf 1116994970223034426) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728595) (lf 6124985639985762959368) (lf 1728595) (lf 1728595)) (node (lf 140204243271870) (lf 7674728330355460833316) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14564139159) (lf 1026906484061798428) (lf 14564139159) (lf 14564139159)) (node (lf 103916399648923) (lf 9372062992111659581512) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967005387) (lf 8781623031379431981064) (lf 14967005387) (lf 14967005387)) (node (lf 3342663) (lf 891817192172601406) (lf 3342663) (lf 3342663))) (node (node (lf 1286289) (lf 126450683002920) (lf 1286289) (lf 1286289)) (node (lf 106115557171377) (lf 1103489669972656136) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074083391570215076) (lf 1071957875780075532) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 9329000488))) (node (node (node (lf 9740205152083120300038) (lf 1117002667811340360) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26941055131661) (lf 7822320307239519846454) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270217) (lf 1103512761998884906) (lf 14564270217) (lf 14564270217)) (node (lf 2040053) (lf 828752501724708890) (lf 2040053) (lf 2040053))) (node (node (lf 1450129) (lf 774704903586414620) (lf 1450129) (lf 1450129)) (node (lf 12550856883) (lf 9150485886046581620800) (lf 12550856883) (lf 12550856883)) (node (lf 48384216432660) (lf 7969669054559328321544) (lf 48384216432660) (lf 48384216432660)) (node (lf 3260681) (lf 909828290939273254) (lf 3260681) (lf 3260681))) (node (node (lf 10671595675) (lf 1035922479140667432) (lf 10671595675) (lf 10671595675)) (node (lf 12684992669) (lf 1035944469642133588) (lf 12684992669) (lf 12684992669)) (node (lf 53332690001999) (lf 6124994649384040972300) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309935) (lf 972891881070067792) (lf 3309935) (lf 3309935))) (node (node (lf 11476967587) (lf 1144050653250650152) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1103490769752735756) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 6272631656766815633428) (lf 127008828350631) (lf 127008828350631)) (lf 1035922479140667399))))))
set_option maxRecDepth 524288 in
private def p35519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c28a45118d061442286c6830a19144e3418512810b01a404246b98cfe1ae20c4c093031110f6037843c887f01bc21f4fe387f23f8a7ebc04d1fad421e07e90869f7b01b47de51258b86100a846c0eb2119448e1bd82a4a243095417150bd836a019418b90bc8153024407980a8888301bc220511f8b561d0e0e285968e5b1d0c39647518eea1d4288ec6c507cd1d9e3a987668e4f1e14393511b8062109288cc093039643fa88bc10f0069445630b834ca22707f416a90f980da43e2888c1c101c1443e0198424a21b07f4117510b8296047a7e4c0951f9144261688646a20f01a402680848e2312d432c40c38e22030a882c15b0685440e2368084a203040c25980e0a1ff040c87ec4b501c143ee13d82e2a1f317d412650f781fe038287ac7550df11bd6030808f0dea4362879c7290ead435e036846521ad43c61f790cea0f341e4061505585724152877c10321d543b63ab87638f0e1d8a875c095058a0382874c2ef01c141fe061907f02813f4e7e984d0a1cf01b416380e0a1c706d404590e2a1a7018486950e5862e1cea871c10b21c30c5c84b50df8d32199a86ec34302ae0cea389c0c30e261dd43bf8638a1b3127403083ef21b1436e03090d9889a10ca387c0c30e1e1bf403d50d78bf610fa86ac5b309b9434e00480788e2b1c5406150d18c1208ba867c61b09091bb603086ec8e171c2c0615057a0ae09024c3c38b130d43362cc84d0a197018412b803d00ed422637e874ca0bf1b2c31c473b80c242243ba873b047e0044003905ea11301843808723211141e683c8244a19309ec17950c78e3e1caa832c0170186419437447458eea1d12834c09520d143160ff82a88ebf1d4c3af50c380a60a4c0ff82288e1b1c34061506786a2030c8338178a18303d4179507383fa41ca84ec057213942fe03080e5014201e437e8706a17b042c09f426786a2099a826c06d209942ee16483c2a173023413350b785ba0f4a85ac38b07951d0e3be8742887301bc25983f108711c263a287750e1142ce07a829905e51bce3a280170eea1bca858c2c704954146061905100f142be3158606a09b0b1c82650ad85fa0d52855c38b079942a638980c2a14f0be418650a58d22160436850a383920f1a850c2fd07360d5238cc7190f0e1bea84fc4b701c142760fe82288e83030c83287408e7f1e1439f509b85f20c2a84cc1fb0bce091a39bc7830e6d1bf63c186fca11b019412c908ca12f018c061907f028d425606e83c681570244055508d807601da382c7870e091d263a482e2a0fb1e1c3a05079a0fa1cda399c06521191bde481821f12b91bd63af80c30dee1c52373c7330e761b9c37a86f90eba41e23acc70f01851bb6061870b0e1e1b9c37686f90eb241e683c807aa1270fac06184330e1e42463c18758a11f1cec3ba875ca11b07ec120508b87de147c21b508980ee001409f5087809a3f72842c1010cb1420e04b908189620382378c6f101851c7e3c1871ea0ff1c7c83ec7830e1d1bc63788710a0f7030c38982e50e9f1bd43a75079801210ca38dc7850e3541de3078084a0eb01dc0619051a0a21be2839c2d300da0c8c12550718efa1cb2390c21f13e11bc63788721027d41be04880a8a0bb4174399506d836604fa835c7850e651ca63c38728a0d307fc13c47558f0a1d52833c72920cb1e1c386506387ba0f0a830c0c905e51ce6390877d0e71417e09f80770e3641763c286f8a0b71e1c38c4233812a08ca82cc6f50e75415e39d80c30dea1c4a119c2cf04e908ae115801f046541560fd823ea0a70b843a4c0c30e9241463c2870aa09f01b4169904d83fa092a825c06d05a607f412650498a4e1aaa823c06f07e210f2822c021208700cc1144fcf809e3f3a820c68f0d9d40fe52d903d8d121ab281dc6870d5940e625f85b487831a1c36743bf8782036c1df503781ba0f0a81ac63b0dbd40ce10382090cf940c63068a50a05f08e4727502d8d3640ae2a590298cfe0d2c35c50278d121aaa812c6870da1408e29886aea0430b6c1e5501f820207ca80ec6950856148a80dc69f203319fc1a486b8a02f1a7c33f83470d71405634886d0a0270e0c1e6501183fe014c116500f8d261b42806c4cd0b390c6e17b82390635402e34d86dea01303fc179500786da0dbc18282728b97172c33e42f185e20bac07050058c921b1a2e5c02f0062172a801c20d05a209ca800c37d0d8d09c616782709fff0b341394ffd8d260e4418d4ffb8a563fe627084f89fef37ac1418f50840308040ff83709feb0db41b8809503fe0b3c139429183fe0a441384ff3874e0db27f8c2e30e661e143a44fef86ee0dc27f6c37b0d8d3fae0378438800300240028001093e112c28e843102823fa63ad8fe78efa1c827f2c0d301b200d2101c201040619f27f1c06f097210e27f0c4c301c13f7e06380d503e53f76034847d01093f6e33f869b0d713f6606d81f29faf01a407d80849fab01a423c80849fa71d543c287689fa316c43634fcf80d203f423980849f9b01a4259846708753f2e259846708713f2616882749f8f08141384fc58d1a1aba7e1c4e909d600d27e0c6af0cbe0c2a7dfc2fd070a0d4a7dec205059a094a7ddc52f08b3133422c4afb9f7614c42998afa9f772be429d8b109f733ee4540853b15353ee6298853315053ede58b8b1f0a5e2bfa22cc42b08b1) (ReplayFast.packedGroup 6 0x3b4763524f83920d9c0c4524d81fe492e0e180e0a49303fc923c1c501c1491671284531c41490e260843ea4830b14139523f9e7e3d7c0e182c907ba0ef291ec5bb0ba148ee91880e101260dc291cc48d091635c291bc10101e635da0bcc1b3021605e291ac2c9077948ce16482f2a28b01148a246378c3618da918c095059e038238cc45509ee1c6403c522f820e042c6b147198e3204aa916c627015548ae2d381a903e548a637486faa0ff018c83f50c7836605e48638140a44f016c912c5dd045d488e02d8034a44307e414090b8a43f171c352867ca43b0ac40fc827d04d1071e0e381150299480625c9200a43707241b382cf077948661b38270a42f187c1c1826306d50a7614e921581ea02aa909c3a105fe0daa908c2391df1483e270852909f548362dc85cea41715dc36352098aee1432903c10f0311481616783c4a407139c286520187f210ea213c67f084d47fe31486c6a3fb087c14351fb8c4a1b1a8fcc67f23ef0dfc213c6270d8d107620e8021084d47d602d84269ffb0bdc1c883cb1ffa095418551f38ae6139c28751f189ce144a8f7c38b06ad47b629b86aaa3d714b427d51e98aea479e0c18568a3cb0bd418651e38d0e1aaa8f0c2cf0785477e27d865d0d5547762e285c30069476e2738566a3b319cc2b350e985d243a28ebc3770d8d4756321864103cd472632180e0a38f1a2c35541e783ce075c07048d18a8e16d2462c1310a1d20fe09381928f5b14b4357435986b215d43d6435991a2471c045808f011a188c8e78663118a0d64340883f23921b1a3d6d1cb0f59474e1768658a3a30be41ac51cf811e02348e251cd8db20db28e5c08b011206428e4c08b01120de40c887aca38f023c0468625118a23448e2c5bb0c45428e16783672145470e032875d212241643ac800d0481470604784a90e1546fe04880f301c146f600e8228a3770fc422e8feaa373015483751b780ae08ba8dac43321ea01ea8d9c1c5020243f28d8c0630a3e1e1c7f48146a35f1a0411751ad807e112421990f500f146ae7a88f5308aa3d3a7a8c449089e3d428d4c0fb1fab013c7ea51a783720c5c09f51a5821e06fc0cb8188a347062408e8566a343013423f8084a33f1be403d519d80aa02aa300c4b50b2d17f62fe86010cf9466e12b9054a3330a6c36351978af61b1a8cac6a30db90ff61fe83fb0cf9419e04682bb20cd464e82e8240a17b0c5c85e8739047d46460d4906e87c70f8c363518f896610ea8c6c29d0155462e28d8140a313190436e5183859203fc8c14201840208ba8c3c1c3077946160fb90cb20ba08fa8c1c3dd05e5460603581cd01c10f7e1ef86c6a2ff115c03c87030eda13428b8c3c3078a0de48b8517d85960bca888c06b2221195632a86c6a2f716e42e8517981be13728bbc1d1077945d6028906ea2df03d4029916ea2e70d440da8178a2e30bfc1b843a5874a038287fc2c903a243fa8b7c29901553f860e88fe0a2db0fac218516b821a053219bc337065e19f28b4c4bf08813f8616b8fe0a2cf12fc21f516587e212fc7f5516383c60e047e8516185f20d4a7eec0fd1fb9457e2328feaa2bb12cc7f5515b8be611028acc1411fce005a8abc1a70352454a8aac4b309b9454e32886c6835706ac36342a185420a7c36341ad81ee06b483751518db6191a8a7c3f11fd545361f8841ea29700cc21051498cfe1b1a8a3c51f028d451627b812aa27344e41de514387e21102384c709014145060128228a27f0d3c1de513d8bc2110289dc05320dd44e616b86dca26f0fac219513589661102153c04920dd0a8e15386c3054544ce1f8845f084544c60d380a6a25f1b6c16b83c4a25b0124895c0f3015544a602980f720dd449e1a783c907791c1e05087070dfa01da881c0f7015544061f88422a1e3069c871c1a90d8d0fde1fb83f50cf9436e02990da8153014c05450db854202aa867c2f7061542fe08084dca13301440d280a886730ce433a8340a11f423c219505f895e417a82bc06520ad41e603290788deb129437a46e780ce1b9a133c08d04cd422e04790cea0ef023c8784fb7857e438a57dc06721311e1e253908a8f0b022485f478395f63eda3c0c06920ed1dfe03791028efb01bc8804779893e436a03dc06100f501de030807680fb018403e407980c201e203fc06100fd05e60458178847f019411f4269811a09a20bdc08b02f505f6045817c8867019c21940a181120282218c067086110de0338436886b019c21a424380ca090a123c065048d09060328240848b0194122414780c6051a0a0c0630281050e0318142828b018c0a2413f80c604fa242c08f09091bae3c186ea8e171e1438546e58f0a1b923bbc7850ef11d863c287608ea71d4c3c047758ea61dda3b6c7530ed91dc63ba877e8e631df43b846e98f0e1ba2377c7870e61005e37780168dd71bac00b46e98dd2005a372c6e5002d0e7e1a881b505760e7a82ac06520a941b6085806320d9435e25990d6a16301b48585003812a400a7ffc0951ffd09c604a8270852302541484fcb80de3f2a057c091015d092e036824a8913025c244425380da094a127c06d049d0936036824c84a301b41284279812a09e2139c09504e509d604a82749f8f02547e34277812a09da287c6830a1d10ee037843a829b01ac0a640a78122029a056c0910159177e34085de8a2b)) (q (ReplayFast.packedGroup 6 0xc5c6a243418d6e0d0406c80d500da165c78283411122035406c85970d6e01bc7c0864b1ef2179c7c448918d6e0d0406c80d50aa2152c2cb80270032183430988771122230c211840f1ee11e660938798a01f0e4480752c788561f32962c38320154b0e14582f2a58315d436352bf80da01ac1d982ff06854af603680691a263bc412d8ea8a56f096412b8ebca56b203c957c23910ed0d0634d85270aa2152c35b8341255d1f563e6842b0f890d0695a869b0c1a184c3ea92b3004e00642118069257a0d0443b88911186103c69782571d990d060138019084608e41a092b6a57b01bc0348d3104ae3b3a1a0c5e700de01b403580690fda10ac36d834110251f560138019084601bc3e687c50f921f6c3ea842b081e3da295dc06f00d234c495cc2591e7d4ade2ce886ea56b01bc0368069004e006477e8f011a26195c3098ef108463bec95984491d52096c3e252b38032009411752b18c2608ba957c6dd0c963e02956c06d00d60ea419c52ab81b2031c26e527b8d7e49ea954c2b320ad1b9e3738240a54f19dc33d820ea54b09e413992a385fe4a861bb836ca53f0fac2238430a53b25242988952a53707dc94cc2c104814a5e7f2843aa52b130421d52938bf6497a8a8c0cd01964542948c6a30dbd4a36819824aa4ff018c0dd90a8a4fb03cc0cc80a6a4ef100433e52138572091a8c9c1190299446e0ce9206a06b03c40424e7f9cfe1cf2768c2690e8e39fe3a986349b03360431a419f833e481a735c67d1ca712f420084889c8705dc241856a9c130dd49094df7843e08643ea4dc19c0a382428e8df69b0f01b4126802b01c1360e04f819491c30dd436348b98c761a8436e48a9881e227e2dd85cc91271a8c1d486e090e310342e6486d8cbe1ab2420c1c3246113d633084f50ba120f62dc85cc904f027c24c4815803a446a408c21b05ba0a22405c39107991fe62a391f28fef015405747ed9ee634ec2248f7a8f87344c77d84491df91eb67778eff0c363c1a3c9c837010d1e362a586b8846f464c03d409b8a761aba043c79301361fb4405927d01a20314048801b0056092c3e187ad046e08e442087810c1220f4116821b1a1236740728e43012639fc04b8ed110821e3440580d1019e021c18b8ecb078e06cc364863b1b5a3b623d6c7ed012e024400d809500563bbc6d88eff04fe0a047788ea90cae08b42ee8f010f2b122c77d409b8f2a1eb43ca81e901361e4c40287b5013e1fdc13288de8fef024404a8dbc8f2b4a243ca47f38d2e16f433347bf87061e9e35090348f2b026c3ca87930f4e18543df47e9850636f23dfc7e511322014016801b0056233c212822d0822086c76647a7913222f406980c5005a006c3df88808f2b078494487950f4e1e543c98091005a006c3fb888b0c2e21b404f840b083e374a3d5c097012615d42b547a18f42361c2458d828f4312342478e6a8f2b07849448091005a006c04a8617083e1e8443887f90f56223c205809f0f2a37023d0c79310221ae429392890f421fcc27084f9081615443f847a18f26204435c9289012202543f487a11126027c1328dbc9023034c0678097012619cc34d85970add1fa62708529241e13e42a8812708161e723dfc4dd083e13342058f6c8f5b1e4c04b80930ae215b433983998a9e1ae204dc09b2512204440a82fd8d161eb204dd2890fd2026c3df8399104e223c17e926707364a3444f482783de1a343d688a28733026c45c87bf012e024c946856b11c249dc1cc47bf8fd2026c0f085710f261eac04f8091012a1efc6de481b882213e23cac2651171026e04d928903c21e5434691ed0f411e560f087948137206c04d928910210e662be9024813749f43c987e90d1a025c0488087012a024c355853111520bf413292671d1a394c6de8f2d07320e5c04d9255093a129c2d0481b8fd214dc7e2881b04ca1aac32d86850cbe1a1c30f9267104e49e631583830dbd1fa63f492890fe61a348f681ef0ff149c62b8928c8f270d2c93f8793106e1fa473ec68d0d5938fe048801b012a00ac11782aa9b7f024404a82a9054618a4939483786f6024404a82ed24f120c617b830c8f270d2c93f879310161a3494488310f5a20da6d6c4a90e2536063b890a88f7f099440d868d0ae615c471f4793a4fa0d2c93f81e103de0f6c1f280d10056092c3c987bf1cfa36023dfd2830f7d36060488095013e36b46c083171b7d39f6132881b0d1a4a2471fd2710d551e4e13d801b005608a4068824b012202543ca8793043239f471f83511b3e09fc75f528f8b76173a946c097012616342b54ea78a6e477a71fceb71c7e0c5c753528b843a08e471e5289812e024c2b99284a4ff49fc4245287824e0c3273ec091012a024c6c58e7b04fe39f2942c4e70ad949fe93f87e52507086484d5281803600ac114527f900a0dec04880950fca426c108821d055618a4467527d819e00a40a6527ba35e0aaa93cc627055149de40d839b11c149d61559273803600ac1175271912614dc45c526f859a0814126526d858e497a935c9d1081a26f2934c62d2081499e1328352a4cb082c106867ca4c719f41068370a4c3023415890a8a4bf07f4126525da2060dfc83750ed894a0fbc21b90ed0909496e03281f70dc9496607f83e505e5495e2f38434a4ab042c83f5253811e129c3854e879d12123c743525181d6) (q (ReplayFast.packedGroup 6 0x6420f8509085e01bc03480251aa246dc71c8cec885f01bc0368f17085e3c52676cee508ae3b8a265ce77088601bc0368069004e00646768e1319ce381c71784cb1c6610842ee8e391c0938ce676806f1c0e38bc037806919ce115c71884cb08863e9a703c06f19da38cc2d68e069c5b49748a94e079cee33b4034806f19ce01b470986571c2e3872676cced1cee110c71692ab1c0d385e12c87d09c0f11242268e2b1c2e3c847034e1780da385c71cc2570fa138b62218ced0892113c2268e2d0b5a16ac71b4e2d9c7238b47d3c0270032151c20f4ce999d6112c6744ced80d233b40358cdb19c639dc0b88ceb0896147467485ad114122ce20285b70baa17344594e778886036406380690b3213347d38e7709ba33a295ac75b21223f9c3ac800b028139de2cc8e76a35b08e43f0501b8d92165a73bc44301b2031c7d384dd099a04ec034901b1cee355a80dc069099a3eae0b58d349f4f46b47d3816b1f553e9e80d844f0d623e9a92ac2bf21c93e9e80d844f089246b4266813b00da009495e88d524aa3e9c95a91b78bba46da7d3cfa30c963e9a95ec06d004a18248db92b58fc24abe957825704b63c6c32b8ef6a55f3ac477482590cae3b2292ac44f08860364063806d0bce137478d501b827639dc266813b00de01b47d48f170cae3d4c12c901aa3f713747d451ad899a110c06c80c700de46b426e8e2ea35b13342218449089e4aac71591ad23f64acc70351fb80da385c12b813b203546b60368e1702761774703825720371ac43f04fb5807241d27d5c4cd088603640638fab09ba38927d5c165099a110c06c80c71f5604ec73b4fab89ba3dfa7cccf751f1311247b64f5b84b23cf27acd2b725793d5628485529e4317749594f1f8d0247ea78cc7890e153c3634386cc9cef14ec29788aa8f1f009c00c878e9a5714042a94d1b81b2009c2444d1183664952433c06d00d2346c68882551a55206610e909a8f77087c2e9478f8bb2108209ec78f20fd04ee09d813d0d6e219c2a5844300de01a401380190f76206469847bb888601a40138019089a11143dd4e27868234c2433c61710cd357e00a80072369219e09e85270b3e21ba3ccc79910cd206622684530c26108c7b447d590ce07843cc47bb9cca34ba265c06f099611342298e26899701bc0348ce7088a33921a0c44d08a63da211dd1ff045d04f63ea813b00de01a440c92c9069208ec3e687bb0c2604f430b8fab1aa104f607687cd0fa21e24037806d00d6017c00c8025045e0d0430b87c509961134737860d027a1f6c78b823da1961be411e870a868301bc772844d1e1908ee037806d003200941a0823b089a3c5c3098257045e3b9211dc06d00d200640128d190c2608bc687860d04750d06309806d0032009411783411d62185c10e887290331f5409d806f00da01a400c80251aba3c7c7d7844d1e1a095c9588eea8fab1f5480d8617103204ec0378069004e00643098f550896115c22884211a91206640c8d5e9ccb184c21148198c2e2062730c51d1c7939361f591ac9abf185c6af4df79d5a096c77a4d5f827610bc037806d10ce357c4618efc9abf01b4035886b0a3a392c461c16323e510be037806d00d2112c22b8d14827739841a4813b0faa10bc06c80c70c2e1374037806d00d601a468b8e4d259e3c5240cc81910de14ac45048198a5214d443547d58fa23c3429787cc885f0d04306842f0a5e4b2a1a0c60d0c2e4ad211dc21d103208e4461413b9cc20d2409d83411e32185c11d461184aa095c694423b80da01a400c80250c2608bc11d8d191e363ac432b864b007a37dc77b8f2104b603ac15b8d5900ed08ee00c80250c2608bc30680690faa184412b823b1aad18460348d0f1dd2096430847d580de1eec3ed823d1122192c6af86570faa39947a94d5f80de01a46af85e71aa1399600c8025045e01bc07587d51dca37dc8658d59a1120b8a448c0d500de01ac73a8fa9062e179c7cb912f1f6908ee03680691a32006401286570475184600c80250cae184c1178ec8885f205c11c88b4885b036406a8f88847734a412a92b11a1d04ee730834b068201bc7328faf00da3c7c0358e771f6622446ac8e6101ae035402f83491eb21e243dd813d02760c5c9578f99078a1a6c36e864f0c2211c47ad87db1f4a0acc075823b085e10b401f9064a55f0d040378e651f5e22447d5c60d0f8a10ac3ed4f5984b2195c7ad4e65868222446ac8e6100de01b40358e651ca239c422783490c2e1f147aac80f0c1a4aba78cc34b1cc1399603788910a3a3eac1a08d591cca1f442978f0d8c2e1f12732c06d00de3c6412c86571ea93566037806b00d23574680851d1aa5224673080d701aa35647868e6506960d241e28891102539967308d591e1a39941a38f1d8f9a204c11c860d114d39960358d59115e398406b80d510a63c741a483c510260e447324f1d9cc23564786831586921f344098257062a0c2a786c8af01ae0354036834b0692214c1e2881307223c326acc06d0d361b746ac864b1e3935663e6869b1ab21b7412c864d0d361b743258f589ab31a6c36e80690c963562730c34100d24b2469c834125923982967c44f0a3a21aa730c06b00de3e147bc8e61089e1474966c61710d54b2e453881304721f32964c0d901aa1ae47c4c69b0b2d35161238739028d224603580691a02) (ReplayFast.packedGroup 6 0x3eac27885070bb237640958e3103163f7c1e88e9c8f1f110c06c80c721aa01a421781210f1701ac0ba47338376147c0a043e180be11240368efb089a3db4380874f0df241ac06b806f00d2009432586570fda3cf42f382b704b20b8c399827b04e63caa02fc44301b2031c0378d5307c23ebc02f834121aa3dd21e8c8e10311017e7d7806f07c2354c0368efd088600640128ceb1eea03b402f86f921964894767405f87c2354c217806b00de396c08384431f5e33ac7ba80ed07a216ac7bc81bb09421e2c1c185af192e031c00c871b0e4e04fc189805f247e0d3c3c786c71c5e0de41bb8e99014e05e40c68dd480bf01bc0368efd00be09641598f188f1701ac0378e5b00da3bf402f83391ebe0afc18b878b0de10f461f0806f088601ac72d8faf19d63dd40368efd099a385c1e88383062e0ce440b43d180de3cfc7af83dd07a2215a70bcd5300de0f842218faf19d63dd4266806d1c2e3bf27d7c42f00d60f84034812102e90f860b883e11f3f3e7c2174fab818e009c00c906f083e062c9684f9f88863a8e090802700324662716ce39018e00648c88e2c9cdf06ec09f43e19aa610bc03783e102e24b521f0c65107c1399e207852b1f390f8667285b100de39bc1f08e669cdf05c47d54e67a5ae01bc22180d701aa01b4035817123563eac7338e6f1e2e041c84686f90e361c9c8d38f9525563f442d68e2f1f5e3a8c0db906d06260ef4750c34f02f9399e037844301b2031c036806b08aa399c7878107211a1be438d84dd00de01ac733806d1e1e469c7c58fd10b5a38bc7cf8ea1036e462a96bc1210cae05c4221806f004e00648cc92d5a5aa115c22a8f9aa5ab3e742298fa8a5a706e492a52d189e204aa8a0c2571d85387600c91409aa701bc034842f1a62354c70e52cf811a07ec37452cb8d920f1270ec06f00d23874034806f0886009c00c92cb09e213dc20f8d48a597048470cc52723e6221a6a9c42f00d201bc0908443004e00646a98d4f1c3235442288d49233347cc20f4e31808206340954e2f81aa008c0cd835d0311389601380190aee107a70cc06900de05c46984d539c3201a4037806b19f616b42d98d530a36354270fc6770a253866034806f1a6201ac67d8e191c3b05c46a84e198a36384e2978533027622ea6fdc6571e7933a606b80c707be4664179442f99d205c42174df983ee08fa677c19920dd33a66748443085e33ae2d992aa99d310bc67481651c4933a66748069085e11340b28ce299d310bc03781651c45339e01380190a0e107a66dccdb1a6211547b44cdb889e111c697442f885e3e9c0b18ce8885f01ac66d8ceb19ce113c21781631bf510be2178ce70a3e38bc66d8ceb089e37e40b18cef1c3d37e603681631c31339e675806f00da339c0b18e1299cf33ac037806b19ce058c6fc4ce79c5e33ac0378ce702c63872673ccdb04b210bc6758ce700de058c71852c981d60964159870b20fe1be4002807699d7336c0378e2f085e01b40358ceb1eee397c7818f452577147c677c2590f9933ae037842f00da01ac2278e5b1dfa4aec673c51b0f99336e217844300de01a466d8d311a6e14642238d2f00da01a4689806f1a62009c00c864b08424b2469d4ce588864aaa66dc163085e110c037806b00d2339c66d8ceb0a3e111c672806900da337c0378ce7004e0064325842119de4b2630492c89e3b228429d8e3791560d2478e43e187c21b1a717d2cb0cae33a60378ce91c6e38c422b8e2e9c6f113c2268e3699d301bc0348ce919cd4b2e32b81631f4d4b262f388a69f4f01bc7d392c9089e11347bf52c99eee4af622b8f749f5732d422a8ca88fa332cc290c4531951132e28f88a0885f1f447d5844f089a132c290842f02c63dfa217c4cb085e14843e88fab089e4af295fc1fb20ad4af62d681631f094ace10f8310a55338e46574fab899614843e8806f1f564aa422b81631ee94aa603781631eed47ee15c87329f5710bc26585ad1f5546de12b91849f5701bc0b18f788fa3148426587d102c63e9e03780691a6234dc2258d348fa3132c21785ad0fa13d6e39b82409eab09549544e39804e0064341868108451f4603481631a71148621784cb00d21f4429085a902d634e2290c4cb085e1f4471c8f5502d6151c22280691a5e110c2904f5589961f440348faa9cef060c17f836c9c731f4471c84ca99db1a8c95f47d1885e132c3e8844908a610140378e770b5233b273bc06f02d63e623e8c42f0996110c03787d10b5205ac2a3852106823db2676c16b1ef11f4622185470a4205ac7b84521804e006420f442f9cee10bc29091b711691486290813b0996110c7aa8e77099610bc2908ced00da01a47ad8d131a5e111469a86570c12348c3e88255256634227adc52102d6132a676c443004e006467685090c12108a719c2571da533b6224844d00de01b43e8816b1f323bec32b8f5a8a4310bc73b84cb0a4211342278e331f4d14862178e77027622ec035806919da33fc45085210d5546de21588a09f4f1124226806d1f463c4c32b8e171ea110be2658165085d38e6037806902d634c2217c06f00d210bc6768d50885f10bc22180d9018e01bc6768f9d08a647ea217ce77027622ec21784ca9c6701b401291b7255e1f42703c65f061933b673b813b19da22ea217c42f19db14cc450442f8886036406384dd004e)))) (q (q (ReplayFast.packedGroup 6 0x1ff405880bb01720224139823101be0b44162848907f21edc6d28da11b56333c6cb8d9b089a179c12c86e687a30f4431388bf0ffa022c044803303fe122425e84b91cf636946d08dab199e36a46c58d97089a0d9c2f386e31b3e0d64365860f110939ee31287b69cdb179c37347fd8ffa03cc31386250156014c05687b70116023c0cc8e809b9b060c2b547fd9b9a033424480330042189c46380af0c4a08c43fe4dcd8c4e02b4055801f0042014c24480df04e61ff26cac6c30d8236360c18d218ad219ec1b847fd8116023431287b7033239ea3dbc7b7043a08643fe47d7811202343eb4d0d811602348e84d0380a247c2463c0cb019a09cc400c03309110f46044808d07a21f5e400862523fa231a1e8c089011a340c1e887d704220a1c73647d78ca602340478eb90112371431286271e4e343407887d69a1b0224046808f1b8a02ac02487d79a42096c3db43d19a06189c45f8d0d019609cc00f81ff0ca6189404780890fae0f446c68da28faf1894045808f01e21f5c0574d0d8c4e22fc68186251a1a194c1158089011e368c1e886251b1b373412a87b69a4f130c16880e09a1b22fc312808b011e02b4055801f0092014c13982c50faf06647448e811a1a1ede3eb821f0f6d34366938d0d04b23b12693c25504ae349a681c6250c4e1b0c058800f000602ec045808f0112023425d8489006600841f9840107f2158c1188d8d1b1e39ec7488e930156440c14e80f11d2e3a2c681844504b601ec37c8755086636462de86229b1b022c04488bf04ee09cc06582cf05a202ac1b68d951b22363433a85e70c0e0d6273ac4bf237539b63138625239e1ff2732c4e71cab04c428948018c4e2002727c67506d5391609083109c73060c6734e3783fa092a718c2ff067538b61d492909c4b086c9064e19858e094270bc02f003a08ba709c0f3226137ee190824e9bef0f940f94df383fa093a6dbc0eb0dcd357e33d833e9abb03dc05646e79abe1b9a6a9c1fb242534e602b81369a2f104491e4cff8aee143a67ec37105163fd267ccb35024e24ca383c0390e0d0a9e07882a699ef240420888fc99d7291c2088a2e99d30a2c2ee81ff0459339e273856899cb19f41fb8b058b9200d2472c5f3252922fe1028ffe8e0f039438348b39bee09648a048a1878646541de48919122086410e89009123239410f88f4911b189c17948678af247da42bc857160a14b458f48578a5214c45864817839a0f123f6c6710cd619dc819878f858e0932053c055014d10be045810b0366419218cc319111a14c444343198a6e14b4450413d85ee199a02fc5e72531010e18c813d00be10bc021806b00da1fb42278e4f089239b47908e4503ee113473a86571caa0acc12c908d0f1e1be23f6c06b00d201b467f8cf30896111c67e8cf90cae33d43f685ad1a0214647908cf104aa1f323f6cf1d0a32384a3e4c259056641d23c8c6f900ed1e3e83592c7048117660fb8f5485230d6c14845a38452177a29fc6830cfe154a265c31324350f8631c83d925950f46044808f1b6d04f609e831982e2010a18ac7c9024e1e4209ec42f020e010c02f844300da04f42278449089a4aa418a83191e363e8c71281ef03c60f447ab80eb211a096415986f90e3641ac7908ee9230a07dc18982410e6622447d943d181ae035403680230ca633a436392591be60ddc14b8189255e3a940c6879086333e7c18a85ad027a017c224844f00da3c4c7d2865725763d4218ac42f027a017c224803b089e041c021844301aa031c036802700320c641e8851f0e661c74455905b069607cc0c5812b062a13c47328f1287a3017c18c83d1027a113c22685a287a322ec265813a863304f402f844f0d6104f602f813d089601a418c806d1a2e14740218e3700be04f4217851d024214e470c4319885e04f402f851d024201b40358ce50b3216c42d681ef03c6214c3d18319115614e4443850f0ce619ec1e6838306861b844098391115d0c6628e810702421aa43e68127110e14fc28a876f0e361ccc32b8f2110cd04f6221806900be04f46ab84451a9a3a8c217413d80be10bc22180d9018e137408380690b3216b46ae81bb0956147c39987250eea161a021c06907a2110c217806b19ee041c3c78fa71a6a017c24f84451a5e0c640dd851f027a348c1f0871d20b62f740138019083e108427885070bb217741f18d09008604ac0c585471fbd04f6034806b19ee01b468982b301de04f218cc3d100d2017c3c78d351f4e149c0368d1300de01ac69c85ab099a04ec45d8319102e0ce41c19025117e1b6c36c8d3b067e179c33c860711690c6609d88bb00d201ac67b806d1a260c6435543e187a201a402f878f1a6a11146978fa7085e01ac67b810700da344c03791a71a5a1ccc69c85ab099a04ec45d9025117e1b6c36c8d3b0bce22d4459860687a30f4407580e500be1134224844307c23d0c79e8e2d1b910f8632b83d101ca017c2268443018e01bc00c8fa71f32326c6ec8ce70ca61b1c14d913087a3017c226806f00da0f441f08f991e02432c7908ed287c310bc1e8805f089201b41f08efb211a37ea1f0c42f00760f4403b86571e423d621e8c6f90e361bec02f844d085e01ac1f0878f1f4e397408383d10b561ccc7c043d1885e017c226806b1cba041c7d384431c72416c01d80d5004e008c00c841f0842) (ReplayFast.packedGroup 6 0x2d7409b8239081638427facbb7179a49147fa5329972e4c8c34092dd25e64ca44ab8537265f478c4b6532da0762ee2995c1271d4d4ca630a925d260d4c8e5cb868125ba4bcc304848304c648fc9919324a64f4504244532384c6120c91f860926454c966c88966a64736444b4895523db1a1c8f6523f824e188c330923ea6430fcc7f28488a5bb15c48eb514189624502909c4ef030e15a25cbc26309064b749098b970c1a185c8e28b7f1d8a2ce298cc21d24192e5e90992dd06ee2e5c8c59319170e4c7e81d8b84a633098c24191c4a4274b741bb8b9705da120c90952dd972e0bb497992dd16f2257c0939319263b20c455752dd86ee2e5c137826325b94c6e2968948a6330ddc98c52dd85da120c310862b23a6131c25884950912026496e531987420d141f3518b874e462c370855d262f19d46d1531589621222909c4112377125c04c82ad0422174a5cbc26325e60ddc2418b9720ee39ac45c9213238a46ec5c2903d16fd46ee8e291bb12d6419455d51bba38a22e498891c523be40f48dd52139172484c9868b78a427484c6c88b76a42736444ae9065155939ae33f869b1eae452436e83630ab639aa83bc3b31f331a8c3704b9784c64bcc1bb8483172e41dc8e28b8716ce484c9528b85229215c45b886171f314a9629385330a622ce47938b70a4271a443558b85229215c497f8b70a0ef2df45bc8b631b221a445bb86230cc618345bd86ab061a149c299853119f22db4793c4d7178715c42da4b9784de09b413192f306ee120c79391490ae215745e1860d172e47142088b8f12ae14a44a64b8f824e4c4c5c7861720ed2e5e9098d91172e14a45d55213975214a45ca4bc384c62f0c8e292df260625325e1d213172e2f0c97f8baaa427484c5898923218e2c6a909c2632426254c4a489630b021a44368900f07064a944885213824e484a793c26325e6120c79391c521164c444b58ba3024e1044989c4e109f94c4629392f70a5a14e42b892f98b6a135c5a1508ba38a422c96fc127082213fa845c96b238e2532793c26325e6025c24192f90ae2422c98885270b6a040425884d725be3c9a988d311024e25848e38948a623477c5cc930f89c213ea97cd30d04c64be497b92bba5762eb2986cbc1172e42344af52f984c64c34984508ba1164be2986d30726172eb48638b98a61347f44a95307824e477a982c4cd0b494c0e270881aa6030bfc90f52ff8b02167a97ec3ff09114bee1fc84b909113e5e7cb8f95088a3e3a97cc5690cf64a82845c36721154bde29b852d171e47145c552f59ffe2eb2979c5750306422a727ce4f0dc14bc62968946a5df05c419f52ed85ae1962975c5bb0c394ba634191d6a21704bc88552e781ba0f1288bc0970a1a143c1f99116a5cb0dec8a452e38086220a970c04310fd2136021884ca5bf4b7c8e2804310e54b7e021887aa5bb463415652db8d16408a91fc6230b6e48fa96cc2cf03920f0a96bc4e10ccd4b5617b830ea5a30b6c1e952cf8a622d8a965c52d17154b1e3458b9aa57714a45cc52af8cca0c2a955c69307221b3a954c1d301c14a66202889ea4f71a84303525d8a6e14e45a652578a6e49362968b8ea48b0e0c1c892a5157548fe331830f09fa084420285dea45b0ecc4188abaa427484c311522b87424a92912c52d1299484e33084faa3fb4714311896123ef196c8f651e79c0e1ab28ddc12712c946c69228ce2a06b14c429d8b30924f2c745968b15124e138481a51ab8d3646228c2d1852311465633e83630dc14646370867525414236270908ca31b0084117518b8dc2461633486c6a28312f432c513189c247aa897c53709fd435621585e8a18f049c90750bd81ae00d2846c12723d5422e2b4866d23ad41de29a85291685419e1e68b0aa0cb049c41850358a6e409609384fa9fff42945cc4ff5a14a2e8a7f9c52709fe13e409384e112993f1e311866306193ece0df80e09f5f47143118b6d12a6198c9434fab8a522e8a7d3c12709fd3e96093818e9f333e648e28f9f96c614bc59a4f99967214bc5b34f59840a0b3413c4f578d361b827aac10f026d3d4629a85370a522d12795c1bf03e53c9e136818501c13c861a68c9c9e3b06d48334f198d7649ea762c40d10793ae60dd91b09d4b0afc85e46f581da1bd26fbc0ff1bed3a8e03292ce9d3b06dc0be4e9981ee48b274bc4ad24ad3a4e0e2922a9d230b249264e8b8216431a133c2bb04cd3a26254908a9cf7129483b4afb857a2bea3c3c0670f0d1e1601c87849b9b15d46e64e398ae638e26fdc2071bf533a602d8ce89b5707448974da981ee49726d2c0f723191dfe07d877e9b470dd47f947ed8be21fb2148c2cf052136860249034835b01440d64d9f859a3f1a681d06f00aa340a6cdc2950f6d1ff631387b70ffa03346ca80ac8ffb189c3db84891b2a008405747b7918e1f5c05540bb8ffa02ec044808f0c4e18943db822b1b451ede31286270f6d08c624484e707e6144a05dc6270ffa02240468625017603344638489006600841184d8b891200cc1ff91e704ed02ee05d87fd0112023431386250456362a118c2311b171edc6cc40bb8c4e1b0c36086bb0fae454c05d47d7803e00843c0c27301be122205dc7d70176023c04687811b220d621e8c6c10dba1b8c33983670ad102ee31380bb00660f4424480df04e902ee31388bf0c4a)) (q (ReplayFast.packedGroup 6 0x37c1e68383200d18862db809b0f02249c1318b1104c6120c3104b11946a3c9c5bc4621a38a28c404f8d9116ee0a1c24b860f043249aa2dbc09b0f02249c13184830b6e0dd45888b1d0c423eac4b5890512be452410f855d1fe6433c48a4fab963a3eac8e28d911f8f18344ae4faba38a2582310c5b7163a2c4404d8781124e22fc97d8621171f24144af821f0822174a58ec5750306238433685688c43098c24186210ae215d48e2896323da254a310c8e10cda19a43358569030647146c88621215e2572588c5b701361e04493826316223eac09383751ffa2c748a4857108222e3c27f4fab84c6120c0938fc69623120c5888127163a3eac2b8855d082220c47f9912f154d3fce1ba82ff07420db27d5c8e10cda15a45cbc177031d2c766c18a529623049c13191c50c46198427d853703de4b2a2dbc09b0f02249c3db88bf04c64bec2418ff3172e2c442db896b178215d41bc8183035e10442b4812109be13f22dbd1c50c4618844b085b70b7a18ac2ba81831f562ef2588cb9701363fcc3c089270f6e098c2418b11163a257c912908a962315d41bc8183035e2c4409091de963b120c13191c51fe64c248fe86b10ae22c727d5c6070ce615a25cbc09b172e3fcc3c0892704c63eac7fe4ff3918e3fcc244803307fe09cc16282d10cb2185c26e857122920d842b44ffd94ba3c9c5e04ff381be3ebe17991409f57120c13191c5024e3eac6c8860d032a027c5284fab9b062952793c21f1757027c1434b978906026c1318781124e4cac0c5812723be2c742b892f6963b14e4296852704c6120c98891c51f5e16d426b8b3e9623149c241856907fe4bdc4a884888f0300bc01887809607027c24b49278fae249c019892b88020fcc2d1492789123f9410681ff10ad217604f819090af177c30a841e879f010c407409b86ee025c979809b079e45242ae836f06e20c1417f885710ba46ac2448027004243a495882a490bb40847fe83c490af032406e8489004241bc95882aa879f0f3c1bb92f30136408449388b91c9e462c1db892b10ae2c0c4a1485790ae217449f893b0d121aac49cc5311271215e584868910ad249e1e78927170e2e1434386ab254a2d9a493d2f3079e249c4a289430d0e1aac29389390a6614c44968f271275249e97983cf06ee026c7fe892716072174586492789062174587892725ba1a0458385bb25d621c43168af70c1e2c22493cb0f0d0e215e3558857160521761bb8bab05ea0c2c10892d105490f3e1bb92f3013640841e78e4f20ee0edc495885d124e049c4b5891524ae3f12493d22d1243495c8ef485d86ee026c9799021079e393c1db892b231622e442e8927125224847fa8924924f0ddc04d92f320420f3c72783b7125621741c19077012e2c4434091d70aba0dc433a9189124d2c46588906712c12c461e582db054a08441858fc105ee14dc487492b812e15c48c289278912009c87491bf0551217604d9190879f026c979892b079e2174493896b244a1ac242ed2f306ee026c7fe80970906217458e857125ba34843408185164610448dd90e91fe6254625885b4924f4bcc1bb9021090625442b892dd1a4219bc340818506d60e0c0938927172e2f024a8cbb7024e49348ef43cf92560ddc979809b1ffa0f3c4a8892125ba1a04833892292a30ddc4a892dd0cde404c1b5495192b2256c34392f10d5d0f3e1bb809b12a20f3c495837725e6026c7fe8b1f024e477c42b8b10879f0ddc04d83cf12a315c469081771f49249e8ef85270a5a14e42da84b109ae136c435923a879f24ac1bb92f301363ff42418927024e0f3c5dd830d0cc61874304862d17650f3e09389510d0e1aac29683cf10622a6a1e7c37705fe3fbc1b5817707060f3c41f4951824e0c3433291eb172524ae1bb809b25e63ff47d58951125647b449450218196037c1748489055200848374ffd85da450415282a90912014c019906f019603dc8e990d10c8d25464a8896f11f240847fe8916a0430ddc17f836b070642944a749518a6e1aac343868b12a13eae04d90212656049c9078b1697570ddc7f7836b02ee0e0c0c883cf879e026416d82a8924f026c97984831f56249c5d58957248b104491fc12724570c348cac66509f9249e1bb9195124e2eb28cad19125e21ac28c8c377024e0c44186821105ea0aac7f7809902ee20fa7d5d2f3232a46445e0896b024e10447d584fea32b026c9798377090646448ca892712c146561bb9021124e2c92810c377024e063c0ca817701320dbc15483832041249e2088497124e48f28c8c5370d61419e2dd8e6b882217325cbc411204246ea493c21101320aaa2adc62d25d5026e13192f306ee120c5cb868125ba026c45c8e6b2316475c2ad855d23220e0c4939067079a36445844ff58a6e409a493d191070646547fa82db0796249a8cac8b904c6120c8ca923f264947de1e6862b07061b8a8cac2630906465445c8d910c4647dc4aa519584c6120c91f4ff58d0209b41bb91410912009c20091950cea4a841db86d7210a48ea04dcb970d024b743098ff501362e145b88b8723c6185429d8b388137182430982630906026c6c88b808137120c6c8862316de196c30a809b166d3fd65cb868125ba09bc13692f326464ca44b5812723ae18242ae8bc71fea2cb4176922b22822aec7de84890c2a00c401083f313f6) (q (ReplayFast.packedGroup 6 0xf464b188ff12110a1e2dd821d0b9d04f6316868f0d9902766fe8e0b0bce381204dc48301361aec36086270c4a027409e88b920ee0d941438b7f152a282c5c2428799d63ebc5bd413d813a026c31286270d861b048c8813d128228d404f8b79043e0a1c1318d2102ee064209ec13d01360274312848307a223fc3128627090628e451b860d0ab50f465be8b7b0c423f1a110c21913a104f604e809b0c4a04f447f8627207628e209ed03b16f9027604d86250c4e1b0435d8483013a22e41b283d1027a08844b584e5a07a2592110c921178224fc52e413d8136189c04e83d10d821aec1b2822109fa1894241813d1f56258209ec7fd1a36025c2418fab02790f463608d951b1612f41e8413da0ee22e431286c30d82139409e44fd9172189c24184fd120e29646ca82631b2113f63fe8d1b012e13f445c86270906471481e82631b1a240a27ec6250c4e1b0c360890109cb060c0d784e502422c448ef44e59b2a47541e844e39a36189c36180970dc6393c25e8643118e03821b2c69b1eae46ac36e84891ca60ffc2b483650cf9088604d809d0c4a189c36186c109063c9c0939077127a47141318b971a41027604d86250c4e120c8c8809d171e18943138221127e049c52042219e4e294a04ec483013a3eac04d86250c4e46441108963013a120c310895d09c618344b044e3890640c2110cf270139085e1318e08813b026c3139191013a085c484834f0906104497591c50c5e345c24b8493044248840748708842f491404ec09b0c4e464404e86c10c4a295c48082170c1a295210bc1270f021a1c58e409d8176189c24191eb013a240c3108908813b1044313834f0906049c24b809d23fa104497591c50c5e18b43ff8d1709fa085c91084e309ca1bca8fec6271a2e47b610e8984a3d718943138a570c4229428f2c01f216146ee35280971fe638242b287d724ca4c0401a51958b021b328c8c6c1090e36528c5c2f70d2e199a8c2c23908563bd286ac5bd0c5a43522adca310ab628ca8bdd2cf16d944be17f86a5067d42be296853916793fd645f8e308f03049c99592cb23bd187633f88e08b6f19ec1b944f38d361b7204dc09b0b6e1e0449584f320ee187451a8a9521162de230ed077090633ac30e8fafa5d618ac36e869b152e422c51b461d9172120c5bb861d16f533ae45c8ceb25d618ac36e8cf78d0a1ab2675cb771522282e34b86ac92571edc7d744f3813616dc50588b9125613cc482896512be104410f917a89e7120c83b8a0b117213cc45c906712ba18744b044f3a0ce04f64ae89110b7a1a5c17b813d0d5613cc1864a0b8aea0de46c691851b1524ae2db9077013624ac0938483263a20c449f8a0a9243049c490493f88222c0a490c92123be15c4293852d0a724be2495c09b0b6e41dc241892b20ce049c49e809f092e102c4188ab10c2e2a1249ec831140d24ae093883119d64acc8ef852d15391e061ba918a8c3b16f434d86dd0c5618722dbc5b71b1a026c3c0892b128a250447e84830c4224fc67b8609127933de47f894092571e044958b8719ee184c98f4cf781361e044958a35013e2e1c2418b79092e103459c903b0c2e2e12495c781090624ac304861319ee188481d8b8099ef184c5c48b830d12184c3568b8892571e0404d892a92b7014c057492b92b624ac241862119ee23fc5bd8fc78c1a2dda67bca370c1a28ca4add03b125728e45be88ff843e4a3a3c0c5b71b1a026c495878112da241447f895f0c2640ec4b548ff843e104447f896b0ba216e4306896491ff1744330922509f11e0604d85b71b1a24ac24188ff0f6e122430486130f0225bc31089668f031a043c0837511c215c42ae836f0706256c8f192690a6e25524adc9691fea256a47fc09b0b6e3634495848311fe33dc2418fab12c625843108fc699ef240467b889e91ff363481888fea117087c86750319f564c6c358502189ee48f247fcd8d12121a1c355852d11fd3eae20891c5092e0a0468b4d8d8aea0de46c6492b8136120c4958fab0f6e1224309902114ba027c3098497081618545ae50218d02049c3c088e10ae2185492e91de9f57026c49584831f56049c2418a41013e40845e084970816185c5a950218822125a7fec3ff24ed2906529841109fa13845204fab8d52062c7d5809f092e10449864fab824e294c20884ff0a5a2902495c5b7013624ac3db84890c12049c2418fab1062027c24b840b0f02382430a8a8d0c422a1a7d5c12709063eac41886210f0238243048a089f57049c4188a0f1c121e02495c5b70136049c4958fab0d8a15748f283709f573eac04f883f02ee34842b4837507fe3ebe3c084889f57120c8338a5714aa1884818492b824e20c449586c50aba0dc417f8d8319d524ae4958f27824e360a588c52d0a6e2e2a495cb11125533ae8338a0696231a1c0938b11163b1aac18685270a7219942da84fd09ae10445124b11824e4cac1868ceb232924ae8338a568f6f00cc010892a8f03037c0668fae8c4316f4316861c890f1e043eb87b7117e025c6c583790306037c06e84871fca15a40d79007041619cc0a7816303c21882493c379030615a433686c68c430cfc1e245b781361e0449385b70c422c444a0857506f245245b38b850d164a943554b1184c6120c5888b1d238a24f2588c2630906471404b893d160e15d46c583790306) (ReplayFast.packedGroup 6 0x15ec0c184e70b4a15b42938a52a45b3e7c2d251f7a3fa185c468922d23ee1334206849309061eec9208a34a4af164c2b68131046148b6916840d113d49062bd8183250948b630b91fd245a23fc50f522da5320f428fec617177247f480388d1244b2894910ca852427433c902c219138547f6833900711a247de544908b145147ae10f8d169f430ff42204deb88163e8c7d0848d1bd5474e06e84dca37718ac9625191a0b61d5a88bc42b1d9d3b1e10c82dd1d8d410e02d9043083d42be7d5856ca07f0dc4902836c91a30ecc4685035819a165a727c3a71c9d2ee62ba8bb8a06312ec2444b6788163fea3ebc1830aea0de45b38121035e007c5c783cd0cf60e0c2b687d706dd408e0ff9240a00f14d498241afa25606ba7fac01f0066107a436c86d06153f1e4e78219145d2c560678b149ea33fd47a890351f8d400e72a836a9feb400c8578ff4a0072d845b9853316653fd65a7852b17213f1e5b4852f1675168e01980210b86168a7d7c4bb097a13ca7d5c4bb0b2d3c9e1b6836f012a395276bc093012a0dba72ac305060e00d2107c5c5041d393e1b7836d012a19d47274e53a62e382a727c3a7200e0dbc16886de9c8b0dac801867c9c170e9c3704e0787e61222681c681060a171433e43d18af60f42672c5bd0c5a485c8204bb986f23c7a5d8c68b0a661aaa5cbc21906152c5606d81d1200d2a9e346902292db1604786495f840608a2468c69f05fe0de446843d18a960f424abc2ff07660db24a6c219219d24fe29492fe91a30dac45f8e06916f38241d08ff489cb0a0c18844e3a19e2a9a1e8c1310a290d9604d857306ca139c468856886cb026c2b983d106ca0dd48a486251c150d9604d86830ae60f4442e83651c720c3c24188b70ae6139c2b4817712ae138c4b6895f120a253410f8581219e245411583491dad138e0c781210a9647ca1e8c09b061e0f442b984e70ad21a0c470862702ee38e424184e312d62e5c52e44e38ae6139c2b481850d06238427186250c4e38e4272896d12be2414343821f0d56149c72291f289cb15cc2738569030a1a0c47084e302ee139429391f30242063a272c6830ae6238431384e70906478c5cb8a5e87a3026c71c830f0ae61a0c1e884e510bb189c8eb44e58ae6139c2b4817710ba22e4272857309ce15a40bb818f024247cc1188527231224f634286aa916f189467243d1861e026c71c857309ce15a40bb8e4f0c4e0f444b58bb7031e04848f985270a9216942668b5c87a30ddc2b984e70ad2484c71c809707a222dc293853123e6143402c83f3091203347f28d0304de0aa416d83d3162922de99781770ae6063c0908231019a3caa1e8c57309ce1a0c5dc88b70d0e0f4449e86ab154e149c81e82ff23e62ec402c893e9c9f026c1878e390ae6139c2b481771c9e21764b5885d14b9393e241809b061e139c2b98e390ad205dc4ab8e4f0a4e14c48f98121031e2532727c09b061e38e4997857309ce15a40bb91e310ba297a4abc957172e292a187c09b061e184c705c6170a96294a703c3491c6138161c890a492f7087c10e897a9b2b03d432c4d8d843e08744c14d218af63952675c8bf06d52e865c786750c0e18bc45f82d306dd2e3e1b8836d059e09ca24ac49506dd1bde344868b17411256131862287a31434289852702422d9a187c3d10136139c2b986f70d06238431286271c72120c24a890712c2087c2dd91c5061e098c17b8e09122d12561e8809b09ce15cc37b868311c2189c24184950b762e3c8e282631c12283417b8983043a0c3a5c7c09b0dee0f4447f8494861f0c3c5c785d0892b139c2b9868311c21894313848314aa027c24a85490a1a101424b44958906294c5aa8547175a133424a43d18dee026c675903b09ce15cc2b481850d06238427186250c4e38e41e84ceb8dee026c81d8cea927b1a1c418893d0d5d33ae27385730ad2061434188e109c6189468d862702ee484c2418ceb1a4246ec47f8d8b9cfa283a690c68311c2189c47f903e99d72e5c52b4a538ae6139c28691f307e6016421044e3874e138a37bc09b0ae6294c37b4ce5a3ae24ae312892a96cf381c3554a538c4a24ac31292e88def339404d8e3916ce139c2b986f714a6241c10f923d080a10342868549126d294e04d84e70ae633945b386f70906294c50e809f092e1014206850d0a922bfa529c09b09ce15cc2b488d119ca2d9c37b848314a6293404f8497080a10342868549169d294e27385730ad205dc52991f725d5339604d8e3916ce139c2b985690dee29544b0817710b9242610c89e68def026c71c8b6709ce15cc2b488d119ca348437b852719d51bde81e91e31f82087c37b88b91211348694e91e30d563f044b1868911721bda672c09b09ce15cc2b4817719c933ae2b984e725321432672c18f0242143c29386b091a323442448033004e00842a3911691a312c44684b97813e125c0c98b8f880a04842894b798a4e25925b3c62701362c762b992e894a7063c090850f0a4e16942cf8a530b022e6497586cb0799294e266854916bd29062a4850e92cb04848f9493f8d4a339249ec1210a4e143a490c57309ce240e02d80570a2524062988b668f6f18943db48c785ba0f2a3ffcb071d8a2bda3fec67f05fe1a7c33e47818c4e474a384c2ff06e51bce10f821d12e518be12586068ab7104427ec21d0ba5))))) (q (q (q (ReplayFast.packedGroup 6 0x4ca61678278a64b186c13453238af63c7a98fcd371e8a0964781521586f215e40d74fff9ffe13e2871c33b02be0d0a79cc2d30499168e8718f390b4544ae16b86469e73014c89545a3a42a168c31286810bbe19dc2ba8f39033215a279cc57520623ce2967c34306993ce6967856c9e6f3ce43658f36a58f4b1c5304d118a3e344298ecaf5070a2af298dc0f525d1168e87192150c4a168a988c57509de06049889317a06215b2988c575177215a424481811fc905fe0bf85689fff426c7ff530d8bce27da984c9c9099a27aa90ac60924294ade84d8ad6a4bb1a94954867c8227044c92e49a98716298a4cec03b00f126264cd89a9070a26ea4c3c99d130e2622419c8331a124adc754530189ce2ee297cc21904b94bde586838b15ad4bce06580c9078549a61c59268a5d33f0432c52dd843227ec13289a6a58f2f341328af4a42b01548719215258d4b465118537143d4b3e0d086c6a597290c2c08a4ca5530c049544b7580da035c5ba52c7a1c64b2431292c70cb14b2602a91029e1b28ac5268535146d296e52d8f0d23c629743168a589e1b3c343694a5b94c2409c52d52c7a1c601540558fc181960334323483390663f02954c30300694a7625a84dc933b0e441cd899ca50b0b5412646d38d9a1b4c3478aef07162ca2931c065259106762bd84e70ada06748f9525d95920e6c53d52579e063b5412b8d36a1c70dfc312868121c547561c586d0a07f137432c5021a0762cb409e8b2890732bcc3168aee8933133424c483384b60954689482d905a20e429488329137226c29488ae9fff2b5c2058ad09fef19ec19d4a6787160e445334fc787160d4a7e2c6b50d6605340ba4fc19de24adc6914e4f86120fda560cac1073629c2089c391071629b2088c111022619f271cc1df255133ae4e489d70a56278a5dcc5750acd2e864f5823917652dd603580d507860ce2582c68b13c91bde356903b0ded15e62bc86c68147028c15443a587460e92553caa70a7214b45104aa7945a14cc50f4a9b830615b2527c3b30f4d1f5e2c691e88b833fdc770457f83c606ba1c6c3b50c861b7a118d1d50db906be2bf8527071a2ee411881af175a170433d82f5061a04845888b6d0d0f15ec28745c18fae15fc1c68bb9046206bc5d68b1116d915fe1c68bb9046206bc5d691c717150b7e1c190a484630b7c2bf87d705be08c41c68bb90b821aac8f192c68b832c44967430585ee1a1c7e242df85be15ec2738a4e846308c42bf85c084630c142bd84e703061f5c8f4856d05ea08c2527c18324ae47a2343c5270b7f1a1c287438d871a16fc2bd82f50cf638e40c1925d0ada08c62c986870af608c2343c1210619171e2e38b04871b1f5c1c68687060a0b7c9964687871a0b7c182903b16ea3f04527438d8fae0e342e0837903060db41c1857503061a1c368857d2509297e10f831106160484331903f0a2523fe1d986a319d517060c185c106091f5e0c185c186f20db434184e71c72497436c9262871b0c1416f838d0a6e17047278a5e8b830c1416f838d0a6e0de40c1837104c647142418dcd071f15f42cf438d947223fc5c3430585be06bc5dc838d178a0e3c33d8679060a0bfc558869317820de40c1857523d215b42be813d0d9a2ef431592fb17410e3e1c681af17720b7c5e28bad06f2060c1b683831ffd0e360d7838f149a087c5db8d1707190e3e0f081af05be0de40c185bf06da0e3c1c18a61214a290a2dfc2df0aff19ec92e438f835e060c1bc837104c60e3c596929d13f50e3e8f5838d835e28dc47f8b8485bf0b7c3eb838d17722db417e8b8a871b0b7c5dc87d7071a14dc1bc818312ae3f148e38a9c871b0de40c1895716c62a9c54842df8fae06bc5dc837916f62a6c5dc81af14aa2f045d68b25119a23241bc818312ae2e64558852909c2483c86f8129024a16fc2e086eb079a167c1e9838d071e15fc16f87589f83087c95990211f81393e10f8fc096c303bc15b87488faf0de43eb8a9b8306393a53cc37916c11f5e3eb81af06f2292c53c8b6105fa28ec8458a9a94f306bc1bc8bb7172229e45548b618306255a53cc4e10b76437a525cb7316c2286634586ac8faf28645258a790a6e1f5a53cc1af06f2060c4ab8a791576422c52e4a79835e292c1bc818312ae16ec53c821f14864b2c5064a799a2e292a50cc3790306255c5258fc70a6e29e49818a1894f3087c68b8fc514f13f1e52581af20ce2cb2525c1af14960de40c189571f8e087c5168aa714053f1e7e08531219e2a3a525c379146e087c0c18957219e2a5a271c6930d322e4a243c1e501c106be0d784871772138c5b688d18af64b42271c487177206bc5c5861716ce2d220d7c1e1090e3f1c525821f035e23442714ceb85fe33ac7184fc78aea4b4424390671f8e4a3a968c4e7162947b610f91eca58b15ec96250df85ee437a965c2f70d324b5a243c1e1090d4b16815867316294a962949302a3ef08648fb529d843e47da94cc26323ef0b74142503f880a174258ac1310a96143a243d1f7035f15d40c1837924ba19cc33d8b8f06e2007c45f81af090e2c5481f8349029e0cfa931d263171d4a1604d856aa4ef14a459f44878aea060c243856aa4bb15d40c1837923d215b458a8faaa4830b44805522d8b76187a912c2390bd547f610f830aa3ef47dc8fe86171772234491284cd245a) (ReplayFast.packedGroup 6 0x814166824aa6c312e41fc8440a6bf003c00a9056a6bb1fb493685dea6b70fcc81851238c4e448a9a9c5710b1a15a2966c2d504a125462c589510acd4a2e356865b0b9d47360758d5900f546b633b85690ada100481851478b764d4c2e750fd8c4e23826dbc2b31b6d42060df809302024202847c1bf03111d963a28764a0c7070c831470f80c21c3a3dcc09501220a8c3dc50018bf6450a7efc1bb0a364cba773c4ab253d39e624f851d253d391e07e806903a243f2673c095059a038249ec4a507de10c238cc03b0e3123661eb86c6916b06ec8a348af8ae6339a44dcf03062e3d92441c6271fd9218e075807a90a7095c45a48239046214c4318527238d218e4118853115e149c8f148539046149c4294823904640ec437882301b203542cb885310c6160409d92e10b4214a444a806f00d601a400c8025098e120420c88cb0fc208bc10e8ee70a3a391a429c82310a6218e45580432599214e97f886e9047010c4418823115e20b696d886e9047185c47146b5902610b60908830863b19cc411831d162a208c34d813b0ce610b418e85750ad205dc8f4886f0d3e4d7435a889b214220b218ec31d1fbd208e18e8fdf0d6a208c3398527118a0c62411c31d1fbe1ad433988ab0a4e23149a846b590de1ad42cf47e78cea19cc0c191e906f2473235ac31d127a214c43780d701aa1f9c455869b0d3e0f149ae88af0722010c73c85510d6a3d923f3c7e7127a21bc9af86a3063a1a8446a8673069a20742be80d701aa01bc036806b1046396c77e8317211e0ef48f48fde904701b4035851f235a392a3f3c86f0b021a6c34f869d1046010c73c85510b022364036806b20021f9a429c86f10be04ec34d88630b02214a847c06f00d6396428f8f5ea05f060c1bc836c9f8b12b40fb908e9a03010c43548c58af6231267bc85d035d0c7667b831c948315ec0988a40863b0c746808fc5205e1a8c40e86a111aa22ac9a8806f00da46b478b81711df90c766808fc511564a2c81786a3103a1a1428f935b05ee0c729adc6a111aa1a8c8d6881ca51734047e288ab26a2167c437502f90de34047e2935f11564d442cf4fc58d3e0354034802300324d6c7e247e7a05e1f9a680cd01085a19cc2b98d1b0acd4006037806d0b02147c28d88d90fce08e478b4e7990d616044414e718a923c0a680cd01008621fc437806d00d601a42a48175024220c440e92ad0672238c9af838326c134063f0804310fe22ac00c80251a02183c30a88d5119608bc10e8e7104720d1440e4e7180de01b4756851d0a923ac272bc51d1d6139462bd90009a03340440e806d00d60064012860f0c2a2354465822f2515340643780d901aa01bc036806b00d21a9435188d50b2e4d7c7288d011ce2179c12c8e790c9a395a9b0c6850da14d7e471858111554d76409858110454d6e0f08136a6b301bc03693579dfa147c782535580da01ac33c8671067d467e17c86669177344c2f38d30916b00f492d919e90df22d445d80430c2e21ba9a9d22d0422098c15248b5a6a640f445a53538086183c4374e1f9c3e177a9a8c319112a14a445d534f8c064a1254dc57515352c562bd8b149d2703cc74952038ae6480a1ccc69f06920e6211ec0650479417e161905e9b5b023c6d646f180c61bc295ac0632569423e2f3908f00bd4d36229803f00f1139627283d2a6971a6c36e82d71ead191635086450dbd4d262158f76a68f016420f509f8202427a9a2c54719fd472632091c8a63b07b407052ed85924bb22c7c58f23114c061659248875b0eb41d580e0a5e7024c04b856c9f0b3e1428f8f76a17b034485e52dd8cf219c419e52c789621372249c493256f0dfc957c5751e3d49a698e8b2e9e673be412b8d2c9ccb17149984a5b85de4ba241cc2ab055a0ba413c47f98b0216722d1c2650509124e0f185a30926149c09891f28b473d44249c6090d02189424992690b46124c3fc849303c21894340926923c63ccc41c8a5b1cc949a61bc85788ff304c43fc51f788562e9a7ffc1210ff1399656b89a704324abc7ff483990722b22249c493035e168e3588a6113fe4a0c57a44938c12168c2ba8e65035e168c0f0840523c63ccc8fb8a5b15a22b9c2668493090640849804a5b8716231c17c8a5a89272b4426684929d8f133476351f79592287441cc8392135410e1319160a04315f42ce4f37812602541b84f33942a287452c926914b9296e4d389fb0716499a41cc2191371168e35881af03c2168c5978a6113fe4b1c8fb46d38716231a2d1d3450d62078430481af0aea189436984df0cee168c2ef82111ffe4ada2d1d0430b451b4e52d81af177215b42be81770da6408441c91ef25ba426a2d1c1e10d6218240d78a5b0b4610142ea933104ee154c6e7864d14b606bc830933925e64d1c96e85530b2e3cdc7995347a56e4abc27c53318c4a4cc252dc1af14b54d160f0892aa5974ce432c4a5ba596296a3f4cf230fd23ad2794cf5d1ee21b2c7b94ebb83a20db26e7cebb1e52373c1408ec8a687189432c4ebb9d7609f41418dc69d77369c13f8ebaa683031406882f2a67f165c2b5533d8f6e122299cc0df2671474e06491d2a6773cec6e882831d95418606d9060a5e74bcc9195339819a0bca99bc1ff04ed4cd606580df207d4cce13291d0a37b00bc8de5331803e00cc42b532f820e0502996c2ed0559)) (q (ReplayFast.packedGroup 6 0x110c23480790df21bec38d906b084a1934307824d044630e46178c270bce30a2111c22318d631a4399848b18e612ec63642238dde00f4030868304ae07dc1118cbf1952104420487cb0dd132fe399805f1962332c24584bb197d496e0a1803d020a4ec41748023005243a49f493eb006200740178c3327da1be438d93ef08d232cc3998cc30976183c65d824d011e0fbc92d8c6ea7df126c03086810cfe1a0c2118cad0c9a186466285e11c9a32cc25c84bf0bf632ec6618c6f03760b0492953ed828600c400e86810cfe1a0c9bd90cb088631bc21186190bf632b42248cb2a7d703b40b88c9aa7d319fc34184d309aa154a9d8c115028601c43408e17020a0bb462d803d17aa0c4c0a58175186a3c8409f8fe70dfe4ec403c80ed0cae33029d8c1430062007434086830886108c32b8caf08a63302790c313017e02cc0dc91b7194a0c8c6384bd58cfe3c8208ac143004600a417782e905da04545ea80e1029319bc3368149037e047a5eac67f0d06134c26a8f50822b149c3408e17004600a435e827b17aa16642da9249097e12ec24d811502ae4bbc6078c1f007a45fa977c03b12f645fc659851d186545fe076917e822b149c03886811c2e04140178175029604541258c3d1936313c64b8c9918ca022c076845707de214a5eac67f0d063d4422186811c2e19bc3368bd5023e055c627877f18292f56795818b03321e145f68bf30eff4a2c4bd41438d02385c00e802f05de0ba40a18085088619343bf860f08fe46a4126816d02aa2f52945c6810cfe4a2c9d8852d175a08744f5528b8d0219fc34185290a624a2a5eac681189e32546508c9d1856325c63283eb0a3a179c7e2821d1729205626084408287050c32b8be482871a0c340881525de0bb417782e917be131c9f3814b17a6008c014802f0cd219bc3268beb0946050c307824d06860cfc748817102c612045f38bd1097e25ec28d8be88287131c9f3814b17a60c4c08286810cfe18642f093e917c20fac219875b1fce124483681430e662f3c5ea851d17d2066479585ab17cd4fa60a5802300521af4334866f0cfe1a0c2fd8343067e3a440b884bf17ce16d47a852ef85da00749f3814b00621a04334866f0cfe1a0c22184230c322f7c222845117c22f9c2fd92eea7cf19fc1a68bdca7cb05ac5ee53e3a4de49b415553e1883a32b278cc03300423c629efc41d17f94e7e02a939ea7bb1a04341841ca7b72ff465492fb091a32aa9ecc0ed26f64d346294637857a18da9ebd07f256a4f56009843081a7034c07053d3823606224d4c39113512c6654c8ad9070a2c3a570cae115460e1458c53d18de626ca9e7c34906714f3607d933f809e0212451c01f0066108a447c12723cd222e445852d0a6e228a445c88b0a62223a291c5810a45034e06980cf012e024c99f53cb85761bc2838c28104fe380266ac09501260bfc7f74cd3a0e205f2667ccd32796333c13e8cd4a79709fc1408d06810f0344067808707794f262b8856c8e13025404983b30e114f1e06880d30c8d1e4e3c993c5812a024c68e50f3812a024c1bb836e9a3b0dd41b74d058f0e43cc74e4cd399a634141418d1ca00700cc01883089e4f0ddc793826f20053c9e01a81871e4d0bee15580f520dd048e17d812306194ede34093b69e6f19bc35f86bb012a024479b82a9010d4ef60ac833ca76b113465a4c29985230bc61680ed1c9925ee9da86810cfe25ec5cc89e3043a2e36340867f17324a3c5d1497ba77a25ec29b903d0c1e2e329e1c0eb00f14f0607680eb19154efe84482e6a77b25ec9d052cf8cd219bc33f8e9107ca439c9674c299866195c61453bb98b2195c626424383ee095c12153a18cfe1a0c7a8528b96f608744eb497b83c64e844bd8539024e40f4497860f129525ee0f193a10d021a0c945490992f6242452353b9843a23e29dbc2990455198e331830aa76b1a0433f868316d24a2e5b1928b0d021a0c4e6821d16c54ece3aa876ea7631a043418b6d043a273a9d7c05b275b443c11750f5a1ea24f29d5c45508ae32b29d4c2b304814e9e076934ca74b049c49b53a38cfe31ec6348cab195232c430d85e7178d4e8633f868316d2049c4a74b7392b2049c5b94319863222aa880c04f22014e7e3408683220123ce09388f2a73b10745ef48878d7a19b497947a38d06221c09387a2a44b147428d8cb69ca71a5c9124e45838a06fc729436986d2158472251978d060dfc8cb539b843e4a2a8a5c01f22954e6610e928aa603130c9804ebb83963aea9cbc68121e218a48ce4cfb80c2018c0338cfa85c34dcc12d82e0a217139c17f818722154e560ec83a9252207ac8e453938d0615cc36353918a8e14529c7c6c10d8a0aa29c6c0590a193fc614180e71fe13fde04a82d1213d2cae3398ff694ef2cac563839b14ed39b62568e6ca7170b4413c5389896610fa9c3c3ad0dc14e168ae9383804202129c0c21d0432281a9bfc04d12bd4df630d887ca6e700f49b9537b807a01e29bcc251049a0cac81940a180720282085c10b02814dde085817aa6eb081487c42e1a1120b829b9c25b00ed4dc628e853c8873116c21c536f807201e29b6c68d0d162a029b5c4b11c0d4d9e00e9366a6d3072c0c44d8f811a022c6c7536780621082727c0330062393a829c08d056209f482953659dfa0c5c7af490f921e23cc11c8954a6c7) (q (ReplayFast.packedGroup 6 0xd34189809b051e0054177827b03a630846098c0b251607e4111818b033230348368e8b0e460d4482c8243982e0c8c8cd8c10844737dc79581b1038630340a28c170e3a41f413341d3822a19fc176815702e20d34189809b051e005401e806105de09ec3bf8c7d186a02340fc81071e4204fc38e907d0dd2074c6fb8f2b0386311c1338ca483a70fa43408683014a109465783eb07da32d497d8cbc82874ed466041158d0602fc04d8149051e024400a866f05de0ba4176827b18f207e460a8115031606640f181d31fde30f43bf8109193a05640a18c9304ce1cb48b94143985630f463c86690cde0ef48b88313067e1b24836806d21ce1c8c8e4849b23121dc465084bb0c6e326208ac09b0122005401e82ef05d20bb408a81592222070464e849b044607ca08ac683017e026c0a4828f18f2024400a807105de0ba41768175028616cc0f98f2b038630f408a801f20dd050e60a8c2b00e205d40fc808d00c209ec64d93eb028607cc79581b1038a070c61e8c9f1926128415d874104cd050e03085ab193e128412186f90285090e64f81bb020e023438d870b265e1ccc15d82b9057a4d6464b8c93194213047484149834a13120a1c6810d064dec9a68443083a325204dc015007a084405f86bf05de0bb431382ab0286052407680790df21c6c04d8bfb02e2058c5f68c0512f64a2c0f1867f069a0c4c0ab824317de41b45f8409b8292050c05f827b0f0a1244246826905da0bbc0a1827b0f0a052400a84910c4e1afc10882ab017e14840b1814304f61e140c58149091a124405f86bd0d0619b460c809b183914860c5818d0d021a0c0b88157048630fc6238c23083a25ec28e845f1881090e04a924f037e090c795426983161af4341866d192a326404dc3f3013505260a180bf0d0609ec290864f026e008402c82690d7a1a0c336865701360522327c18b0f0a09a2290c5210cae307a290c1430c4e1afc00a8211055602fc17782ed04f6195c04a8c030f0a062c0c68c45249e06fc7958c9b04871af4334866f0cfe19b41a6817102ae0d0c4a890e682870054340867f0d06110c32b864d0c3217841218c03198a050c63785fb081332cc22493e0828703940a142438cfe1a0422186190c9a0054076844d0486113422984430d021a0c246841d19563f8c65442438bc230245ff85fb17ea050e12b90cb20ba4a6a00ac143002a131c12184531871090e00a81430a420a2c78c82430d021a0c3bb80ed00c22ff4245934d18021be4381876d0c9e1d545fb808d1812102497d84a3057a301c5ff84d10e160fac2c184308c9f12f42444243802a050c290828b1e3202fc35e86830cda09ec614848d0922315c6554015828614841458f190d021a0c3bb8243002905260a48cac8487050c32b8c390486300a00ac14304d203940a1801504d3195c6014015828614841458f19017e09ec63f8ca7091e32b463d864f1962186c15e803900f21be439f876104d200547444ca78cae32ea63fc6bd0d0619b462bc09b03161e1204dc4892062037404d8c3b831215a2290ccb902862fcc01c852101ca0bb403c87030eda09ec3c2818b0d021a0c177848d0922315c62983f318fe109462a8059093e303c268818d0b323cac61d4c7f88be4f7262fc4a10c5f166c8bf45218d021a0c16d84432776114c63f4143828632fc14c86810d0618bc05291330a4118be0a18cbf053218bc02a852198a64bec290462f85de41ba0a1c64d028513160288136828732fc14c8c55089a329c1478c4b05de0ba4262862f18ae0fbc3408683083a050c8dc860f033206941268c3b181e312401d810900f23a8c37d462f80aa1a04341862e898b0a641478c4b18be0af465f8c55089a127c2638ca7011a02441748c53007e122c62b8d1b098a12ec92444c58cd21b7462e8ccb18a23a4483183650989332e03081bd20a132fe14c8cb985b64eea653c29905b603b49dd4c7f883a314a61cc44327ba32b422693da98531a04341877780b61092377c059026d18be1f984248a43122c62b4409a062122c6004243889232cc97d8149891e32ea0a1c6810d06007c887412d8d021afc177862721d243ac0489274817f04b40b180be825b02fc0a182ed05de1a0470b8c4f007a0524011802921d2126c096816503e63274111c59909aa45fc64d414981ba02fc086810f187a1a0470b8c4f0286008c014802f05d23a4408acc2b0cd219bc19e8c930496319412b81f71d4902fe0a493b102b204143408e1702864ec4011802921d24fa49f58031003a1a0c05f8c59181e309401d8115088611a403c8c550df21c6c3998c5d0976109462b848b18a5045624d86810cfe1a0c2118c5308a6090c9a640bf8cde19b408f82ed020a1a040a193b105d2008c01490e927d24fac08a8031003a00bc341925b0446108c05f42438e061db48668552817f126c340867f05b6193430c8409017e1be49bd90cb269a113463485fb195102fe33f86810c32178424d871b0eee090c37780bf097217ec636848b18d102fe2f0866b0cd218bc189813f017e18e48f18c29089a1482614c6810cfe2d543e5c21d13911bbe2f08cb118ea39342fd8cb8848741ac38d8257234e090c94d91fb0626329c90d8c7e8813178461c8c2d18524d342fd86f9184e41ac12b929a8447050c01e849b020a00c400e802f0d021a0c17482db04f6) (ReplayFast.packedGroup 6 0x6fc0e18fd31ac143360768bf09f6f48e46ba4c179f6e305a828c44522d93f4e6b78d63245e0afc18b9050886b3f4c21a4fb7a19635dc24f81451ace2f540df81c5038633346b18d7b1ade03b428f8fb6a1972fc486581c31add432e60b81451ace432c12c8cb8a19705146b381b124aa42e60758cb8a0c7499413c505f8df201fa82ec46327113a960758bf0828b07040a24d57982635ba474c5fb049905166b081c31ade07146bd81bf1ac6036c0a2824d0496418c2f083131afa41b4391877120bd05160e18d6f037e358c0a280dd01b603540678207040a35a41b983511c720654474414597aa06c406d8ccd028a497c93782511aca3a946b4831304b631f46be808d057a35ac6b086571aee355c07681bf245e1bc20a2c145182f07046b041458bea35f42fd8d73095a333460b8145038a35ea60bc0db049607f46b28d6d182e18341a64c17999a35b412d83e51ad505166b9851f1afa17840d88313028a1c943af905d086e01d400780130de20b0c15e8c171add418e06d90f89d4b359412d8ea4a0bb147c21a50578cae35da828c08b0de13fbe9b98d649f9b4d8c0468d689f470c4c1254f2ba0ae1e4638580070f213c86076870e9e3303fc6b54ed1839a053260bcc171ad13afe28e81711af13ade163926d04a231f46b24eb388ce4e0c7e64ea58c9a35aa751c5e11d4635dc1668d69058e35ac16a8d7d00c60abc93087710c72037c06d86c90d9635ec2d685969d470b346b4808d058e35ac16a8d7d00c60abc07784a30e2a1c343a987290c6a18e430d86cb1aea35ec2b18d63245e3a2e1a8817c9d1306e403183171a8a1d6484b87370022091a6a2c00b001a351271ac2a304fa096c4ba4e2b856209f41714d57893a127c6ba93611ae535361ec8daa85c30ac413e82e1224e42e268dc51f1871332e0dd8d6102aa29ae5358ccc998b11946bb4cbf86ce3d6265dcd6d20e6359265cc6571ad532c603480fb01c132ae226844f1aee16a46bc4c458a32311215dc08d05761d62653c49f194312742518d731aea35f42f9936099330acc15c8d6b21de35a263fc46522b931f612b8d6d0652359a63cc3f7244531d60dc8c579ada0ca46b04c478c9a35f25c7c2af05620acc15b8d691ace4dd46be474b856603bc26184bd1af635d4047849f00ce308c5c790910eb206ec3a54a6b9846019c6b580ef04b600f403d86f920d6311c6b382b303ee2c9c11f8d7d0626130c25e8d7b1aea494c0dd81b714d63582623cc231ad603bc12d803d00f61c043a786f90eaa125c2f08c411afa130c25e8d7b1aea24f428f85191ac231160ac8d78988335ac12d80ef056e49bc171827d1ad130fe07c9237199a308c12d803d184d30e60a68d6098533fac0668084971f24f43a5851d171d309e076807a984711342258b8f19991dee13e91208e9705546b0463797ea359c0fe80ef0ef642443b884ad00ce125c2f0926f24be35a416992611ade06e46b0824f065235b224bc4970ef10b9630d82b1011a487413e874720fa1d4c3a5870d0c6e0e541724c21a3ca021260ec2bd1da1306e16282f30cf60a2c60d8f591ace359433b867325fa037425e84b9097635f46b986071af646242f383c31ade1b2c39689f916560d0c12b815b1999306e2af8364982f4d8c609c3231ad930467ac836720da358a606c461267d302604692be980f486c6b14c0184aa09646b28ccd17ff2fd48438d7697eb2c9c5f8cccd17ab05b46b64b8f9af205cc6b64b2781de0b0412c8af1889a39b2138c5631ae90196159806520ae17643a481f503f6359413d8d69052248641388363171d08de001800d046d205e8728d6087d3127c40b877b21220fa421948178976025c03681b1056e127c31c86c90ac6358c0da81b31ade3584169833301c207ac40b43e987d240c2576c1571ad929de9378d68892f0fbc1f5849694d7071c6b1495188be23923d1c50f118a481a388c0e123921c448c447418e8235342268fa28e8311142248d568e5b29dc57883851571193e5598b27070a2bb2290c3ed14ea0e6c56243ed87220e2c534431594ee0e441c58a6a8227044c934426998b2314c2488bf284872c34093892882ff15d40bf4223a47238aa104c2091c6a123c6bb42098922074e2458d74822b045475982b51d6d045615882bb1d7d02fe01982092662109200ac015022a074c0b1817102ae2f445f38bd312f6147428d8be117d201bc05f41d3802a2f7408ac2ed022a074c0b78bd483a70bb433f8115069a05546158161182a01a44bd851d0a36325c64f80bf838a02fa08ac16d022a04b60b78c9c822b058460a806912f60554334866f18560cf428e851b0386325c64f80bf897e04b204dc4c1269e180c0198440802b0bb433f8115069a0c4c04d828f0122005405f86bd0cd219bc17782e904f6058c0b8815703a616640ed81e30446090c7f782690686439c24d84d50b6a12fc9778c351e423294660810701da31f404693ca84d3166433486830646418c13483150b1e3a42134c03d04ae31c432b864d18de31d4251917e84871af433786bf0d0619b4847836b12a20c8c967806f062a1e8c12b8c2718d6147463842238d7a19bc35f866d1842304c6058223181a423c1b5895106464b3c608806f04ae306c28e87cc844707e4189906d0e3a1c8c83e905904ce090a0e9c1150cfe0bb40ab817102c6)))) (q (q (ReplayFast.packedGroup 6 0x35f40328d73004600a40a2849b095603848a88d7a86a335ac133c17d1d4a1cac0328d73004600a40a2849b093e18120bec05f1afa0e7c6b38aed1ac206cc05e810505ae0b446b78d6906a2099c0be405f873e359c5768d610366022c0328d73017a179c256805f07c235ac75285d90e8a333418b87531add0f8602f80651ae60e7c6b38aed1ac206cc08282c5059235a46b78351062e2bec39a872902f9017e0328d73073e359c2f38aed1ac204140118029028a1bac02f80e3219a3a9423580e11aee35ac18b84b5096235bc6b68d7b1aea0f6489f8d0480bf01946b984ad073e359c5768d610366022c03180bd215241641f08d6b1802176402f879119990f865768d61073e359c3a28d6d062e35bc0328d73095a06cc05e808b00c642a43b886eb0bce05141f0474580ca1d146b946eb80ca35cc256839f1ace179c5768d610366022c05e810506261bc4235c0651ae62bb46b08105004600a40a280e3219a03846bb84b5096235ec75c8d74873f00bc235839f1d4a1e3c6b5439f88d61bac017839f0e551bae0328d73004600a40a284ad093e35f46bb82d5213d11ae017846b05a6304c125446b8dd635bc2fa846b00ca35cc6be8745895a1cae5768d61011606cc08280bd0de111ae0328d731afa12b45768d610366022c03180bd020a0c4c3978d6b1d4a4d8c3868d690e523a2a0d8c4b31aed01963a28ccd08d617840d8831315da358405e8031004600a43a88d67062e35bc6b68065016606ec0d98d7b1ac612fc1ed921b1d2235a46b581fb04b2090483586f91d3901965768d6103621d446b38d6d062e35bc3a28ccd0e5611ac2f0831300c602f4018801d004600a40a28bed0ea601946b5877d07b235dc1e283bd219a1b243508e550bde17cc33e8d7d023a358c045871280cb02f4752872b08d617843a28ccd04b230246b48aed1ac206c418b8d6f062601943a6808b0792301a3a6cea500ca0b9c0068f5b0e991d4e16482cf1ad635a4752825918111d462fd846a8e8b11b4018801d18511cae235872b1aee128c2f98d7c8e5700c424d915e8e472bb46b0802300520514391446b806211ac2204723a1fe040c6b790e7062e359a301c48b04e117f61b38d6888d72bb46b080bd020a126c25f84b9096635ec6ba8d770376023c866907f096635dc8668aed1ac2018c24d84bf1af606ec05e84b91aea023c38586f90062146c21e8d7908ba11ac6b8934d199906c60d884bf1af62bb46b0849b037612cc6bb90cd020a02f425c8d75011e1bc20d8c0311fd617f47f386ff17aa33340d88d670c0635ac2328d771d4a4d348008d708c0700bc0a2872b058e180a0d8cbd5199a17f47f386ff0e46416422180bd0e8a06c46b580b50e5506c6232845f036235da39ec73d00f51d1612c88630e7b001c11f45fd88862bb46b087511ade42e405980c1037606cc3958d7b1ac635ac5ea811b023a33343a28d6704b2331405e8031028a2fb422085e10bfa09146be873d0eda1d4c26886390b32406a3a2c2d30e8942e65768d61020a04fa3a8caed1ac204140dc813e8e572bb46b08063017a00c43a882c705920b146b38d6f1ad206e4046872b0eb243348af8d768e731ce46a94751804600a40a290f68e8b2bb46b0802f17da06ec0d98d7b1ac6158408d83730499180e8888d7d0c060932397c2c7005e3e8a395c737227a354a1cfc313049d099e39787510e8a1cac39b81fb062e099c11f82dd073d2ffe86690568bb33a942f385d917fe359274ec07f08863faa6abcd750bc24d8267ecc231cda333264cc4bb1ae91bae8668d7717aa42e46664605a46e03822ffc0230052051407190cd01c212dc6bb43738bfe181433e40bd817a0abc017824b017a0dcc6be82c31aad0dce05e82af005e43e215fd2a1117e0dca05ec2af004600a401781451ace0acc15c8d6b1ad202f48748272817b359c15c8d69055e00bc13c82c11afa12f46ba84c11ae60fbc2618d7b004632646bb82b91ad20acc6b582bf1ade02f405c810500620074014834f1caa0d9c1ad8d631d3a1cac2458d7119fa35940fb86eb007a46a46664c99858235f40a284b71931466e0dd917395da35828aec061094243343ac86fd2699449e0199361087a35d422f9238a243186c6b45111894612b42548d771ae635d404b877c9fdf497c7f74a778372018c866911107ee1be437e87550e3604fc0058013221e35f404d8d73093e1de415d85e114ed0fde8668bed269a35c41fb8079088611346b985fb087944460dc8063219a000c0048005007a04fc6b287250e3e49b43af85e10ef235cc3018d7d221f128c1618758a1df35bc0dc81571ac1218e12c8862a1a717849b082089d6f00fc1f584ad088e1784219875f0e06195c9e18d6a886b11342568eb7037a06ec6b78d6121a6178421a50d3889a12b48698435a19a05646bc85190b3610d2869c5e71ace0ccc70c4eb7889a43342568067057a0234061870b0e2a3f9c37c875f21de434c2f38d6724da38646b28313007a01ec75b8d610a3e4f5445a50d3811a0af42568067219a1c543af870b0df2113486950ef80ce433438a875f0e161be422685e121a7434c3bc5093888a424a872d26f049a35a40fa90cb857a4c927e9d26f1acd3286046827d0e91305e95a843083634d346b84145a19635dc0a28c17194105168658d77219a05146b381b10382) (ReplayFast.packedGroup 6 0x1d1e176874485574d8c82682aa8e8b4ce41f28d6c8e7335cc5f687452672194c39c47458ca609ec0d8849b17aa33345f6864d0cae35f46bb86c7051a0a5c6b48d6503f210d439ecc1d1af6186c64c473987be35b239ac44d184d06c60d890568e4306ec0ac8d60836319346be81b11ace179c6b985e10e4248046ba848b208e35c2390c46508be434c6b8442f88be35c45ea8ccd233645720d8d0570bc249bc6b481450c9a35f415e82c71b0e06c46b98bd5199a126c866844d086a35ec25d8d7507de186c217933904f643943a387671cf510be5ea8ccd24da359401e82c7049a07d470c806117da0bb43908c7d1ac235b421793790ac2358a390c9c71302185439041b1858e1c340d8472fa0660932395cc571a3503f607e8eb28e4703f49c2471f893e111489b439f9ae6359c1cf8d650e3e2fd46be439f8566019c866849b019a017c0a28bf51afa12f42618d751af6023c1f78c23073e42a4385875920b21be484884311a3614641898d790e7a4684666439f837635845ea8c45199a0e7c49e471f85b61d2c535420585b635f42618d7b00ce433424d81fd040a35946b482b119963282386d12711d11bae25f85ff8bfe1102302d0cd05a60b3416a8d6f1ad235f40dc808d221d17fe1f883f91f6d176670c81031aee16266b6831306520c8c19583211ac229dc6b7446b84b23a9437e807e86a335840dc881684e312b46bc82b71d4a113c1388d69011a0ccc6b38c011cd90cce6bc844f20e637cc6b783291ac214740dc93d684e30adc752827124de30046b34271889e39b47e9414785aa17d46c3411d87e22542082c1711ad902f639f814505a604146b4861b017a35cc2fd92931aca48746b5824d0056449c3be8d76820b1c6c9b18313066630446b040bd8ec239ea058c05f0056006c01680971aea12946b985f308ca4a5a032c3211ad9017e0328d7300be358c05884ab094a09c46bd40b1804600a40a280b11af6041405e8d7d0986038491b811d020a02c46bd835100ca35cc5ea8c23199a051c1cfc75f0e0601fa0a3c0651ae6308c0588d7b08d6017c6b1893d04e1047605e8d7d023a359c0588d7b004600a45ea9301199a09646b540bd873e04140588d7b0046017c6b181471ad644646bb846b15da358408e8d6706a202f40328d730bce3a246b7802917aa49241ee8c23199a12ec99c8e9704ae35d43ae8d650ee20a2c8908634873f04140588d7b0046017c6b181471ad644646bb80651ae604746b38351017a2f5467e414780ca35cc08e8d67016235ec082802300522f548d98ccd164e35da082c46b023a359c0588d7b00be358c5768d61017a04142b18d75011e051c1cf8d7d05ae35bc0dc90e0873f051c02f8d63016235ec2b18d7508d604746b380651ae62bb46b080bd0bce3a248768d6f0c360b3c6b4414781be11ac0588d7b15da358408280b3219a3a946bb8d6b0e460b2c16281471afa35a438e8763073d11ae0328d7315da358475f8d6c823b04741668d69011a02f41638d6b1d4a2bb46b0806305a635bc0dc87150ece0b546be80b11af60e7e02f8d6300ca35cc2b18e7b1ae9047602f8d63023a00c400e8023005200bc5f6824b049a17c492e4351804600a40a280e3219a038425a8d76816300bc0588d6706a20b4c7d180b11ace0d441698aed1ac206ec0328d730a3e017c6b180bd020a0e7c84b808d07c332fc6b4439f805e0f821a8c0b11ace00bc6b78351073e3a946b582c707c311ac1e3c5e104990e7e6b780651ae604145768d6106a222d438f80b11ace06ec28f8063017a425c15d8d69059a0e7a1a8c0b11ace1cbc6b58ea506262bb46b081bb005e093c751824a81630f1c6b580651ae60f846be85e70b122bb46b081bb0a3e017c6b180bd028a0d4404680b11a8a35a474483131ade35b41ec8367077916260328d7315da358408282c5059235a46b783170e7222d21a8c3c71ad62ffc1a843e1878e35ac5768d61037601946b9851f017a041416585ff20fe0e7e02f8d63005e02341cf8d68878f0f1c5f8417d8bce30040be43c79d4a2bb46b081bb00ca35cc28f805f1ac602f4017825902fa179c6be8351011a35a4168839f830e09e21a8caed1ac202f40dd80651ae6147c082907e82fb470c9af843680bf01946b98aed1ac202f404583e11ad63a9402f8d7b0956344202fc05f1afa01946b9817d093e099e3258d7682fb017c6be82671ade1b6c1f08d6b02fa05147528aed1ac206cc0458063017a0414386872906a20c4c75083c686a3022c1cf8d6715da35840d983e11ad63a941a885e100ca35cc05e8105212e35b483c851d04b235e40b98ccc84cf0f846b5839f1ace2bb46b0831704cd0f8602f8d7d073e359c5768d610366022c0328d73017a04140118029028a0b2c2ff83e101c2040c6bb849f1ada34443788d7b06260c5c6a68d6e87c3017c6be8aed1ac206cc04580651ae6018c05e849b097a130c25b87151aea35ec6bb875f0b110d4602f8d7d15da35840d9808b00ca35cc03180bd1ad63a941f087150ebe0d4425e84c3096e35d46bd8d770b130fbc28f8c2308610d460328d7315da35840a2805f1afa35ac0be8351073e359c18b8d6f0bb235ec28f80290046038475281b3017a022c03183e10e2a1dd47e086c90b111766014802322a203821f0caed1ac20e7c6b38351062e35bc6b5817d00be)) (q (ReplayFast.packedGroup 6 0x18405e82af05aa0b341698d7d1ad235bc04681471aee128c01b8d73089a08146b281fd0c6e00242f086390c6a1b2c30d8d7b1aea489c1f490931ae100265ea8ccd00ca3a9405e82af05aa35f41668d69028e35dc01b8d73089a08146b282db0012128c0468d6d06661adc9a18618806f00240a38d77017a037c80085fb1ae248040e94009817a0b546be8065028e35dc1668d69011a0b4c6b782af01a23a945ea8ccd088608146b2815f001209c46b940098886128c7528bd5199a00242f08df3036207f40368bd5199a017c01b803f006a35c420a822e801307ec004415f80ca02f415782cd1ad2051c6bb808d04e235cc116815e84e317ec21786eb1af5057e6b88bd5199a01946b68ea5017a0b546be82cd1ad20b4c22182051aca051c6bb84a301be018421483eb0902057c6f983290656358430290910862147c6bd86df223d057e5ea8ccd00c217843bc815f212218146b04147817a0b346b482d51afa01947528bd5199a051c22182051aca35b4232847b08e235cc6bc8d711d6e09c2124c4651ae5081601e825b00f61c043a78e2a828f051c86b8d72828f051c102936b1ae9081605e82cd1ad20b546be8147095a0b4c6b780651d4a2f546668061040a0b946b2422d97aa333412d8d65040b07f4913414797aa33346b88449028e02f41668d6900ca0b6c1028df31c6a3592102cbd5199a35c4224803f028e02f416a8d7d095a0b346b4808d05a635bc1578065040a096c6b28d6d02e209c2102cea517aa33340d8cc750e1d051e05e82d51afa12b41668d69011a0b4c6b782af00ca3a945ea8ccd0bc209240d88d7526d635c401f83eb0892051c8da41b19afa35a404682db17aa333430d83ef028e271c2248d71244e3594151827d1301051e2f084ad1d4a2f54666806104b635946b692271ae2112475b84331af242440af87590372358205ec06d00ca3a945ea8ccd00c205145f681471aee420c6ba808f036235cc05e84a507de096c3258d651ada35f492f90731c6e0ca4190832b056e17842f88d6f1ac219f40dc8759212210cc3c38443089e11246bd8d791ae232ac35b8d2a8363051c6bb806d028a12cc070802d0bf644d205ec1471aee01b40a280bd1af612d467380e11ad2192c21a40bd828e35dc0328bd5199a02f4227864b1af235f439082b707de12940478ea517aa3334030805f028a1d6484881b10f0e1cac21b41b1856e3a945ea8ccd00c2470437c85e11fdd02f6252808f028e35dc0328ea517aa33343258d7d056e02f4376870f0bc200f492f8d64817b2f5466681bd1ade02f482f414780ca2f546668bed036235cc24f81470bc217d42fc85f11afa0adc0fd800904b635946b6863720e638dc19486391ade0c846b086cb0cfa06e46bd86f50abe35d2004cea517aa333439a8037001200fc01e87791ae235943ae85dd03fa1d3c87d822c83f72f5466686f90eaa125a0a3c1b11ae6019416d8bd5199a051492f8d65007a096c39a87010e9e310412682051b0d01966b58065197235dc0a38d67058e06c62fd870c828f32e46bb8d6b00ca01bc0a2857b028e128c24e8d7d1aea0b2c04b80e0828f35ac6238d6b0362051c6b482b9197235dc8668bd5199a01840fd808d0eb21cdc6a983130af60194037805f028a0aac6ba809701c20b2439c8d6e855735ac0d881471ad20ae465c8d77219a2f546668061055607ee2bd81471ad207ec6b68d6b00ca01bc0d88145018243bc16483d901c2193417980971afa09ec6ba861b183915ee0a38d6905722f546668d6d197235dc8668d6b00ca06c4030849b097e12e42608d7b1aea35f4155815703763582155c61b011a36020a3cbd5199a051c6b682571aca35ac1f282aa828f32e46bb90cd1ad6019403781b1028a35b42bd90eb028e126c25f84b9098235946bd8d751afa023c94d82c120b21d122bdcd6d197235dc8668d6b00ca01bc0d881451ad2023415c91fb0e6e416439e857b01c2126c25f8d7b0e8b055c93f8d608af735a404b87dd0af635d239ecd69011a43345ea8ccd00c20b2c1648d7d1ade43bc887457b8be610d66be861b0fbd051e65c8d771ad60194037814521d633a425c8fb680cb195c0328d7317aa33340a28d77086a35d40a38d69012a439c6b3864d1afa48e4160874b19d2095c6b241479ae606c46bb873d028e359c2bd9172828f35cc0d88bd5199a35dc21a8d7521b21d5c3b18065028a051c73d8d7c8e7b10d46ba8d7317aa33346bb844d00ca051439e8d67058e361c0a390e70c1e4df46be473d83622f5466690d90eae41f40fd82b90dea19346b68d7d21de432c16490c88e730c5c61c457b893e2f5466690cd00c235b41ec8d6f21de0c5c15d87371aa510d60328145012e439c6b38d771ae62f54666864d1afa0b043a582571aca10d41768e1d05e110d65ea8ccd0c9a35f46bb82c10e96095c6b2865317da0aac6b484351af615ec3638297208a40c22bdcbd5199a0b043a582571aca0aac6b484350aae35ea155c2c5258501966b981b117aa33345f6849b0e721b0436287450e8e193432b8d7d1aee1cf46b387ed27c60aac2fc860f0c1215ec6ba84bb1af610d46b48c1b00ca19f22bdcbd5199a1134866814521b242443b584d1091616646b8841d0af607ca39ec27b09362f5466682c10e96095c6b2828b1ad210d40fd873c8e972f5466690cd15e1) (q (ReplayFast.packedGroup 6 0x6ec6bd81b31ac62fb4375856106e5001e004800500fe1be439f8aed1ac206cc6b1800b0006359c01b8d6b01c6032c5ea8ccd00be05140068d69000e32ea006d24f03ca486a003c1f905c1001600580031ace001c5768d610012038c5ea8ccd00c241d4002803d0de235941898064800f02340458d69197e358a001c00b1ada0f6c5ea8ccd028a001c6b281f70012038c065800b001a000c37c906b047e0c4c39f80371ad60b846b4824115da3584008921b047a06cc6b14007801a002407180371ad602f41e493bf0007003400480e317aa333403b807f0006001a05ec0371ad600340058aed1ac200240658bd5199a05140088007036606ec6b18d7b246e01fc37c906b017a35cc5938d7d1b561b6c18983c320aa17f205ec00915da358491b81bb1af606cc6b1800d019a031c062805f017a180c6b840bd80b60fc401a81f5048217848a1407f80122bb46b09237037635ec0718bd5199a4d3403f8d711846115c6b98e751af1001e01b8d6b001a2bb46b0800901c603345ea8ccd00c21c2c3ac907524c61be439b800700fe0904221842b0bc210fc6b9401195da358400480e317aa3334046808b016e35a46b184cb0e7500360048bd5199a096478c400b95da358400480e3019a2f5466680611ade06e40068d6b020635dc0088d67062e46dc0058d64802300346b580111ade2f54666904d1aca00f400485d915da35840818d770372038c03090b126c6081c6b485f905761bf41fb400d80222f54666800d04b609640608d6503fa359a006c00901c62f546668aed1ac235bc0dc800d24aa359a006c01117aa3334006803d1aca01960fe80090196092a006caed1ac235bc0dc8bd5199a018400480e320ea00446b78aed1ac20024065808d000600346b480651aca07fc06080bd0df241ac0688e371acd034618b823e818300240658bd5199a09641258d66817b00240718bd500ee3332032c01115da35846b78bd5199a096c0328d67062e1ef2032cfcd002335bc0088d6700ca022c6b1808f1aea02346b48bed24de35b42f886a50642159433e406595da35840dc800901c6032c5ea8ccd00c21c2c3ac86f92122034403280bd1ad635c4060825b1aca4a4c92f8d730bc21c7a068d237001102f65768d6103722f5466680610012038c38586f9019a031c062805f17da01946b58d6d06420cac0588d65187e40046b940b183fa31e2032cbd50b123332008c31315da35846b781b90012038c0668bd5199a018492a91b704b235946b581031aee002e005870b0eb21bc437c8737000a00449a68079048e35c422685e1228635ca005c009020635dc5768d6101c62f54666808d001635a409f8ce91fce35c437f934c806f03fc004c0371ae602c400484bf233635ea004c0371ae62f5466680650012359c12c80b1017a35840dc8d6f028a01bc9188d6905663a9406886f90e0241ac3a791fb05c61dec2f0827b1aca411422040bd817a35dc01b8d7300ca00246b382b317aa333412c805f028a053418980d10df241ac12285e10bfd034605e8d77006e35cc5ea8ccd00ca00246b382591d4a030403f8d710886453a058c0bd1aee02c401b8d7300ca00246b382b317aa333412c8ea501a235c401f84530e1e08dc0478d5681a302c401b8d7300ca00246b382b317aa333412c8ea500c20fc40688759011e35d408285e1046e051e2218fe2820b00dc6b9808f1aea12e48a140d1806e35cc0688feb01a200dc6b984b91aea023c21e85e1020903465ea8ccd00ca00246b3844308d5030601f8453184d02f632580c1006e35cc0a380bd1aea35f401b8d730966051403780c102fa03449188d690c3600246b380b100ca0acc5ea8ccd04b239fc8fd417d817a35d40478105006e35cc06081478bc24e22082c0b100ca00246b382b317aa333412c8ea500c23caa068cd6f096605140de8d7b22ce16b43d38596818300dc12440bd806e03046b940b1817a02c46bb40bd817a35ec03280091ace0acc7528bd5199a096457683511ade00dc6b9806f094612746be8d75012e3f82058c0371ae602c46be84a91aea03062328fe2816302f46bd80650012359c1598ea517aa333412c8aed06a235bc01b8d7300de02c47f040bd80ca00246b382b31d4a2f54666825915da0d446b780371ae601bc0a284a1095e129c6bb8d7d1aea0b5c8414037806e030457680bc806f2f5466680650012359c12c82b3006e35dc0688ea50dce113c0828d7881a3179c06840bd806e35dc05e80d18c9635f205ec0bd0bc22f5466680650012359c6b080371aee0acc12c8ea5028a39b4256817d089e010c604851f1af235a46bd85a9096a165c91887a6817b01940048d6705662f5466682591d4a018405e8d7d0bce12b41ac8f2a817b099c01bc42900ca00246b382b317aa333412c8ea5028a2c9c1cf844d093e35f401b8d69012a0b44070806b1ac203443c480bc81a306e40a38d6e806f00246b38bd5199a019412c82b3093e3a9422686e70bc22c9c6be8429073e00dc6b782d701a2051c6b091810126358c0db8d7b02bf1b6c895414785ae05145f681b30376358c6bd809301c2192471785590d8d03460048d67011a127c5ea8ccd089a019415982591d4a02f603080bc806f00246b3808d093e2f54666844d00ca0acc12c8ea500c200dc05ec70b20bd00de0dc9172801301947528bd5199a) (ReplayFast.packedGroup 6 0x204c3554023909a10b4011814900d201ac090886f02ea149c2cf857d10460c7480986e0829304842a6878a804713c4216802710be008c753886f00d61922011c84d004e10b442f84f1088601ac0348023115605d43a681490316078c9a88d371bb613943c2485f8a4e477c455854d241e21ba06bc06d00d603568098338818f213406b80d506260e441e280c68f33226c72f464983c61d32216c42d00d601b419c8383079a2132216c6490086203c0358069085a05d2324c043004e4b84407868d20910366063806f00da4d9418b851d1e05031e03586491cb214747b2402780da01ac06385d926aa1ff45ba8fdb0aa2031c035806d0bb24d543fe8b7500863f6c06c802710560e642a5813b214e15f43cc848917710f3e5c78ece818f213406b80d50c2e031c1e283cf0c1a217c1c892e290bf010c036887724221f12324c06f00da01ac42f43cf8c2e0f3a102c69d0d71031e7ed869b0cfe03540638019004a184c2a7813b0afa0814279864d0c9207cc11790f1242a0de4156485fa6ca398a42dc06d00d220ca426c84d10be183c42d4b8f8bce3b6242fd03d109a185c42f48bf84b63462165c375074e3b5c16548138d161a34409478b80d21e2a39bc2cf0e6d0d6e7ac88bf06b60ab25b0cf6f1bb612447bf4b278c363d02580c0931f652bee062808495e309f46ce4a77809a29dc04280cb24be07f4868400fa7ae003c60b4aed8112023c6c94ad986ee0daa53bc61514ed2b5633e87a189de13b401a42418f4209046c284911ce52b4e296853713b52a6e0e181f294ef013488643e98dc20fa42da4a739a721bbc2ef478d86921a7c3c64a6b80a608ba4a8c4db0cb1061e0938310823f061c277811e924f0254693491f8a36042a48dc44d1b6d23a60728e6c918b16e410e85d0916b0dd41b5485786ca1bb240bc5390a6e288a3f6c21f21351f7e26186588fbb41c400147c98dbe4c0437042b1811a0ac43ac478f811a02246e1445986fe1e3c4b0861508b224da3c7c37f0f1d11661bf845912862d9c4a7445986fe11641bb891d1ffe429a3dec6a30b1a1b823c8c23f0c0d116622c837f0c1225843c7c377123a0be447c821d061511661bf896708b20dfc1bb90a7123911661bf895906fe253c09091f30a9224dc36284e70a26101429384588f1326a4569478781f2441a3beced51e8a0954781477b838608123bcc09105451dd697683c28ee30acc07793a704b235623b3c6c5096640e23b1c24d24de0b1c151475d8062008409b474d8032008c034874c8eaf1aa41a6475381620b4c2ec4751923e049c56c474f80b61774899474d826e05d23a5c38507991d1e7d28b888e8b0e1485642e18cf20b823a0d3d30b96062239fc6c50d861cf68d685de8c9f246c0938ad48a431484327473b92662d549958b488e7311f432c47378cea19bc33d9062822f045c7684735848a15b2395c39b214904ce0978133006910be2b9842e87d304041f443338d1e0cca390c691232918de01786368af719ac2bd420780d2081a38fc49f20a10a4e14990108e2703ec610470d81ca4dba380c2ed22451bd628c8ee68c6b189c31a46ed8ae6476a375c0891b1d1b9e07b91b88cc7128c5b046398c4a215a31bc01d262118d61bd932c8c0b15d44934603845608bc0ff938e8bff03cc8dc45fd88b645522fcc0f319dd042e0d9810a814309fc05045f180aa0fcc21045eb839248c22ecc6731abd17260de86cb0e2501960328741089e112c2238d4a80cb01942e4845508a2353a2e4cf9b08ae3522032c0651f3916267138f748af719c433c813e89970b4c12844b984960ab2254c57519ed129e3139196892f16e411c85ec88d719ec3398e0b0ac2368a21bc63b1c5910d62c991888867464c8b5850e885f480c9b591da882b1a7481443f78d0247fa1f4c4b700090f863b8863487b31a0c90543c787724a42032c0651f5101fe1bd807e873f3cc46ef827f1e8d0dce044806101ca3ed21a8c2551fe10cce2de862d0bd50a2604f8288865b172413c432b855a0a8c1bb938a864316cc85f42e5a0060ff2171c9750c2618345129319144d0b8619e833f05a61cba166c2d304a5091e12386e085970e9c1238e0a8577087415542b99dea111c77942ab8cc6173a138c1cf0b2d099e1c590a4849708ac1178627218909262fa92cc848f0f9c98086de848b06240e5856684831e847344099813209fc3f4423f87fa3faa11ec2d322ed08de93582370816270a11bc41124d508b607980ac840f03e44204205a2721b8205ac7570df610c405a807883f70e141cd8b0083a711948aa41b180c21f220bec1c303e6032c1de4145818a033c0f9400b86f6002a09fc3fd087904165338a7281c7087418840d18d421a6c30c40c1812e12ec92340bd8d860f9a058c6730cf60cf203fc2ed07cd01963a084531aa1017e2c7931c806f09ec0d740118a4e2312004c379001100362969302801347a40048a9a8017189c9c940099d763eaa003c1d10b2d001616b924a8007000c00480ff171e35aa001c0090006329c91b40038016000c6b38005182600245ea8ccd209e359412d8f18800b001403f87010e9e1be43aa8aed1ac206cc6b1800b0006359c01b8d6b000e0cb419a800d1ae600446b283e10012038c7154011801248dc06580c7018a017c5f681fd016235c41e3871e801b002491b8aed1ac2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3472493c927125f24bc246848b1ba524be7b584911bad249e6ec8f7d091e3db2474c5910dc10b8e287812125660b8a210ce4f0841238e10f897491ab218c19f48cba00608fa3c8c6770cf61e42462c21f145507c60f88872901f164c371465d90e61b7a0a4c9370a5a24ba006c00d166a0aec4de400d801a052432e927716911976407852906ab0aec4df4149801a19740a488c511964c643068354919723b411b8fa6918b2cfc67c930e8293003432e867f0952052200cc019124d230e00c8b009157006456a47a180321e82165c01905951f2600c87c88267006409945eb803217aa123c019048d030600c80c08b8f00642e3405f8032017a453c0192105001600c80048e23006438844878032121a452c0191e4d226e00c925c912b00648ee40d38032034a43fc019272921f600c938690f700647fb43ad80320eb243bc019210121ce00c91c890df0064980486b803238e21d2c0190749218e00c92a890bf006472a48418032210242dc01921d5213600c9248908b0064918482d803248ea415c0191d21208e00c90e88fc300648df41e78032079a3eac01923650bc600c82f081c300640704035803200d23e6c0191f851cee5418a4f169519760068f510cba20ac006c00d02921cec2c6801909e63d5c1db81ed2392419c43e473b801a078c67c8399027720c4542400d83c6003409d873b16891ec64188a8a8e770c74989400d83c61cec447800d125d15fe433857e8e77078c3ea45a38b1a41da0c3c21f030d05260a48b350f9a20644de41498b461ec42d181490ae24a94407423184224a3a0a4c1490462168c39d880f254a1ec68338b428e771a6c21a867f0b1a1b8445c86af0392062427787408d5f16349a992fd0ad5168e59f81490b462d24270852904621aba2d1c69b0ae2153c160423182921f341188b3503c215d48fc8a1f15ee2ce44de821b05ba168a118c1e1029215d43e6873b04621ec42ba91f90fc24a948f58b428fc34a9451047db8a5213e23d8c57523f2288c5a689c10436345a39dd1f915fa28945a989c305fb0b7410c85a28463006434d858d24e208c20a4c14916760bf45998f510f610bf62c6857111722cdc505902714fe149c35182c0829305247a882fc8d5f33e427d42fd85fa1f848338b5c829307bc0a444f59aba3654056414989ea052439d8f510cbb104427c865d0d5e1f6a1aacb4b254a2d020a4c4f50faa1f3417c882306aa1a8c0a443558ae2163406c86e10c560e0c9758e4306a905269438149001a24da3eacb55167e33e489844f58faa20ac4168f51082213d2416c7d5105615d4313837f0d8e10747a88553082232ba415cb55103b2d2496d8b3e8fab1f342c6927111720bf440e88670faa00643518230903b0064938858d0cd208c23eac81d0faa2bfc0068af88fab208c1328fbf0faa2a2a411cb5d001a2d0a40eca2b144e282c50042fd85fa2d5227ac81d09f213fc10f84f4903b28ac51192db1441204e8d1856a901f104444f8b4c8fc31abc32d8e6a8fb72d3c9528b448fab003454047cd959a0aec4cf47c58b72462a3d8c59f0afa409c45c8b368f1709e49c582cf0dbd0bf617e8b3e8d6b1a2c59f4513a0d20aa21f4c12714e6000a057c0af0fee0144289438f86f24b0218ecb3b08222d5218cc1f524510b0600c858d24e20fa406c4149950224bc8328b3082774e9459d40d98b1a1b72021d0bf0cb1008e9a981db0f45006601180190696008c00c87c5027615f418e882300861ae48158f57074e154441587d5214d01b616088e8804b0fac7e24019804a1f14437801925b61f32034cf771e06179c7c340258fc2006600c92e1003234043e2882c803300643e28023004a0d142b9857501b2052440e889520ca1ec2012c0190f8a008c41192ad004a22ac40e80690ae60362034c02303c201a43d8854920ca2252012c02310464ab440986ab0046208c956886f0a4e14c435a878a80331f1400c802500da1854117831910b501b60368549118501b6011806d07b60e3a036c06d0046216c1ee838f8f8a0364437831d10460e3c370431980460f74326865307c619a436f8822847709545ec40d9a6a20c62036c019004a08a4011837b003200948d7823a80d7383467082571c0101a6011806d00d601a498f8e5f07ba0362055c86701551f160f780228eaf15cc8f8474d84ae3922216c3791ced031e1c1902e80df41ac37c8862804f18a48cb402380de10b40118757114d008e0118027069210b43a680c70a9a208c67687c5207a232c40c884480df10b40118027069201bc3e2c7e1207a1f6a037c06f0e9a229498c806f085a229a037c757004e008c037886f0e9a0d2498c92db119501be3a680c70046009c1a4806f00d2135c24084050eae40f446288ca8eaf10b401180270692286446a474d8c2a031a324c37f054910b630780c780861f14216821d10e6182401180270692031a216c023004e0d2402180c70c1221cc947887a818f010c970903d10ed009e0638043004e21fc40780430032009443592b100461adc02187c500de01b403586130c1a21cc43b821d04723ab472b8e3c81af11ec32c40d5816601e2063d1150045009e3ab8023909a01b403580d50046204c3564023804610b401388950a921e2c09088ab018e035c418881c81af048467690a71089031e013884d11c6031c06b881c8293) (ReplayFast.packedGroup 6 0x346e06f82529a33070421947678ece10fa680cd1b1a32340268dcf8b1a7a113c7c74d1988aa111c69f4d1795d6099452a4d119f2e34447c6844b1f15344622384511f2533161fe8fe51f411eae3d587a10ad12b8606f92e695872e145c0862d1711100e33986710805299e33d8cc4820b2b84082839b14ce2b0a687cd0f0896115c6aa4d0f9ab6113c7d64b19881a2a4217dc2fb05492b06206840b16f5299658c8ac107160e445324d0589da100a680cd4308923e5245ecbb70b022e8a445c88b113222f429488ac99fb42bc2b44cf98c4a177a173c2e70f5933be2ee861899bf39747b183171e01088e1118cef0892114c7c942239f1a34f42268f8a841308241118e2899bb337412a8cde884700c42114ced99da270267bc6250b8a177a677cd3f088a3502676c581139522fe45f8d1299b7412c93683e68cc3336c3304ce99e2e3c4c2228f1a99cf008421e48bf9dfa11347804611917e184468782591d9122fe77b88bf1d61338620e806498f310741a04077856601da5ffcbff13a52c9e1d5871085cf0b9c12c8c7885cf3c8c5938f4680ef03ac12c82e7211201da666c28b204516267f58064868316241a08f891a69332e6658d35089634c2665c44f2579331633c8402997f459c92184f28cc319847b74cbb8d2243521a0c341088a34ba623c0df2129198669b84491eed13e620785cd0cc213e2357c5b91cd504d620d81350ead168e47486a30ae2168c2c680d9102612f424486af00620622547c6a301b1226e2738c0107e615b22e3d21f0b8e226a296c25b12750c1e29686ad0c120c1a51ac2d50dbd14b673e8a35188e078c35886ad0d16197c2969287151d311e51a85470aee479c0908c46946b39f435686b1060e183c7dc4905920a049c51a4c478a2a10146234cb996ae23da655c6271c7d329e33a938b065e1b7a650c6c50d86387a64cc6a918fb18547a84c799a6634ec30d8d1e98eb03b403c4c578ae62172600c4e7262e22ba5abc21d219d2bb670c92cd0cb128be70c8251259a4cd205cc2591801028607280a0816f02e405b40bf83fa02fa31bc0310c6d1cde0068b5686c7022c576432f86c61cda08bc32f022d0d4615983509277018483a41b181d606c204cc2db013102de05b8d44817f007c05f47a389ce1e8a49cc0f3272d14ee29d8f0c914b43cc4524817837e1f8229dd2d1102e14ec5174537927614dc49c47918ce61e425a6c62707b1273e5a6848901ba481c4e7482d876e0ed4416477b8ef61b82623c6ad0cb61a2c34685cd15393116018848898831a344c7490b82421d5a296c90b0a5a2432600c2b323992ee634686891559240629b8900830b06145dc4b1186f6189c60087008e5b0d942b54315862a1cb254fcb1122f516462c886e2860f1a2454f411f860e047a2e4c4af0b9130fe2a492028a4713842914a9f8d161a3454f4c3998020a92614c68310b9309e07982a898472d348f94c218722272a02fcc130d4623a402f4c1d902a45a436e4c1b81ea45d260bc6a3068a0cea609c3b90c864a42569c0cb237129be5698a6e982304cc9a2493ba5e224ea604d03106c9301e8e9901e980344ec1544bff9ff6277a5fac2c726f12fc606680dd03e523a635183bb11d12fb6809842c97ab098c5d54bb98f4215ba5c7c5710d8d2dd65ca8ba9241e2dda058c0b10e5d273e45784bb169923ce47989ce969b139c2b987358e6a043c2b64b4b92c6027c52b4b438d8a1cd259cc0c920692cc61dd83b915a92c0634184e70cf92be6010848895ab134c26c80e0957f159c35e867c9507441419d4a8182e2056419f4a6f939a14c44e7432d859e0cb252fc3b901c10ec61d783b101c1280627684ef0912423c2b549a98b2e072c2b6492d854a29ac1544875a71a143a3e5c1d101c11ec644984c31c5900160f68004858315c416042478752091a3c4c4e120490b8e9098a2483f700c48474149829224b209dc13b14de04ec0fd8abe82771e241c289a91519008e9328276801b008c006878d0046003434187b10ae62174273854b23e60484171813a8f63008c006878d001a008c34d843506d215cc27386830a96480c3d18e4f091215b21b4c5951eae07244574305874e0dd43518893060a38b2011c02316aa2d743e5928e860b0da4704402380462a0443a8023001a1ec450085730609280650084e70ae6297a182c4e706092a061d4873a918b1a0c728487590ea008c00684e710fe15cc1828a848f63002c00640239502008c5aa800d0f622d3c40e8a2b118a422c54583b320ee4a442be862b16ba1684975848b247920763138b1c8f632204541881d02421a8c3d84a83a68a19cc40e4a8180461efe3df8b549447426c56847bf95a220644e4402380461efa43cc4a7035d08fe25f823e903b076c40e473b8f4e1862011c02310f240f439d92db15020f3239dce7d0e7521e6011800d0d6a40f443c87a70766288a43cc57703b61a0c42e8a2710f2297c339881d871a017a011c0230f7f2bf49cc89aa804720740068023207a1efc9cc90a71506048445c91f30afa2704293859e95072d2c96d8b408f7f2b3c3df83cc903b2074011c00d0a8e008a540c7bf1681091e3518345048d293e3f082a294474db435646b58d6a1ab23e6c7cd0a1d008e2bb84e7004528865688aff070a2a2a50fc0cb1fb1282e2a381f292eb07940ea80190306)) (q (ReplayFast.packedGroup 6 0x3faa685c0531b5244a474c92c099eb032c06483bc8be717cc9214cf38c260032678c71b0eaa147c25593d50e651d363a68cf519e2095468a851d19e533c6685851d19e133d6459825b04b2398260ec1c3038a3d5a4c4cf1704aa3b921fec3fd18391d36715851d1c821d3467a4987930e262211ed00b047a13ca718d3631c320a8a211c01d084538be06591789bdb37b477282831ea538ae68a8ec29c53132c966900a9c4f459c92186dc9c3f10f47bb45cb8606172a67ec57519f9237e77e84ab1e090b9e04b80950fca0b9c46f4e1ba3c242ec1544d939c362c32675cceb1b25387649b82891455386e5b38b169bff4e2421f92432595364e4e489d71ace278a144c2dd0511362e3f082ac80bb01742ef4d7786f60f7461345c58c52171411285de984f309c61c4d738b0204f205fc62526ba02fc1264929943a090c6c189289abf459c9b0843d07f6159a6a2cb59173e2d9c5c04d1d8a5e257e26687f89243139c341892112bd2356026815d11a9017602e88949973258c0938b7c966f07f459b4ca7829e0ce262dc17706ee255a620c96b024e2e1259ecb81024e259a4dfc12713ad241e51b8127120d24c62948535137d1e264988b3d0f122cca058c69f0cfe02c419c47dd80061f741418e1a985318b43664c1785fe0e849de4c018fc20aa25fac21f0b9d2ee629a8ff8960b1a8c58246a988221aa25b8cd45179522f645e8bcc969735dc0ba4b37a50a49b432c4b1183d60612582c3b31c611de604a877894df0d346bc490192022dc2527d39914dd08b61168cb4923700cc8c645cd83c2173248ac22b01ad226e65c8914911f049c47b47ab943204d406b85cd0f56223c81d8b9b079a0e0c35687a71a39223e58992db16351eae1838a192076173409a85a317351cee6b988388cb715dc61445cd8cb6479c2e68121080a1d5a32dc3072732196c35885a314dd196e9cc903b111d1736356865b0b991aa62068b368d1b2104527465f8aea1eaa105c20b194d17262b9889a896f15cc600432d84b20cb2008c0111ea10b0e16185c8830b0bb458840cf819e061221bc3a9182d0c161828ff2865b127c48d422d889232ba0eecbf50685035e0f08437045a18d406b88930f62304c6c940d781ae310435640d7a73208b421b87010c6a0a9c25b80d72716007c0f5906e81af1aa409a81dd0e024d8c31a84b70f0203dc0e9832d0d520774380936305da189c06b861100162a7a196c7a7065a49ea0eec83703ba20dc17686270f02254426a84d7075a1cea25bc3a704da39143f08641096e1e0221bc22d0cbe1a3421b9399273640f44bf468d8cbe4e649cd8e7d12e1197e116813503de1a3421b8d5f0d5a197c3448b9714a11a3609a822d160a1a3473e89928d1b04d4356868d2702426c5344b05874e1e9c5dc86ac845b08b481d8b051b1627b2582c1352732316c5d7422d83d208b2447cb050d5908b61168b4b111e40ec9cc88fb1b6f49144ec488f845a40ec0f4813512c62d2c4478b7c9b174b6c4f24c5ba5b62e6a5a6cbe7191a096c62d4b4b86f62d322cbcebb0b2d29ce1d08db6845b08b481d939b27322612116c1e1026a29cc81d8b4b14ae27d410c822d068a3672539cd8b026a40ec5394d8ba07637fc9cd8d8a9bff40ec09a8d039566253452b4a73930a4e6c4fa473fa0063ff231bc37d258104d63048615026914e620b841b2512218c31b8895160104d66818539060e29cc35193230c6e4a2409a88950e7e2c0420b88629a07340c6ff4a7394e614e2681c1e30a731ac429386f70a720c1c6818c229c1b106c20b85010d461a0443185d50cf9340e351868105fe1c24273910b1602340c6b285c30836382a6b9c0511ae5382e09987568d1713848cf45398c2a1ac4356868b0d122d0429c8b649c032fc44154dff8d523d443584ddb81be40da6e1c8b31a2a342a170c67705c136de1a2807e9847308c8f9920307e6273a539c6a9092504460888a729b474f249ad85689b2b3fd467b4d93838a1f823efc5970c021f7a6c7c3a12651361e1ba83a107cd07c676a8d3704b63d120eec1dd03e10c5606e81890add04ee082813b08560c526c2cda123520a8a6c0c6c5055935f60e580e09af73b2c77c82551e7535e60ba81c1029935de07c933e9aeb11d42a94d7385f645d4065827895a72b4c13c4d718c2a124a6b7d26f106535b62b885689ad73ccc7654d698c9601926b3c40b1ff11ee604886110f71359644a88aa8f73373c3dc423f8c7622e493d860f047d297e1dd8a5e9ac744a49c745898b12003206bc0d70c3112de25b84b50dc5349647c809f130534564598d1504aa34926b0cae715ae14a456f47f389c21fca6afc9e725b6277230fc26524ce49e430f4d5b8c76183c81f4d59a4ca1e2a322c3ab0c89355e31380cb05d20b3c61c4d55946e290c2948a4c98831a2c6204d4d9a9a2a5a6a9d2bb16f535366a68aa09aa3027c5214b71a49a2dc26a7cba3176e14a45c24d4d8a522aa26a5ca6f13d6278c29489d68207040c26e4d4992b2250c294894e9a8b47dc5af4d438e6a122481880dd240e15a2695cb69170210ac59d431d95820c7239fc6c30e7e177c04988949a2f2e645bd920f175928d668b8bc0859b2e7c5c085291765094e12982cd14693116622908e84673f2411986de82ff16540bf4d278fba37fa68ec68b0d122e52529ca531845) (q (ReplayFast.packedGroup 6 0x459490145fd82623c0c2fe8f0108961414520cca706a914160989203088604c478185fd1e0213c4577850508f2117c6898efd177a36c45209174977b2ef4653c51d156d2ef638686ff0e621be438d8bc70a7a3bfc2cd8f05029e158c5de8e4a98af07143a180e10c8a07ca098c5091df617f47808aef0262308e8ba89f68bfb17f477d8c231dfe2bbc09891751877123c6d84c2395de12c426e8e710bfa149c90145fd88e217f2610d3b30a8117f657785fd1dfa1424781850b00b231948e98e2f253a229c7828eff0a32454c6d48db1178e2f2e0428d12978f113c14e4bbd82163a1246cc44f0a3a0a7687a870c852b09ec13f82831dde0b0475442938792344c076808b18ca0a5446c83e31df23bc478e82b51dde3c8441985dd05250a5602a8aef21b63aa48ce829d052a3bc441990531ddd2ece0ac8e4a973f12341f98efe82a314740a88e4a9703124477d4b598bba20ca59ec4911e012ca62468db095df040478080f31b6229640808f01019a12447038efa956f053c7254a59891a3bfa4fbc4911b61259e2458efe91af192c78348d38ac63a123ebc48f1dfd1ef634d84f322ee1b7a264c37905fe060c94c8370871f08941138d64870f0c1c5968abb070a2bca166c2cd16520e1c577838f12ce13243de8b81167a3e940bb87d710622ada3ebd013254516462c884c88f7b1a0c264838718ae2bba267c577272113264fb8a59059a42dc594438f870e2bbc26481af0c4e2f1c43c8b81071e1a048338bbc871f0e1c1c78aee89932e7c1c1838715de0b34594902f085a19ec55b87d707222f2a1c3c2cd16520e1c3a58ab68713149c61143878f7a09ec46b8bcb059a2ca446983590b222ecc1e683d307060e1c1c48f990afa168426684c9099e2d643a4861510322ef260bd09b04220f2c8b082db04c619223decc1714b1164631382cd16522e7c1c185910c561ef41bb8c2117960e4455b82ff178e0dac131922d177a1a045c74c218f7a189c1bb8b9f070616343708669171d1ef65cf8383059a2ca4577838507162adc3de8bca8b232e7c1c182cd16521644577838507162adc9488bca973f0b341e68b2891af0b348558b288b23189c1bb88d7002a2e3a1dbc3b70b21235e313837707b2196426b8d44859b0b3431382ed03de07640f58bb31842196446b8873179618ac3908b9e984307bc5d989f7098e2f1c1438bbd0c2a2d645cf852f0b490d4e13682a8859b29641668ab7129a27da166c1e106a629641668aef182f0be460b4353859a2bbc17c8345162201fc131838306a50e867ac8c1304161ec4449878b04660d0c0e781ff0fc218d2166c3451c120e849378ca71c1249bc6c38ccd074207bc19c89f702b2055492b91f30599305e5cb89f6922f30844c5489999c200323dac917024e2a5a3a6c74d0c21082600d80290f6a226409b812704111f2e25a87ca8c93189c32447dd8fba349a3a3c74712dd2d6e76c8f470506377a5a3cd8d168b27cc10c8a5496831a7c1a38c17202d2cfe13383548ee31dc403f435586aa2cfc5a38b410c2640f45a24b478c1200345a3903b0c1a2d12531cd071d86113c764482181f23f5210bc0430c2618543048483042e04d45af8b590c422d722f2c2271149085e41082110c2a010c309849314c627245ad82ff126e17945158e1d1756085c57f4b5b8c2618545318211219e2a2a567c7b71811298e0218a218c12185435645e58bca4a82410c6150c2618243c48acf207a2b423c4c21121351ab6356903b0d122d6a3b8c1eb06991b561138225006917962b183648a6f041c73741dd8ce219e40ee92dc880314dc6a443ff9372269c1c589fe86a33b4c69a8f011eea3e0c12b930c8453278c29789ea8447185431282230bbe3f3c8d486588447421c7eb86588087025c312868125f60d44019803107e610041ff86150bbe088c309857d09764cf42ab85950b1a4adc13d885d1046010c3c392910c961e9c609925f04520ce40ac8c231ea234dc7bf8f451e061dc47b7422982c605c43ab80651ea2167c3c44043861219f436a8042844718942ef85e5044a18541a883ff00623e6437186e106ca192c9c5864d0d0a4adc11182a7220e4e3c0648c3a844718943098229069a0c1c1b2861525f6088c1a08a2084530dec61342238c4a177c3048df306ca184c30a92fb044608a466c882114c609645ac8b411e963d3428c86aa99b30c1c4e44a638422208411c909b14c520867848f0b09223be46d9834d03d644ea1a8c35109111796822933d06a340c425e86e2845334f401080330c4a177c1a886e30452192c6a08491256e20821a8d2fb1a7a189430985df0c2a124c1a885e5104302a466c45e59a7a12446a0864b1a8e34fc30986090bca0c8468045e58de6179481d8b5a8bcb179435646f396b22d7c3168b5c86a30334258913b1a82124466c4255856609546fc41f783ee0d4412a93a88d871bcc9e88219143508f6124823c844308845184275835e09d2036cef91a5a3d7c6e8806d1ecd0b060f181af266d0a7e8ec82c082671b146af8aa1156e2a2c215899906f60d341bf86c30c320a7c0998ecf10423bf471886e715d9208612b82551a6246a479f413395422adc215837b069a266414f86c3104217142ef8f690b86102c54b813319410a7e14b829f1be6177479f8dd51dfa3da412c84911a62421c7ba48cb9196) (ReplayFast.packedGroup 6 0x502059c0e90316043c74280b31e0a06dc0288e0f02123c0c8a287170e4e05ea074c0a11b6206940248aef20dd02ae0508db1034a0124577906f01663c147818efd0a3206940288e0f021e3a14084818b01563bec0868f0101d207a20d2c0b31e0a02846d88f030906319468981a5037e03ac7808ef125f645bc77e844f03ae06a40d3865483af14640288e0f0dce1eac77d84f718421bd2059c0b3004240c2059d35b1df60144707810f1d0a04240508db11e062bbc837818b228a1c5c393817b016606cc38c8e4b02a30554689410f82a202846d88199014236c4241810f1e020a9c0dfcd1301da0692087c0a11b622bbc25881bf0316043a0dfc1bf0aba01448f98aef014236c47818e0f03ae41bc6ae86e72276007477d87ab031213dc4a18377084d075e0508147833236c2050cf03012e0a5468981471dfa113c38680a1052a120c0eb81518ac63c120a3c483052a075c7828d13028e054214ac29507f23f2c14a8397167a3bea1cbcaef18190a5602882951df6043402042959dfa3c0c0aa8e4b0a3a01447078447052a12441cb8041253e12b446b439789ee1d6c39885a10a790a567ef8fe90de9075e68980e5034b3c0c77f80511c1e344c01d81a518be3c020d2c0511c1e344c01d8aef0962069426e844300f21be43aa936b1e063bec37a92fb1df906962588d131c0e3c0c0288e0f00763bec22a80790df21d5437a81a51df906ae87a8078832f13742bb841c82830fcc8cc40e98896051c77e40419e022e047808a5901d20fc40a08f031e0201447078041032e3c142cd84a122fe344c02784612331065e074814715de065c0a8c09703ae1c32074c1411e0203a40288e0f0082123477f83f320623c0477e849f1e06112c782859b22fe1344689876919e2055472541419e022e040a08aef08ee4cfa0a0cf011a26124477d81410e1a1be42468eff012e054477e81ab1e0a075e2b180a181423a120d5ccf11765054622e8fe282833c0445f814714b102860288e0f031a042437c86fb0e4e1c14050817a826f12c423d832081430144707818d15de06dc0da8f051df212ec420882b014104c65779155253a4d5a087caf920dd04361f9804f08e64662055c6f52322451202cc9671e01014602880591df604340558efd0966043c7f580ab1dfa01640a0805102620fec904875c821f135c098410d98463c02085c48b1e0102ae02c8efb02823c0c0988599088e02ac278814f1c9614749b8876f0eaa1c6c678893d02163c144698efe815702ac78084290262053c725810d0b5a237a086c05102823c0c02c8efb088e04c42cc851d22da1d6c7f387310216150c74287ab021e34e2055c05901563bea02cc1511e0206ac77e81411e063f3c689844f028205447808fcf1a2601443738db103563bf402c8f030e1a1be437f871b0e62075c2788137021a043c7258e850a3a042a0ebc1411e0604c42cc9371156d05460d58efd02a20a540a08f030896016402881310b32058468981d71b621c3421286ff0e6217743d58ca70a850a560288aef07e63bfc8dc8b2882a313c477e81511a260504781844b03ae2ef46d841519dfa0504781844b02a207a623c8354835706ac21c8f008357075c6d8848d0355075e577805122e905060a081d71e0202ac77d850901563bec0288aef23724d1c5cf8db083af16cc09841418a9a04c2055cc2300a3319409881411b622bbc02880aa832f303468940a19dde0284778414182c2050477d818b0262065c0eb81e91d0a2adc0d982950b5a16cc7828f03123e1c743949376852b344c072806101123c0414a8179093e127477e8eff08be3f8a14acf011a261be4246870d1dfe110c7f188be82f306cc38d87270e1641b40bc82af072e0c4c1a783bd1df106b678382b71de1050609881411e0612442d98f0082832adc0a0851d1dfa04c4248848f1e023bfc0d2c4d71fc5050609881a50eb6050477e848f03574bec77f41a59fce042c0cb8e84828339e437a8f010b5a3c12098c131031605042828443034a36c423e86571a263bc414a8784834b04c40d581408263050409881a50eba4c520d2c5871b6204c40d284c50282161c6d881ab80a23a640d68c650355131608684c48b0f161c3eb8efa834b3bfc0a0850508862bbc725847b08ca11f47818efd1a2614740d2829d13ed06962c38efb091e06946d845878a0a11c40a04431898603820a0c5871df63c04282814f1c96050424f84308283161c77d81651e0614140a0851d0863117c77e41418b0e3bec02c813108623bf40a081b31d0a065c7aa44318b0e3bec22f8504828305947818f010a0a110c00080130df2058463a8d1280271d5438d8431002605022c3cf010bfa3c1425081651e06166c0a78e4b0a3606ec2c381610ee6344c37e93a68bfb058457781310a0a05942028f031e0212042fe84bf14823f6c445875d18ae45a2611caef184527de8ba8db08bfb06944fb450582ca3c0c0988f510a0a3bec7ed85fd19c23c04520c48b1dfe12ec3a145fd9e0a3c0c2828efb02c2053c6898e4b08aa146c1aa450595de01642828efd199a3c0c5208f050a3217f2520cccd02623c0c7a885051dfa3384780844b148133867ed8cd9896a1d0a666c1310aa62f2e309841c96b3186432b8b588bfb0d542278bca8a0b04c402c914c826304c428285fd1dfa33347f186ec999b)))) (q (q (ReplayFast.packedGroup 6 0xd4403e8d6b1ebe113403641ad9e8e3b6412d8d3a835706ac4e441a5945624dc04f8b3b0c4a06941f441ab9c3a2bfa0d3c6ad1445037647c80dd1b85069600e8031237a18e20bdc5af0b4e2f0a0bcc2cd13c610ac4e4415f99ca2f020a8cbff1389051e12b83ce828327244eb8ccb1f4d04de9c08971043e264a095d1ed13ea086452b411992d6258414388f8821f2d1c627410d8d7e19bc1b8410b866a1cba084c627030615d442e89570fce19bc00a84350c0a40bc4168dab210903a61ba826d07460dba073c17707064a8a072c239002103764a7842b126d03564ff89b92156269a05ac12712a502ce05282a8815724046a740a19a7609647a3407d917634ea03cc07d00f22db203ec07d0c2e292a03eca4b166618347628b6e80f3184c525406785da189c1bd83a90f62224c3518c13038a0e8460040598c1a38a2029c45f208d01464f58b1f176e293417e8ae68093260c4fd9333134d010612886a1251900460298efb0022012422d8f0101423bfc2468db10bfe0fc402a80411a26110c0288e0f007603b403c86fb20b6062c2fc8e85021204ac27880aa80a7012400880a11dfe122c2328f0080930164780801100a63fac01080491df6028477f8aef18ca123c0868db080b3028477f80490f29014e0248efb0022028477f84b3021501260288e0f0082344c01d801107e210e47f58f01093612fc78280490c5e3c0a024c01107e23fac4729047021e056400884bf1e0a010468984391e0203b4783849b0bc20144707803b00c2028477f808f1c9606ec02980491de20adc1618dad12761bc477c86c910660c4c62390a30bba016c148820080a7010468980ed1e0e028477f808f1dde1eb415e83e124fd01267838011097e3c140208d1301da178403080a11dfe023c577804905863be2024c0dd01be0f748c1888d051a0a3c45c8e1b225e2b82020c011072e01647e78efb01423bfc00884671b4230ea008c00102aa344c0088efd089e0104781401180a2383c01d80b3009200440508eff1dfa0fbc033808f18ca0a7449e80b51b621d7c0cc87031d0a01f44ce810901d61ba4778821321e23aa40298da4816702cc0008155117d02ce7808001016603b40a840b381423bfc0088efd127a1d7c381800100a2383c4ce8150809300440008efd01423bfc0288e0f00923c040aa8d13117e00ec07681aa8093004400080a11dfe3bf40288e0f15de055468981591e062f1c2278db1127a1b9c3ad8efb0e6213dc2a0913b0f55004600081c11dfa02840288aef0022010478185191e0a02cc0f980491e0212d430091f31fb6222c20083ad01aa052c582824716562d0a06ac1c100a2383c577814d038e0074742818d20de36c2024c011009102ce77e80411e06146478280110b5a3c04024c0a11dfe122c77d848d0bfe36c2020c1590001004600081590092344c77e80511e06113c28c8f05002200746bc81e303c2010459580b28083006c00081c101aa03946d88f0100aa04dc77d40119dfa3c0c28c8f050092344c07381e31dfa3c0c2278001038200448c9800102320144707803b0382028477f8efd07de019c0478b2b01aa36c4048819901ca3a14780810901da04dc03c8efb0df20fd437281f50069004678180111fb63384020814719f9039e0f08001038202840739193038e15d42b640e7800207040248efd1e06146478281e31a26113c0288e0f0076028477f83ef00ce023c0a580b3165603546d8809103323a1408480e51e02120407683f500f20c6401a40e58c020ee43ea40d5800207040508eff1dfa0fbc2528aef00821c3425a86010df2210436d87610f5a1212059cefd1e0614647828001038202cc6d880410c0215d49798c130fa902ce77e8f030a323c1405081991d2615b2055c939084901260aa8000808b130c0af401386ce4ca2000c0511c1e392c08380a11dfe3bf42528aef00023c040558efb091e36c40098d130f8602cc7828131008a14740744045808a45b43ad875f1fce1c0c06a932e80270144707810701423bfc2528049054e17e40b7818b1d0a3c0c0d984470a3a451400987168157392c0008f011dfa2bbc0a08db101ca344c23981311e0a06ec05580e723523bc2098c5ad253902ae0728d1302de3c0c28e80511c1e041c0508eff094a023c05540e581423bfc07288d91e05039607280511c1e041c0508eff094a023c577846f0b664a740988f05037602ae055907e8283392c0008f0118ca455c373400180a2383c08380a11dfe3bf41f78067011e2bbc246848b1b623bec02a85ff233a17e40c581a91d0a06cc0a080ed01de344c778816f051e0a647818eef1d52147400081f922b105060d980511c1e041c0a0871d0e5205ea0a0c1b3098e0144707810701423bfc77e84a500ce023c99787330a3a3c1478181c502de344c45f803b00f20a4c0bc86f8826f02844b3410d9d3245548378da90af103a623d8f028157195c32581ac80b33bec02c80a1814204dc0508f0101d202845d9849f0142043c0558efb021a344c9d386f90e361bf4076806115de1ccc782856301823a14157808b03661d62087c0511c1e041c5d9410d82de0282074cefd08d23f8a059c7330a3e1c943af916c815702ac6d88041014212c423783208157028423a805515de41bc8ce83f3083e009c2f840a180a202846d881a5009202ac0598efb08c2) (ReplayFast.packedGroup 6 0x9c59f899e85230a5c4e08355137a138449882911036098214bc1e30525009e14981e3004e272c1aa8297053233b480a4299804e0a4c48b81e113550a5e01389cb06aa33b43488293085a0a561c186d0804f0a4c0138a791315009e0068001001a095430589c5138e16f41aa869905ee0a4c0d7802725ae26f2149c29705260d546768255052a262c34f89c10b3e149c80c429586aa0a5c14989cb052a26ac676900e852f23b412a839913160a5c83289bc852f09541cc898b106209542a78964852b095414a854f06aa0a4c4e082950a4e33b42cf429583de095420a89c50696184c13085b906aa0a4c4e5901713161a4c67686d10b9e0e0c03f88e285270034148c61304ab0954108886d139109564e48135001a40ec4e5406f807a01bc12a428d969e2d7c568826715fd09b654682610c2640ec545426184c22a1413682e284c30a341308afc851b1cdc1468b3505222d2449f835485230a44542873720760e645aa428d8e6e0a3457e829310162a12149c6b50f1a2d52146c26d144a4884130c28d159a1cdc5a0826084db0a4c57e826d00162cd2136c26d150a0a3456686b516aa0a548328932852b19fc313837725810a4e1368a850523202c39b426d851a2b3417f83770e6e09b45a8868f16a618b42de92170d9e1cda136c60d04d90a3639b828d21562bf2146c26d21360a34148821105da18d438089c31b424d8c1a58832852308441a389c30c1a0864512828f85da18d43808da11add0a369028a2484db1cdc130d03b16a9091e5d08aa8846317748dc8634841f08e40fd42099be63ef438041fb80fe132c00841f98776208a0fac2310f5507b61bb82e906a5076e0938078836f06dc0ed861715cd076e0db860f207a2b920dbc1b715ce076c35841b78c2606da0f4c6b71a45076e0db81db0c262b9a0edcacb0a662b6a0e0c21d05ba09820dbcacb15c6103427e89a0836740ac2a5834b169619cc28841ab9aa2253a06cc0d903662a3a06cc1ab01b206ce0d592710c82001206cc1c303de16342b880d90ce6159c9a98365077a037c1b281e3188906ae938858d0ae21b8437186730c82190c2b3935303ce0d9462241a78c8221cc2ca887c834b16b43bd4147946e241c91541418c2635c2099cda1124d02fe2ee8a670da900062b881ef000100665688a2b25062722000c0190c96195c2d685b309b6135400086150f0e17743048613042204cc0a09045231e051c05f866102c6145437b859119d6364c0df90b714c2297486a8a42828f0edc37183b320960ed41a6830705ce03820a0c6810c4a00648b1813380321a0442e8133262a4adc0fd81b682671a0443380190d0221742d681db1025006600086150f0e177430486130422189434080190cb204cc42e81410be603540d341418c260004099868110ba189400c86590c2a1e1c2ee86430542219c2f98141028e0d340b188e90d4607b406a81710a2a1c441aa8869110242343ce41478002177449341418086168c8c341338002189400c86590c2a1e1c2ee8133208a23940f681db01aa21cc3e3884f216e1fc2099c6250032196400086150f0e17743098211208a239405f80d59ad205c41a040bf9ae2185451081aa8033000430a87870bba175c30486130c4a03fc326935d22de3c7c14b906123064ce400c85b50dc635c4505817102b20ce421f83070682069200cc5ab0002177430a87870c1245bc78f82970bae184c2c68d5f240635c40328a210349000630981b3003200045e1406d8b7a17a2000c1ef0366000431286150cb205040ed860902de16bc0b881590a8e04d42c8806d201237fc67582c700fa051c008406d8c1204d478f86250c2a1964340885d05d20a6c3ba80bf067204cc0368cdf25f6411c497406d860e01b42c84001803205040d981ef03b607b40bd8bc30a9a05bc0b881590a8e000200ecd1f1e46096c75a40018c12490c3128681026a39942c8801d10ba4a143ba80d500020ce478f8239026500768be8e65026a1824942883319d500660a081ef03b607b40f186090b56169c0e093c70986011400c80e105aa04d42c8801d267a3c7c1c0862b0afa06fc0f481770ac20d7c10781f90d9a1d1a00ec609278e21bc00c86250d020a8c42e85ff20de177c00e81892359070609a86090b2207bc0d986250c2a19642d385ab0afa05040ed81ed03c61a048b38b8f0b16216c0e0900923064d041c082c7267a07a40bb856106be07d410781f9a406105c60841f5837e1d1c0fc81f50de61b320fac42b03ea2d9c56141f59ef605b40fa41f9837e30a45d141f59a1e3ec20f4c5b7279107060ed81ed0c4a0ba441188c3003600b4944841f0e7906fe3478695174d05062c681b303c604d40a086e10dba46240028bc3003600b404880970a9a151c20f8208828307bc09a81b303b607b40f186090c4a19c435185df0c2a2bb4823834d080a20840a0864d10e620cc3f24141869a004430485910c4a1a0432c86e300fa0f3c919923504ae217447c8577028106ce31285b30b5a16c40f4829f0c4a07a40f181ef026a18242c885b10b5a16cc26a84d703b607b434081b3037e05dc7e8842f0e8e195c32591a30382217449441e9a62a4dac0ebc5c30bbd070634091a310ba0d841ae8ceb05b208d419990b714b906fe0f181b78b6216b426a872d140235b20d9c8a7118615aa036ce190226)) (q (ReplayFast.packedGroup 6 0x37c46c4851f020911762ba8d9b0342452205dc431017609d413b80df100102ee375867f017643c222dc08b011a2164460837da3de06da0e4c4310cfe1a6c22d8faf03920df47ab934b0466117439f848888bb0eec3f086ea86fb072422d84310d3619fc045808d06fa1174230c3491d19117639f903086fb1a6c11941c98d3610c4119845b08ba158c7ab934b03920df41de445b88621a6c045808f011a116c1198e9488b710c422d845d8cfe06840d180bb0d8d116e34d808f011202341198dc486fb022404683491b790b2e686882883cb36e46fa85e71bdd03a64148809201e212a069c0d301d2064e2a780bc81d3034c07491cf11b903a600088cc81a7022c04482cb01a619fc05e80e90a9601e405d8637107e1ea2074c0e9017a19fc0c980bb0c3a18dc0f285510f4a2d9c3cd41e58aea15cc3cf419386ea02f429380bb2726116c44e92ff111103a6047808d1a1a210c8e286131075034e23081930f6615d41be82cb0116023c0d7818301d2079487e872d0cde310c75d84bb01a5064e045808908ce200c41f889703261174485446788b6002c44b445b8116022441f42cb8596116c230cd0d108d1176202808f1605116e1ba83a708d6116c3d987e723d225d436f445b8116022405d9393107e225a165c45b08ba0b2c686869b2056022c044883f105d0b2e34d82ca88bb1a6c686879705970d2c165445b8cfe0df405d92c0886315d48fc442f83aa121a0fbc5e703ed109e5458aff201e2d7a20fd0c50559105624e84d087f70d3449343f78d820bec3608ad310710fd6481822e87e70f3458f930515fd0fc6126925f19ed0fbe51b928315ad0fa660a86c6809f145402787cc87c3071421843b79486173451e43a383fa29aa1cfc4810b110d9e33f869b07f90cce7728ee1088a3ba214acfbd1bf6132c45a420f8bb60cca102c21d06cd02f61a580bc83f723948c7878083670ab40268602817b184c14a82051fb6405c0f781fb073e06cc10780bc836727d44ee83a313cd02f6309822b0c2e07ec13081ef052a405c0d98909026e086405e852f147906ce309861703f607bc14a81b3040a3f6c80b92d504c22a745598aa5085616042978ee522ce3baa0fdd017040a06cc14a86171d8a009c1438a8904724acc0fd8a28874735cc4f8439f953a2acc5528d73155d0e6e1bd83e7051622d21cbc43d087e00cc68d42958c2606cc1029017052a4acc556894d13dd0a560f786b90d0a08147ed839713d227e44bf89df0b020a5403f4397840a405c1cb8aad043a4a3c55a439783660e5c10e92d4872f0e5c0f781b3040a480c5ba439783de081420283970c2e184c1cd822b073e294451f8a2712fe08742978ed4873f184c2028205073e0e5c309822b040a06cc0f784050736185c10c92b304c23b542978b94873f1eec4f7439b97521eec52443978c260e5c30b841c872f0dec1cb857307ed0e5e410837b202e185c21393670a1635e2124c831157106ce1cf81b3040a092430989d305762dda0d9c1b304920814093861703c22d9c49a426d92d2049c5c141db83b625520d9c2490242081413681b316c909b61028249024e07844a5424984da1ae433a82051fb6405c1cb839b073e2dac4e6823900220e841be8248873f04840d9439b824206cc1cf818b072e09b435c8675040a3f6c80b839b13b208e40088fbd099637cc1278e19074222d400f837b0ea2384c51c87e904ca2e1a1cdc39f03160e5c13686b90cea081480b8249002208e41cd862d13a90e6e1cb81ef0e4201e2124c2491f7a132c6f9824f1c320e8445a801f06f6384c1d1862d1ece2d6c1cd8a108747193c482839b26750e7e1cb86b9024219cc1029017074607841db82491f7a132c1278e190742007c88e837b1c26143c47e89410c5a0e7a1dbc1e1072e09b40908011047206cc47743a383c20e5c13686b9024219cc1028fdb202e251447d850f04721b1400883a1899638641f340bd840a405c11c8011099637cc128824f1c32032c00f80bd223a0f9c0f88fd51fba4b947098b60872f07bc09383970c2e0d541d0853503c2251a1d0c26d0742078430989488743081480b83a103c223c21d0c239043a00446f98ed4872f185c13684e1072e184c3e28260872f049c13684e10c260e5c0f087c512a50e5e2058bb884db048413681b38c261ae433986170a224d9c80b81b302aa35e2136c613202e09b4548861714fe08147628a9284db184c30b901704da0d544c78335153909b63098617040a3f6c80b826d132a2a1c5568335843a0cd2136cb670d5e09b21b8c98d06df0a1c54a41f590561f2202fc05f06de286400081e320762e940fa8b9a80bf0dbc18381e30f560004939805e86df0d841b78c99153d0dbe527836186c204848f34367843228f21b0c52723e50b86170813486bf21cc07086df05921962035c06b19ba096c12c8dfc86a738cc69a435190660d040134347997e0d0219ac40d0ba50cce313822a864314bc3fc43198b722fd217ecfaf09110b9e48d843c85c70f2c84d82db0422410c15242e1842221b216ac66d0f2102ce1bf80b2857b37cc71842978ce20a5a150c4bb06c90a7e30b8cf28263040409841bf8d1206fa14ec03d0a590a6604a87b8847f1a8411f42978cd60b82149c5711b450a4623c8d84804f09540138cf31395009e149825505220a5c4e092c51356) (q (ReplayFast.packedGroup 6 0x3b1c58b4235885614bc6f6422993c627ac0bc93090a5e3ea20cfc135059a10140cf823524de091414a8dcf04ca08a214aca431f762932132cdcf199e1e0c22782dd1b963c941408ec2848b009c57f8a2b05ba4be20cfc135080a067c0138aff145620cc10c834d0a7238720cfc19f1486278c58b821905ba298a0cfc42b1b863eec4f54091859a33bc01580950052024406288810fca201445682951faa10ac4598cce8337141c78f80bb0d021754280867d082e106c021892b10be0e040cd856c81d302ec02186250c9a24ac9a090610dbe0b242b984e7272615b41ae8381033e0ef46908e0d0d0d02ee31286a1008618546ff86a3060e1a6c3398001125615cc2b686ed038e15f436c8a2f069a0b340748011048e02ec0bc842b04722a2a05dce5b26ca2a2c132900c8087139c22d85d50832189446284170d0215cc9c988e1048a02ec312932707aa010a05dc6ed0db202ea122c417096e15cc58084350236381c122445b8c4a2314340857309ce1d5c47087350f6e273a200c4e922490f9e9cc89de853b14d427c41118d020442011c02305390b0e01182c28363008c0d843e380461c3a1dbc02310a50e860118662802f008c00b437d80461c52061c02301850d8e011870a86b3008c3a44357804641ea035c06b19390bae26186db000d0b2e7b685dd1da50b062f38f3e852b42f4126427f86ee00dc78f427581d20b32138c9e3174609d4000861504e109de2f084cb01d109d61438b9884e32e441aa84cd0c4e09c48cb939306ee0e242d2427197220d542668f510b4909965548aa10a5e2a2a12fc5c5265108262a580bc83d30b742158ec283cb1adc1a041d382da22620e4cda10365068e32584f28343110c325813109e5060626e929d235505fe099834082331adc00840d785f2187a069ca7300cd034611c821d04bd02b60f48d28813b0274140828318ed0276625827f189902663f4809905023af2035c97b182900be10e8bc080070364351869b02fe1a843c983c90d0a19d40ab816302da0f940b881e103d607648f988730dc6164c07082af005e0db40c086c10aae19640e9813108e2185404e827b0412000c2e68a9f0d55000e34d86a30d420b340d0811900d644ec00189bf047202b40c68e86815b008c67d8db31b7636bc6688d7f037203ac83d84ad1b69000e00180d1047238442478e1480d702b403580d193e61abc4eb40ad937e1d340938b68813b08ac05680d7059a2d1c0d080d3047202749b180d10fba37041db40d1968e046411589071b9e027c0558d6101a2366204ec1a30139060633a836d0dc6164c35186a10cd219cc441856d091200cc0c0402f8d461a6c0bf81eb03b21a843c988730dc6164c070816302e247cc0f083e502da036433486730ac6156478f8883045602b406b82cd168e00bc14a80d300d61ed411c81a3920e3ac46cb809f080100be122802f0303093c13b82d882ff1a8c3c9867307ce03fc0bf82eb0086068c371856f0c82230a0bfc6a10d460e8400883e701fe1a6c0c0817f00fe02b411580d7059a2d1c11c8d251b39068e2c9884c82ff03fc35187930ce605fc439880f05e106865588999103229b20c0c6a10d460e8400883e70d3606845588999043a060432993928343036435186a10b9a068496d8a9c83432ea44f382391549060618881e10f6903a655080e513c5034e6a58d251b4d03461328a35050e260a05dc1d903d615cc944868301b202ec068862510e60f8c32c929d0dc502ee0d386de816f12d46be408f8582314a046c6092635022e2ab83648047008c044c05f0d61008e8e58022806f255c2ac90768047008c01b860d011e02341ac8d910f5d00de01191cb0f65008e011808b100600dc06988610112000446688110fc500de0118037103e343442380d317da218201bc023006e200c045c02303161164047808d11ba471495788cc806f034c0118861006e211c1c288c70fc5008e06981e3086206bc16580b70046072405d83490116023c0468e9b1e5a4b647b0838b030102ee05b80230862023c04487eb01760d240cc8dd68177022c047808d06c63a5486187c104323a0205bc0230392022c0478089077e02dc05d884b10120e4474f8de50342068c047808d1e3e20ec8e288428177072405b808b0176072405b808b011a47ba05bc08b10522194850880c8047008c2be80b70392343407440b78392008c2be84310596079413a808b011a0df413a8431016e367c0e48023097609c436982670f9d09c63e08271118d09d621880b71b3e072401184bb109609d41ab8271870609c49e74357811602341ab42759096219404580bb8e8a209205bc1c90302022c04680b723a220a205bc1c90046158c045808d016e02ec1df880907223a3a05dc08b011a118205bc57d011602348ea838b0d1e1a4c3488e8f077e07441e182d31d1a3a0c19280b71c75008e0e48181011a008c05d81c91a1a20a413a83bf10120e4479a427586923cba0f2c7ef0fd6201c8ea86910fe902ee05d860d06b102ee2f0802301760724044808d26c2116c0f288b103321e3c28c842b1b8e154444241e5811602342c0883523de21520c0c08b011a4744425402381760724218867f0112367c7e492d904ea036c0c0856500461a7c34e814d26c20d6422e81e508ce11ac6d985e71bc511ae365886510960e1441244679bce) (ReplayFast.packedGroup 6 0x17600080130c26185409a838300ba04448098b1f165e1e0c4af8b1682232d3c5af90a506a90176088816707661a8c314805d0176047c4e786c5022201740b380130002052c0a2841b1c1a1f320a5c1110baa059c351805d06022c0208fc41b0c521a0478f83f705f6140c932411182ce304c1d986a30c1218a402e85c519f20fc433b86791502143428886c50e7501760b386090c2604d41668615000218a47328ceb1ea2154c79c805d0d460ecc1dd8e270296097c08f8da102220a8c6fb80688297059c02e83bb07661a8c3048e651e72185400086130aa63d4409a8ceb0f160a4408fc6111bee495a02ec6150706004c00081350c2618246758f510aa6399479c805d0c5205e4088811f028a380202ec6130c1204d416681bf0c2a059c00980010c5233e402e857b1b42184492b82db0cae06140a586f282f31b9c98d91b882cf184c009834d0c5200043048615145e059c4108167026a185430986090002004412381d902f20dfc9918cea82f3185400081350c2618240b38011048e07649848013208e301c0bc8f7483b30044166823916b22a2c2668352834f16044f141678c2a18242e2824f19f2170c3098013069a059c6d08001026a4adc60381a700220b3431486590536306c9c981d904722a2c3da91b083b3009c47c89bf2361069e32688e506a1059e95b8629000218542e28111023e195c67c85c30c26004c1fd8bf10911017631480010c2a1714088811f0cae0b6c67c86090ec605043d586130026069c02e838302ce061202ec6710cf2017208fc11f0545059e30a8cf90b8619c433c81410f56184c30480010cae059c60484891bb6017602e833a82cf15ec3d586f30cee249c0a5816702e614447a88deb1585052e032816b0aa632849c9405d8ce219e433b8681150607748718153029615ec032888100b9069e0a087ab0c2618240df82cc830b1b3c1e58b2e823f0ab41bb86591c5e09e2088c64d0655034e61c938b003e41bc20f408d8f0e368431a40138c2a4adc314868106f61b1c06982ed00264e3c0c282770119004e95b86290026182408f81a7022218d433b85ff0bbd047e1bd92b70016047c6ab8a7304e5069e0098837044e08943d086090223034c08f90a30c520bb4022856f228244aa009c0010f02184c304811f0c524adc00580d307b604040988231258e17140098d8f0ade1a9c2a9867709de088c0888d78823f185403f83450c264adc588936300fe002c06982ed106e00047a885530ee208c40ab81d902da058c30485c50d4e069c3c08e2f27124b1c13c811f04ea1eac3088cea84eb1a0405f838e834f171430492b71622034c17682d110f6191c921938b052a0a842f285d71a09034e1bd883701a609d400186df034e184c3b84275874e09d213bc2ed1ac61c0213ad2b700160eac30a86291aee09ce99490691b2909b6253809084cb277c5ce8265050e2e52132c61304ca2e5417082cc81a7034c0cd426587ce0b32124c26d0491097610f82aa846b26b412e8b0704ea2c2430a823504e5097610e928f161501d613980750c2e2bda03ac001160e26b413a827707322c245388239043a1a5c13d85b910a209940688b0f00ea097418d8e53056e0e74318835684ef00045838a1704ea2c2471289ac84eb1834139c089161909962dc8697063646ec72942358c261ffa0f4c30d0cca13ea0e6cff91485067e17b894f0fe631020cec34d04e9066e309819f1826000435180910c4a1a0430a8f510c1208d40cd826504ee091406682730bae497c822867d086e07a40e6864d0dba157c0ce41e9819a4c540ce41cd8d4609cc30a86090bba189413281cd1c4e07a432c42738d4608d40cd80011826024430a8f510c12099413b862504e50a561f880650c22009a13bc02b2502093421b93410531099630a826500362bea132c625046a091406686a310fe0a520cdc6150d461a0433d867904ca088c9bf81d70c8203140cd42658d4619e411a862504ca0914066827705e20a5699e819c84ef185435180010c12389c13b85dd052a009c340867b01223d440e68c130e5e4c7c18f929103d302240f442958d4635a4330831f0dbd09de31282350cf21a8c1328273848a03340cd42658122006c01692810c71091660986a301c21c443d89338846b0eec114c1c51f31075e883933f19f107363518681060a2b3c38483b3252219040ce419f8002024430a8552833b18240488625000218543098e270aa63d440ce84dd06be165437083bb039a0c1c1a68e5f059a3e1413b419d8122185400086131ea2154c3048e270196066c2eb85dd237a497c0ce8089033e07a40eb86de83d335a400c41d7870600041f9419f8122185400086131ea2154c7138625035e04440cf83b314dd067e36f86e11ad215f42cf8b4e833b4114896804d210e0fec4318a83076602247a8855319d600646f583ee8337032406580910c2a00043098f510aa618247328135049a09cc675819b225a32c46e78a43146e359c515419b9ea2154c0fa86108177105c0eb40918c2a02ec49086250c12010c6ff892b0122100467b80e9a512382a048c043125618943048dff0c2603a405d841b082e33bc09a80910336067c0ce87f6833f18243128dff0836105c6778135012217542028001033e3f740f4801910be2c020f4c2cd052a08a411a8b1f172208640f44235846a))))) (q (q (q (ReplayFast.packedGroup 6 0x85e13d81110cae03d406386810cfe193430c866b0cd22f3c5eb8b47042e181c16389152181085e5f280c71fc64e7c5f1818d89162f7a07ac0c7001a1a0434180a71806114c9ef40a7818e1a0433f864d0c321a0c0538c5901ea17ec9cf8c6f195a095c11b40f5818e003434086830811029e07a80c7001a19fc341844d08a6115c10b87d1196a06340534217818e19fc34186bb273e32bc27a818d83c6154a088c27b0222063404480fe831b0b1492c4111818e1a04341841d0222031c0b2c6810cfe1a0c0b0c08906390446629828118f503b654f8d52818f03b408882c9058e031c0aac6690cde4372076c3e5020e03b45ee410782aa11b423f81611856325c64e851d00d503b60f083dd07ca110c35e86810cde1afc34186bb01da313c9db822b1c2e0e6c69c8bfb04f6423c1f48785031a30f2076c1ef07ba0f9422186bd0cd219bc35f867f0d061aec0a48c9d1aea11a423d816502b2325464b8c9b07d230ac19e83eb093e03b408383b71c9a00442f08e1882931a0433f86831a964a2c10e8a9f1731044600a9008821f08746a5410d8ebe0df207fc6810cfe08ac08740c7802a19fc1a686810456313c047c089168d009e07f81f2803334047ee8d108013139c004400d801a184c13082bb004d0036044800d1456031c0888261043e00640d7818302920c7420e857f011e04320a4c6830afd006600680188223031c2ba800d1456124c78f860901220de41668b5d030a2b442de80d6818f031c545800d05ee28ac5cb8254818f24dc0068a2b004e08640638aff144600345158bd51c11031e0068a2b004e08641448936801b031c006857506fe3c7c3df400d818e24dc56882f900ba00349438b5f167642ac0058afe818f2d7402e800d02222d7c57f8149030615d4396857d201e2a2c17f80c682932d7402e8111001a098449b92451676215c2be80c705fe109a088c2610016419c59d40c786ee15f40638b4f029204441b6902f02ee24dc7d2818f0b3e2de459d414980ba0032088c3830221031e1aa862706ee0f6459d84e1000200345af869104c215f45c7866f063a206c368923f018e05220d1c0d900b301e410b84431f3e2d8c0d18a9113a202245bd818500b218345bb8e27047210ac08cc1191e2d085e0448b7b0c2e00320d1c07901122dec30683490c2e06147138b77053e2d8c2158f9f099a16747ba857d034507e63098b6283bb02240ee8b85053e18347628b7e83bb07e415d81dd11ee0be40c38fa5134a316c4c041f983f2049c44d41f990620c4410e899683bb223c18641d980ba066a051c62706fe028c38841a78a9a12020c2c0d9008301043518306823f2e8c620920e8083069c020869b0d462a5c4eb805d129a28da020c1a70d361a8416686a30d0a010402e8615023e33ac0c2894d148506160c2894d1429061611c92831456297421585bd0bd9047e5508a6d157616f40544041834e1a8c34d805d035e0104506899904320612020c1a700ba06bc30a869b19d6047c34d86a1059a1a8c3348673069a039450f8040834f1a6c0d38b7b0d361a8c55881dd20ca07620eec69b0d462ac44f9894d14a9076634d89610cd2189c22c92c0834f069c5ab869b13ae1a6c35081bf8d5e0b320d3c69b0d420b342dc86a31cd62a5a0c2c7b5062105e633d93d320064c5a0b3c3a71c8a4f140f5865d023f0e9c1ba800281d3184c30b800d01d204c405e860d22ce0d2c816816f18f103a630680e90c26185c7ab83db017a05bc279864b068e0032074cf57017a0f5c279867f0c2611d420e8507200902663f4809915e2372206ac513055902fe0138999000227ac05f89ff019e401c4eb40cf80ba024205fc1a7201d02a634a868a811705cc46a405d8026000434086130c2a01742ee80bf019e09fc42e92b70116301c05483fa819f022400086130c2a033c0db8ad102962b7a067c78900b902fe309805d0422033c05f8307219e426c53640bf819e184c02e82110c12035405f84830dee0b3484d8af30c422bd206ac6f72136212205fc0d50282004c02e80010c2a182418180bf17e210fa06ac0cf0282184c009805d0bba175c11282270c2a182400086290d021e8445580d5080603a42a9811f02ce195c8948e2f23a6180413c938f1025059e52d910700c9047e7a88355238e0a3206ac43d22ce10fc0188314819f01742ee85d7044a089c30a8609000218a43408377019e335417f88ab023e035419388a515b2100c1459389026b17cc32c40d5800201741bb80cf05fe047c31486090c2a050400985dd01a9047e150859706c903566038a5b2276249a067c05d0c2a1e1c02e80130bba08940a082270c5202a40f680d5078a07441b280ce81ab184c1a686150c12000460383fb24020d0410b406da52207e432c405da56e18540b386090c2604d4166800100ba047c948862b04e21a5406a8b4f176e10ac03640d58c12184c09a82cd02ce017408f82710d2a09fc7cc857d252218ac30a80d515a22d7417c85bd0b3e199c28b85e881ab184c09a8271099a01740b3811f252219343bc864b0d4618543048e270c2604d41668001085614bc7d48f750aa638340b980d4823f185430981350002047c5dd8b5f174e052e2979304823f000430981350c2a1824166811f17222d3c65d8bb6823f184c09a86150c12047c68e86f30e41047e09a861304e1) (ReplayFast.packedGroup 6 0x1aec32c8031001e12fc340867f0d06079c04d9361005a246c11180631a9600549e0805f0886011c111807b0e061db435d86590b3200140358415195901ae02f84430d0219fc0df848b18de316405c806f04f639f45a34005986231b496980051945018e6578cc1091632f2018c00f097e005435d81cf00c619640f3809b005a00c40a6806b05d60552035c00502a9018e232805f821a018c006805f08aa01aa086c11100c6003402f800f0b5a005435d810c82234e84031410d8cb204749d5405f80c60034340867f0d064f745ef805f1581018e0868be7001e1a0c33f811117c200349ee8bdf088a018c5f2410d801e04340b2811122ca32ba088c00f002a1aec29f85a90269043600686810cfe1a0c03586b1158101ae00686810d061074088800f0cfe089c031c5a90aa5003e340868300c60434006806b001e1074088c22d08aa113c654400f801e12cc08686bd0cda3fac1fc856680d705c4035410d801e11ec00784d700c6005434086690cfe1a0c0a1810d0dc2053c07681530c1e11c46a5814902ae04446428c83190e324420885190d962daa088c06101d6096408a8c6b18d2319c15a8110822b005493780f5022a314c628811118a9055e00a8c8f18ba0964639926f01e9054e325800e829f003c3258cc7028632d4255810d194a06f400a8c8d056a018c075844300c2003c664860f0586053c2f3803f18e20f8c93780f502a504360a1800f09a6135c26c844300d6018c030801502ae192c3078225198e323465a8cc9095e03ac15b8231186a147c0dd810d22d908c635e866d064a071e0e38568844b1a0c340867f01da222c0a4841100f2426c11285311ac20ec41d2834c844b19fc3418265207a2da20abc00f00d6018c0a784d7002a19fc34184711a960524642825918a641cc634414f88e232ba0a1c465001d01ae007806302ae1a043418159193a050c0ac8c9d193e053c035851908ca325a0abcc9f1856018c007866b0cd219bc33f86830cda055c11285271ea205d4221909917f61c3437c871b123e30f48d28365157d0896007806302ae19fc3418c9d08f6154a0abc6810d06135c20e800d0cd219bc33f8c9508920c7464b90d7067e0c1a0a1c41d001a115464a406397d208c45e9806317ce146c4bd822517a1018e5f4823117a606ec00780630886118c2378be117be147c255916d0eb63f9c99793e517a1018e33f86830b66154a007c063001e005435d86590d7a19b40a18443047601849e08157186630dc61a84a108d211d46178c2d274e1be438187550eda1c7c268848b0b0630c42488363097a2fbc2b482af102d055e0ac800f02ae327211dc063001e08ea0a1c063001e005435d86590be6050c11dcbd302b22f9a0a1c00d02860564619844d185d089e6548cad089a2f7a0dfc015191604e62458c8880c704e4108806301122e32031c0150d76196434081391236079c115827b222619fc341806319862fa46478cb718e6096419680890bc6095473589d680c7018c0dd851f037d079e260915a837f00546598c8717c231ac11384a1056609641ac4139801e005435d86590d021afc33f823b0272088c2fa926f01360a940478c5d0a3e315209cc1390cfe1a0c0f38255011206fc4eb42558d0219fc04489f283cf005435d86590c561a0433f86830c7618f4307863f0bea003412a87d913e627444fa896d260e279c0f388f484ab19fc341825513ae22a44fd42558cd219bc341830706860e0c1e089d9115227f211dc0150d76196434086830476183c2fa800d044627744e688a913c108ee33f823b048f02244f1423b802a19fc340861900c6003c35d86590d7e088c937809b054a054c23a823b17ae316462e8c4d1896315462993c10376128415890910e3d08ee340820482a700545a6400f802a1aec32c86bd0cfe1a0c29385b502a63d44221860f1a96052411d8c4f18ba313411181bb0a362bb493783230136045462c84a101de003c62a423b8a4e054c34186bd0b6a19fc00a8f511a96183c34080ed0d76196448d8815244a25ec0714227802a08ea0a9c01502a6089c11dd3c101de2f6a0a9c6bd0a4e16d400a86bb0cb21a0433f86831866330c0a98c1f12f614647a88cb30c1e1304220877f123631620a9c1531935089e11d8457048e089c3b586fd274e4dec4ce825502c6055c60542558d021a0c64a93af189d091e61b8157193d08ee5e9823182ae2f72113c59b09421a0434184d10886115c228939c844b058c5ee4223844608945eb82591891089612d823a844700545ed8c4d04ae318a07ac0150d021afc35d81fd01e9027600a809d17f22fcc13e8bf6842f04044204111837a12ac08686f4804b2f7c5f08bd7004a2f62023c21717be011c5eb40f5925a08aa063c05b0d021a0c9d640a7a19e266200ac64d018e1a0433f8619014e044406386810cd619a433f86830cae005411580f50c0e088c5eb8b47154e2f9c0b88bdc84471a0411580c70cfe03ec9e68da1010a00847f58269267224545a340f5818e1a0400a8657058e17ec07a80fb0e260bcc48a834501fd03d634080a7018e00343418be517c211149ce40a78cae031c088800d0d0219fc34180150456029c07a841d04d22d1c3d5818b0e0e2ec410241118d0209ec1158110842f00fc01e8c5282230444063800d0cae085c8d48da117fa300c228816f1809)) (q (ReplayFast.packedGroup 6 0x15cc00a91f314aa048405140ef8a4e152405cd305001902a6054820312c102a65bd80d92615028e272819480cf019c0b381e715d5019e0b38aeb01722f040338b990c1e0b342de857301522dea033c067156202e45cc80ef01461c047ac878b020e082c10684df021a0b342de90de81df15cc0c240a38146191430c40a380ce0bb4313837b119e41a415480a3086a03640058135025a154c153889881470bb40ea80a2818f080c4b080ef018e2dec0938d16818f03bc5d68bc5018e15245cc80ed9a3a0032063c57309ce030c5928bc523e621d4090812f06ea233c418830d15620bd406380ec81df030c0f78b2481db057c16640c3839e2f140e8834f040625844648bad25ea0e541c98b990b021a4497f85a10d9a149c07684a307a647cc09180ef0242030c669818e839f073c5e2422380be08ba101c1e303fe079c0d78aea83ff062c0e641fd899a00320f3cb45213507464f98571039e005452a8b45219e0a2455884c912c1073e8558aea839b116431380da8397149c1b08aeb12ca429a0e2c40b001906fe2058b18837b0f3436141b9881a00320dacedd050637a20d3c333034e3b7c2238ee2834f112c2288edc80cb0194240800c831b33a40c68f11088e3c520c6c44b08a23c3a0b2c0e1108a49020abc6c11b01054e0a98b13057626ba0aac40d0059054e309814f81122c5a0a6c26d1ae10016002873e829300142104143800a0b92085c005021504fe0029004827300141fe4135800a342a096c0051195047600285ca822b00143974111800a18da086c005047d041e0028d5881ff001466240f5800a04fa06dc0052581031e00285c68173001444140b7800a12a204ec00510cd026e0028336812f00143a04093800a43c203dc00523ad01be00283de80d700144704063800a454a030c0051fd9017e002820280ab00147e84049800a19f2023c311106204da022c2f915e900f685a827d1f8d00e61a0800c80630e2c171402d8c2e0032012c40f00190056002885c800f107411b8f48800b00140038015005a00340188005004a326c01c8c97088e3f3c64a4039800a00943918c9a804b0034018844b08a2325c0128c94802b005435d8738806300140b6812d0009001e003802d82da0012012c0050d021a0c88040078c9600140b78c9b193a00940038c96804b001408e846d192a003e228800c800f001464d844b020e0032002c669000a001c007864b0dbd003e02f806f0009001e007805f000a135c44384d9096a009400a86bd0d0219a435f867f0d7619b40e8800716622c9c42280890ada4c54019834d125a03fa002c6bd0cda00942b6800f002a1aec32c84c3012e00b432186db0b2a03843f08015004a0184002867f02aa07ac9f3834d193632046498c3d0022325c5fd82b5036a096424f8372805b00b400780150d7619642618742805b017c00280250cda0a4c0d34025801e158c030800500be009401c803d008e00b4240803104f602240b880fe805b017c016800f039619a4022403d80be00b401c800f039619a401e8045896a136426b864b0bd61b7c300403d801e017c002848102b2005435d86590986430c0ff866900c2183c337867f008a44249c5834302ce0fea01cc6810d064ebc0308223005a098c02f80150d7611c432c862b011200e2012c02d00c2098c02f80150d021a0c35d802508e21964315808900724ebc11140398d0219fc4fd922d13e5009602f800500c22f8c2218bdf0072088c0128beb0c96122c5f24039a18601aa016c07b005a2f8c01c864b018e06345f24039802a1afc35d8bd7054a018a016c02d0d7e017c307800f0d7601ec0228015018e0a9401c8063189900e600781cb0d7e19bc1b5803900aa012201cc03b007200f45f9911b181d015600a86bf0d760a9402f84430172027402a927c80930184111805f0886319c63082b5189200f413e91cc805b1afc337805f000a0184307800f00f601141b581cb02ee026c0498481016e01240168c688093018402f84430cd219bc33f8259017209ec02490e3060d02de00a8c8b02723212049c00f0396017c03d809309b2135c4398600813700ec01f80391832446c5fe407b801e072c049805f000a01843078443002a19fc35d865908e2136405b82d900f602241e383ab27464f9c1a6803f01fe3204008827b017101ee02f80150d76196426b8601001d01ae2478bce80c31a0c02f806109ae136400784b5002a1a0433486bf0cfe1aec035807b0112356c1298fbd003e07f41529103013a28dc52a8d550822073203dc06100be01be26b8cd9001d01ae02f806109ae136400780150cd21afc35d806b0c1e49bc07a82a5110e01ec06d81d10dbe01ba03dc2450c0101be02f806109ae003c25a86bd0cda09340199315135101ae3258061800a017c22180150d021afc34186bb0cb2183c889928515da49bc152801f0066018c5eb8c59189a31549288c4b189e018424f83290646309462881b905621bf421293d880c71a0433f808e800b017c00a86810d7e19fc35d80050c1e119432c8063222649bc5eb82a5011d018e00a86bb00be119432c860f001e01140aa800f038a001402f8465097e005433486bb27ce3cdc0f781eb06be1f7a002c05f08ca0012018c05f088600540188c85017231a2018c05f088606fc05c802d98da122c637400580be005422f84690c1e) (q (ReplayFast.packedGroup 6 0x189c04182cf03da1924059805d0225020e02a809b06ee36fc0e181df013a01744358083008600240608dcd00ce15f425f810f18f20032087c60f059a04f40a740c181820c3a041c1c300aa03e404e800306ee0174033816f001204b4041846d0c1e0b340988175033245c4100926f002201a408783ce82eb189c25c413180ba0ddc313813f012606ca096c161083a3d447b7409b80aa070c001810103e60dfc6df809b025a1f2c4538dcc825b01741bf8627059e07b432480b302270664100409d86fe36fc31383b5094e0104388409b8386000c02a810103e60dfc6df86270136129c049804105520b3c388409b8006070c02a810103e60dfc3138e1b0352018a02ac00300aa026c08f81c30c4e1dd4313865905ae03e40e186410db61a348d08bc28137015407c84d709aa085c88382a30c920a9a02ac00100ce070c0018627013a047c08984d709aa136c02a81310b66085c2d8800d0c962284169809b0cc210148dc82a3042248f4021409b8ece10e463f85f70bde0b54286875d025a026c0ba41138c4e000c0e1811f01b21dd2009c05502f5000e005801300060584033889f0085000e001804281e303c40d9400382261e0426984d9000607840e5400386f620dc1d680030dbd072e176837b0c4e044c3c084d91872098c307801300ce48b4166862d029d044e0f5862705da18ac009806706f6078461c80cf84c648b205bc321001900c602e804300ce16ec0188871001902262be88568063017403380090a92010c8f99203024210142e4923d02ee063c044400983c2002443c8031048a09e414c829b0e56054a018c37f0c4e02dc11d8031053d02de0f08113016e305c11f40b790160834133825280130024313805d0086019c0f080b7019e053e1438272819f010c067828704e9033e348858105760b2436840b786fe08ec0a78031053e002617f80088087033c021806681570e2c60b404381560a3405b82830086072c85582250cb6010c055828d04fa02dc13d81cb04fe0a0415a83cd0e4216841e9839505760e8205bc0ab051a097c85b80b685070a0c12f804301560a340e590ab044a047c1454283852202ac146804303960c0c141839105660c1412f43038566097c055828d060608942168383060b231c05b4303808602ac14681cb0da602da159c09d05170a2c02181cb050224fc13e429181560a3414882b30145022604493b881530224054430181122dca033c08900cd073604481cc808b022402240a78112029a17dc0891aa90bc60448d4c833b02240ce42e5811233aa05fc089017d0b8604489be835702240d54051811201420a3c089028d0b66044890681bb022406e42d181121ed2166c08905990b2604483fe858b022498442c381122dc215bc0891a550ad604488bc8567022462042b181121162089c0890225090e0448242855f022497b42a581122da2150c08915410a7e0448ade85370224564429981122c7a14ac08911f10a4e0448958852302244b5428d81122cb2145c08917090a0e0448aba850302245db427f8112236a13ec089174509e60448a7a84ef022454b4275811227aa139c08913fd09c604487e484db022451b426981122932130c0891439097e0448a5c84b30224530425581122012129c089155109160448b2e847f022457a423b81122e9a118c089177508b60448abc844f02245c4422581122bca106c08914d9080e0448ad683ff022442441e7811228320eec0891239076604489a683ab02244b741d18112290a0e7c0891305072e0448bcc833f02244dc4195811226620afc089129d04d604489d6825f02244a1411f8ae20052055c089023e04bc4b58b850156004c9228066825f02240ff80aa823f002c055c08914ba033c033821f015604ba067c089000218545db800d0112010c5e68d1d174502ae04480ab03de2eda05bc08913f502ae0448a5d0b3206bc4b580ab1c12098c4fd8219175502ae0448abb13f602244a68a5c8087022401780b7165a02ac00980428157022405580cf176e047c5c240cf800200be04489fb005e033c097d09b15e5033e04480b702ce2cb205bc089016e033c1d987a7059a00dc52e819b00ce38944fd4123813e00342068498806f0ddc01b8014819f0224055896b1576033c8328b8482330224000841100cd033e0448abb016e20740448a5d0122022417b91fd00cd02de0448af3015602dc62090a6816f033c04480b701b22eda05bc0b701122bcc3a58aba816f0224055806703ba404c0558f990afa0e242cf40ab811202dc57982f90232048c0ec806723fa29742538b85174602ac98141238112078459680b7070e04bc02e8122825f02240f08b2d016e2bcc17c806723fa305c52e412394ba231c4fd41198002022405b8af3013a29743f68066816f036405b408b94ee022a086c4451d9d03be4a4812716c5038611081271121035e52f822901c1031e0e1882b1b15030e221869b085614bc7138118815302a404881850c120b344838c41024e16f406b8ad68153024430482cd03361ed40cf894280cf02a459281ef1732019c5d680c315d60be45e28d1d127e00345bd857309ce15242df40c380ce031a054c0c300cf080c0338b2501de2bac0868383070a02a43518ab0821b019c1e68b24815302a406c8bad01de1b842be81cb0b3d03be0338b2501b22eb4054896101de) (ReplayFast.packedGroup 6 0x6f4115800d0d461e341a4841d1da6389c0868ecc810f103404f849880db0b347628066808300a40cd8040806f00a40cd80370083185c015c0430056019a01bc6c50d8200a40cd8c130d46020c06c800d1c4e00dc11586190d6e23fc1198041252238b436e8573086a155427a841d022a01b406280870cae026c07240878cb203ec0f2406d81b20bcc81f40418c9600a435180370106066c30c8e27001a1e3420e816f03c900de0418029033600be35190190c3100b660980830d6e02c2014c62701b200a43518041163a0012014c02f000a00dc21a8083071a00a41bb805d0c4e07d4613802d0012031c10b82070c2e246c3bb8cbf001a079444c402d8c4e00bc0028377002a00dc21a802903ea059c1c6805d01061b7c370864b07c23a4c07882ad0422246c3bb809d088203cc0164037805e2074002402f80ba020c01782cd00ce186401b8c3f107a104415d8134806f101441e402f8c2e1e3402e841d06923f6c0418e27001a036421a802f0036031426e808503c900be30b878d00ba10741a48fdb0106389c0068087005e03dc15381e4805f021c21a8617012a020c7138101010e032401786170f1a017420e83491fb6003401b8c130c4e020c0f2806d02ba02c436d8813091200cc48d832a812b0d247ed878d0106185c713805d0d8a32ac30b800d006e304c313841d005e021c0e481e501ee0352043c6a3086a304c06b408180ce09543f681fe80c306dc484909a805f0bbc351843514be08a4411402b811e4a3a014c05d06ee32aa00cc143087500160178617005e3074017869b005602f411e86b90106001465f80610c26021c805864b012a02040148899003221ca040cb1514a50066115800d1b4202040ad81490032069c0c68137062e090204ac02f0056021c805864b00c2184c11580bd047a020c65f809509de13b427392a70052226401a808110e5021e017869b005602f403086130d72020c0028cbf086a03640438cf503020d7c360809709ce074a04bc56d0f46074a015c02f0056402c04b80d301d233d2069c0d9010600bc0028613083a1adc65f800d030205fa04bc54b005d00ae017854b005e184c0418005083a32fc006864b0d6e04cc0f240058d36001417e4029805e184c20e869b01060364015801b0052031418480ff03020034042810680c3018430b802e80c3025c06c8627012a00bc34d84350302040c71780f7271e018432587bc812f025c017869b0106043c30b811101a5025e017869b0c26020c25384e70ae60da404b91ad0ad205e4580411182864a52069c02f0c261074006810f01a61e1c079410f8c4e00bc3c0865905d21ef2069c02f0c261074006809501a63684083c1e500c9034e380802f05460ba432687bc812b00bc34d84350c26020c04a810704161e2c27684e706ce007c069900b1eae16540b284250c96185c00680f901e707946b440d3805e1a6c08380d904661e2c13580e90f7a0bac90d8cf50c4e13b417e856b0d8a15d432680d281cb20cc04c80cf92fe3b144be40a985f20bdc106402f8106036401786250c2a28bc017805d01b202a4060c27504a6253413440a981b2020c017805d012218540548185059a04d413b82391c4e0adc2a98f511e2d02a6017805d0122185400684cd0182189404182cd01b2102c29a80a9069a0b2c6ff85530c9601a2054c02f00ba1854006840b0c4a02a2060c02f00ba185400680d90122189404182111cca093c06080cf043214ec136840b015313fc08880a8819f00bc02e861501220b92060c05d0c2a020c166834d018202fc0cf40c1843203940f3402f80ce00bc047821d000607640ca874b033d00be033928f005d02960da8f4e813738bc72340838c1e1824306805580ce010c44f81b900cd009e10e819e80270f3411a40098706189c0e1800900aa0ddc00a801305b6000c013887900ba019c1e58299046a4a940a940558012070c00190bb246a1a8c02a80010b1e019c0218823050e09c202ac0030386002402d80268013002402a81c30006189c041809b077e044c0d285b302c619cc67f8184813701541918083001201740018627013616cc0b184d709aa019c325861900860b5467f80c08137070c3ba86590db605c45e1408380b6000c004805d00ce070c3138a1f028a07cc5f8817d07860404079806d008618ac04182110555020e06782a280b7062c0e6400980aa189c1bb80a5055a05b4041809b0766047c0048043075e36fc02e8067038605c4435824b00b6043c56a80c0821f19642608064814b026c1d7811f0766000c041805d00ce070c0cc80a5008600248b8826f023a043c2be865e823b019c060c161113d026e001834d00a9020e1bb8dbf023e000c31380c080ab017431380030386026c041811300aa04b40988a1f028a2fc41e1806d0dae18ec36d811d031222ba08ec4eb023904c6253812d80ce189c00181c30136020c0898055025a007c00d813100820ee432c80430e2203cc9478211065504c60e183c323c202cc50f412d80aa019c00181c3010604b41e191e1143e1924108928f008504b603386270006070c04d80830226015402083b90cb2010c31d86410fc24a3c10882a306560d6c103832f006604e45408425073d044e1df83bd0c861962041c0550006189c1bb8dbf0106030650f8bf1018e084404ec04300ba4a3c033408386ee)))) (q (q (ReplayFast.packedGroup 6 0x3ae00280090c4e03ac85380f1814e049c1c582b105c503ae06481b70002019c18880e7843a076206dc00504b224fc0e840c38c2a006a051c127014502fe27385730a9247cc28684131a8500c641882a0802f02fc71040098062036c08f80430012030c00b867b254205dc07980f101ce03aa079c0c3023e0174033803101e5005e02e80670186047c01880db002e03ce149924500f1005e061801701e304bc074c93f02bd005e061811f00ce010c2dd800901ce005c079880b0b3e16942be80f101d103ce11a824303d1005e00b815281e30d947d281770add005e021811f0b76202c00b857d06ca15bc0bb80eb9f4a0a9200bc0090b4203a4093801705e103a613b82ff25462b640bb82630322123431140e78b0204f4166859f0c1e3d42018c11f0061036e08f803101ce030c06d40e7848a030c07381d481b7029c06d40e7814e005a072cce50599036e418822c81af09b44a68134814f029c11340d59eba02447af4097858a025a069c0591a6103460fe8268819f3db469a80911ee903260ee81270405031e0f180c5835e030e02e8067008616ec2ba818306f200241b6867b0ada120c24a40bf99c6024471140a7824e0752052c2e10529027e13682190269027604e856d02364da204ec5730acd026e10e8066812f073c4138294801b1114006409588960032048c4490019021e226800c8103113c006407588a60032039c073001901b622a800c80b7111c006405988ae0032027c42b0019012e297800c805b00b426540418c26053201bc1a316f900be0028140805b0b4c085402381d6008a00dc0050925005e0c780e70799001e7e7847d1fba012c0b780bd000e133c1e88c06800f3f3c00b80070c1a03f432b847d210e3f7400f816f017a093c6d0800d0c2601c400d802d006e00bc0b6877c805f0034309852b005e08d201bc0bd085601044c4852b046a0b7401b4041885646149c08ec2806f280c0688a30805b0034016842b006e14ac4bb8237014900de11b8f9c805b27bc4bf89d3081e14ac2e0401b802e001c3068613003600dc309802d0d5e2772016c61312ee263484589d08037184c00b80070c1a192c32b8fcf08fa421c0b7802d017a006c03a804f005f28cc5bb821b05ba1aa4760401b800a184c00b80070c1a195c7e7847d210e3f7400f816f017a093c6d0800d0082016c036823900b200bc00d406d837e4e04770405b88163c4a020c0050c26005c003860d0cae03f423e90871fba007c0b780bd049e010402c8a3d001a3f3c54e823905720b74361840b1d5501665568a51177e2c841c888c68083183423e800d081e20f4132402d9fba007c127847d001a00b40208265009e14d45c58e251475013e5b18e251459010623e800d139a277414e89da805b11f46d0800d210e3f3c0168979139a2774017c40f0b8100b684380fd04ca08147728eed0bce3ac2014c26512f20c644ee401b94122d5c5284007802e184c002860d0c96195c23e8fdd210e3684046801f0036012c0ab8763002a05bc0278fcf01fa00a41df800680530034082813b14ca399c29040079b42001c0b68d7a800f08dc0038f911db63c247c581f71bc1005e34f834902de1ae2002c029002e0014016804107920de4084401780b6185c00686130052020c00b84a7083a0d240d08fdb197e05bc1a04017802e016c30980d9005e1e3402c402f8576016c00b825d0f1a25da00bc05b005210c401780d900b6185c00686130106018414e853500da005c50982191345005e18990a702520494040897d14a21fec51e8213002d02060928129042a08644f787d313ba005e34a84e1085640742928ffb0a6e101c7f3801680db016c30b800d01b2184c0178061053a08ac041800d21362ba41a48cbf222e2b7202dc06d000a016c0cd802a80db00a406c837910f20614017862700ba002403386df008618ac3269146808300a406c806d035e010402dc05b005101b6020806d01060b34014808100ba129c03386af04690206002804100da020c166826103360c64033406d8052036400181af000a304c0cd87b1010210ba020c0410c4e00a41bf80da808300bc036861300822b1450d928313650106036861300821b0c906406d83c200a2020c02f0c26020c361909b158d00be01480d9035d00b601480d9035e0012014c08301b200a4016802f008201b400680870122184c714809504562c843618b1b124629d450d84cd013e08e47578d5d1b2d0246036800d005a00140178029010603641668619069a02440c2838d04a2067471385531ea24d2204ac08700da00340208029005a020c06c86131c52025c04a894d14a1025e09b89110512281a04ac239129a291c0618a3c810f01b40068335008101b601480830c2a185c166806380ce023c9064041808200bc01480d900c6184c30b89b312e623ac09189b080c700bc0cf4041805a01040318615017d018e014802d0082023c0534041805a00a404180d90c26185c006804111ce25c44c9808713210106006804113ce052c4ee4041a116033a01bc97f132a422c4f7402f805a059c002402d8052020c0cd8041005e0ea430c80bd02b200b2017c03700c604fc02080290336020c1c0861920ee0bfc1d980410052066c60986a3010600bc35b8b05057e158408a4063810600a40cd804125220ecc01b8e2d0702003403680630706) (q (ReplayFast.packedGroup 6 0x189c02089d9137615cc1e6807b0f1a261a020c9e5008227b427085290006206c4fa4041800627d40f180408087153c000404191f6010402192df13b1010647d8db70002149c3c680411335010e000878d13361514020c965106100ee000803b1726184c5d7878d0c1a27b45558bb509c6013c24b403b8002184c5d780790ab627b201bc03b0086010401b801700f208d4702898d0002184c1b78a90806f00140008043153200dc4ec404181b201044ec8001008603640208a99006f184c5ab80368083005c11a880b0002010c30980411521010e000803b008600144ec83990c2e03b403c40438002010c1cc8078808700ec004804b0b3e00043098581057600da01dc03b03f20002020c017046a202c1b8403b8576273200bc0010696000400b8041032602f4293803b008601849878078808700ec00086130002005c30b81e100ba020c00b80050082274c4ec89d100860c644bb405d800202f4293805c8077000400b80410c2e078405e852711e227347d380250006277200bc0010c26000401d86170106078405e85270082005c035806700de101482384231d9e1bbc7018063009e25747d38b7680df000400b80830c2e02f40b7805680cf00040c98041121208141108067241d015e02b8ecc80cf010407040178002020c0208617000a07841158e1723ea246c0468d3903f6005c0318067008632e201dc0010c2e020c0f08041079201bc039822b1c2e47d41bd808d05da34e47108d2f19b63cf401d8077002101ce000821d0c2e01bc020841d1d9901be0aa800080af1014684805700ea4174769406b81060a3a033c1ef008202d403c4063808203ba030c1ef03c20104479405d9ff2431c01288f4800f001c00040579d9e3b340488d0880ab1a3c348826480a3009427f4049883a08dc7b64045887600e2021c2df00fd01061048000807b10f401c4031a08e4e247ae80751ec500be6968f65010201b47af90471eb900ae5e58000804f0004306843e803720c44c94013932a27e440589b48013185c00040038c260006000805d00110006001801302a60024002824500020a6401380ec802700240008005004e004c11d8231009602e2009c027002600ac3ab8405005e006c01390b7012d00be0e880ed04d100ae00d80090c4a004c09083110422182405d82cd0026010c4e780890279009e30a80088037030c004c01b005600140018009002602fc02a401b8026129c015400b9a6e3dbc0488f768007000c009800b0055000e3048003000a00c416683c900260004013801b208a185484e843d0082256c017803d0a1205ac0b480110072014432b864b014201cc03b82c0807b0014018801b2502009c30a862500ae46f444a9045087a00f402281d71fae4ba2022c5dd00c900f600280310002004c01386150082189401e91d30c02481c457402f84e6091c13a82c5016d006e0098031004e15cc009862500d6185400d80bb139d009e00280130062189400082cd005e185402280bb087a15cc273875723e601ac202841b0baa025c013806f02e60d143538a2f0092370c06e809d009e120c58181d0804f004c2b984e7015e0b3403388af0dda018401380631c5e21da013cd9d1baa0b0c10c802680cf2ce494e808500a2018c6ea80871bb1018e0d5804f1d9e3dd410c80d080a3335c0288d3080c33de46ee8051809e06aa022c013006217743ab403d8ae601aa018c2cd0026002c031402784d216040e84013807a00c4062802700260d14054800301d60c2a018c013004e01141a2801300060144018920f01ae09da028c03d0026000c06040458026000c01382d9068a0b444a680a4804f00f401380130006011410c809f01b609a2022c0510026000c01380050622011416c80a7129a2e5c1ba82d105ea22dc02186a501c9014601e8005018a426c0334045a136032201ec1ef0025009e00981ef048e001413982751a964bfa009c02700a20184009804505f2001484d808f044e00f4136408fa1360be4002808f1ff214a417d803d0461023e11d803d03a10186028800500c2031c033c06704050186009802700a20114002814701ee48fc0ea80e90525004e028801300c200140048067847e03f40db4061804e0014004862705f201841bf830b05c60b2402e809a80c3004c0788026802700140048227055e004a028c027000a0144113806104da002407940618002019c02287ba80a30004033800500a220641398027215601460008067008a014400080c700ce010c2dd80e70ba101460228005247e174c0ee821f0012051a013c05105360184033802721350186028829b033e4a0c02e826080a3001411a80450012054c270805100021f6c14c405184c21eec0334045808a01841308051046901860228061018e0a6c941819e80c3011413d82350486054c90782990002023c1884045800a028c06380450406089c1c580ab00c209b2055c0050156089a030c8c70269011602280518822017403340458146031c022805103c60182028c0c700020142022c0050b320314075830b2136011407ec93f053d03ae017808e814703ac07e810301fe036c00280a302be24fc0ea4103823203f207fc29304d20c040c381e918fa019a07ec0eb04da03de85b813481d7001400480eb044e03ce855820281d7001400480eb01e20324907829e81e3429c002862701e1) (ReplayFast.packedGroup 6 0x1c03080150096029417f80f5067e0cf401c8ff51e71003600180070096018400580a523ea246c939843d011600e40ac800b014a195c107822b052e040400680ab00be088c00783390182085c0598016801f093493780b301750036005875324be1762005c083000e018400a8013001a001400180190082006c0108027001608dc7668909026e02dc70280288017001443c808d017e003c0054027800601240034021800609ec31384a7083a08dc697818b0e0e024c6e9401b8026000c00d40198026000c00c801b803e08aa00cc003000e01240068013002a000c00d88330cae001c0538039003202bc00fc575017100668b392011b9a006200dc251049e037c71780332296011200ac16f000d004e003804b0006003400a801f1062006c01b80e300260014559401381c6004c49f8a9c8037001c293803700a2006a00fc015010600340038527003e008401b812711e223d40128ff8804300440038527000a008401b8027024e243c4868919009e1a442914027824e244a010c23904ca076c1248581201e027200fc00d0176094200ac061000d004e4188aa4801f00c4696400d8086001a005c0d51a59001e004800d003e0054007865701064e2401f80b50042009c0278003000e08ac005841d229601b4127874d0025009e00a800f0cae01bc3398083271200fc00180070456002c964802d131e25e484589dc80430054007865700de19cc0419389007e3ddc01d80210006001c115802d00ce3b3a010c00f01064e247bc8f7700de19cc01f851b1cb616c40e3401f8b5a003e0418009001a00f4004801500b2009c007803f003e01540018137016e0e4401086d0804f441c9409045237a01340328034801f3b5404a800f1d9e411c76640218afa2f0a00ac03f0012020c00a8007007a009c01080fb279a0254007802e804f000c02d80b5004e003202dd107009a01941174027800e189c32c8bc30986368488482a2802b020c01380b500b200f49c4800b0006195c313864b00de00344a8867309aa065c20e914b002a0fd404688330185009e013803f015a4d8c00180090106189c1d183971b422bb432486e70015009e01f8027057900ee6d0800b018a0202005c05b0015007e004803b003e01bc05180208077007c01d8657007900ee041801f001e025402c80fb279a00be0428ce71ed1007e00f8027814601ba00fc003016a007c0208bbf050e2f2200fc0b5008200bc01d80df019602d402080030012009c03780a5049e37cc8a5801f010a016c0f8403b8076094401fc0a500dd00ee05a8041005f004411c802f00e202d402080030012001c03780a515462acc031804f043a070450786270cb217cc3c38ece805f00bc004864b00b200f2017c0b5008220cc017800300120b9a017c011014201f42f392b8801b00bc0068007007a00fc04a800f00de029405a8f69004e02f401d403f904200be00680b50006020c03780590ce600f49c4805b0056474c8a593670ae621d430093210acd00b601f80b5106649bc01682bd013200bc5028391148900360418009004201a432585f3007a3ddc02c800d10423dba010c0090cae00f402c80fb279a02147b78021001a387a034c009010e016401e93890016194403780a500ea02d45178e2f0056474c0348573086602243cc8994810f00240018007007a1964313820f1daa07f44844075a63e37cc0f8405980b2021c02980d31eed016603a800f00b234ba03acf6f00ea34da03cc1c503fa01e201dc0951ed2130425f8f711e52166c01d4087812a021c69b4081a59200f2036c5731a31016e02d8d3100da3da202dc05b010234ba04ec097024e0272062c059012a34c2032c033019a3fac001810101f2452c03240c3817e00ba056c0831c31005e00b8a9a8027005c0094001815a0002060c0171bb502fe00b8986816302c400040bd802e2b8205dc017143d02e68fc8000816f005c36140b59fb60002057c017267102ae3fe800081530d2400040a78d660002052c69f0001028e34e8000813f005c591409d802e249204dc0171365025e00b8234811f005c491408d802e0efa044c017078901fe00b89b680f7005c5904077802e29d2039c017136901be35c800080d7005c50d4063802e29f2030c55100010126025841c807f005c0a9403d8002185c01e806f1ee900f600b800100c23f8c0248011007a152c03580df019a126c25f91071f0234d43a78f6d007e018c0d88f432166249a031c0610376018a037c001007a01ac06691071a6a0844030854b0852024406782cb23e901ae0008613000200f4030854b23ea246c7f5816f0071018e0ac8e5c8093000401e860d041e2cda01ec0010c26000476980610a9e00f4484804900c6019e4ee821f12f1018e030852720423e042c0805d800a0102024c001002e3b4c01e80491a6a01842a7890906a6081412d80111e860b1c179800516720174095404982de018201eced300c200f47a1804902de34d2024c25b009100f600080610c1a0ba40b7800100c2152c02483530022093401988a30079012600080610a960122030c0010c1a3dfc031806700c234d2033c063004e10f4066938280c73dd47bf80811a6a016c4108f6c80c301b48238f6c80bb16047c0404b8a960002020c001009623ec02088d113b1012e000804113b2152c4b2804b1b062612025c0170002))) (q (ReplayFast.packedGroup 4 0x86400a8003219e01da00bc28912210046003801100ba005400180051a05004600a868f0016005c001800700221b3a00bc0030036005c0058015000e4e04503909b05ba29a4820837907060c2c17a836b04c60a1200cc0030031006e0018015002e00660038076802f002c00a92ab00062534035401580021abc01b401380164aaa008c09b0722264a000c04b000247ca006c083001a0044005880b00f50046006800b0022202c039401196ae0036005800d001f020c556400d8016020c15d89948017000c316800b000e265c15d8aae8017202c0058b570c5a01fa005c62d1016000c04f400182c60002003c0a90003001400380430106000c0058101000e018400584dd000e018400a800b0cae192c82e800d0096149c258802b00ae003c41981ad24de007400880131a6234cc000861b1cf61d9490e40138122096c79f40119a5e096c79e400f800e018400a800d0096002c0158057096a126c32b864b20ba08dc02081511a5e3dc479e8f691ee618cc011804f0b0a276a005c00b000e018400a800d0096029401e800f0026014c2f980f522ce015c08b83310022000c00b825700f234ba00bc0070096018411b8f290081004e0038061002a00e4025802a801f001c03080150096003c009843f005600e2009c00b01be0304058400f8016) (q (ReplayFast.packedGroup 3 0x360038011001a005c955800e802f001c0068011004a13f4003800b25562652000c001152500560008b76802700044e9400f8016003a008c0110016020c15d80728023002c041807a8017004400f80030002004c0058097002a419404740138016005400c400b8006001c0058015002e2444009800512c5005e00f80108017000401b8127002a000c002800b000e20c4559400b80161a3c0018011002a4aac367800707da2a7400092ab000600dc49f811f1549004600080150022005c01b800311ea049c0038046802f00540018005002e295c0358013000e281a00bc0150022000c10c80070036253400b401b800e) (ReplayFast.packedGroup 1 0x480030106002c0028015000e004c5ab8000800b00140058007001a2efc55c8b5700b9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35519 : (runProg 6 (evenMask 217) (s35519,get4 s35519 0) p35519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h54 h61 h64 h76 h80 h84 h90 h102 h107 h109 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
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
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4239 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z5210,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z6078,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z7084,Z2656,Z2656⟩⟩,⟨⟨(R u76 Z178 76),Z4508,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1082,(R Z5445 u107 107),Z1082,Z1082⟩,⟨Z1866,(R Z6494 u28 28),Z1866,Z1866⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7314,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4931,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1276 121),Z5597,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,Z6761,Z2164,Z2164⟩,⟨Z3357,(R Z7592 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z5069 u84 84) u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1547 u90 90),Z5781,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2407,Z6905,Z2407,Z2407⟩,⟨Z3825,(R Z7760 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4364,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z884 26),(R Z5249 u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1761 u102 102),Z6154,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7129 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z268,(R Z4594 u107 107),Z268,Z268⟩,⟨Z1121,(R Z5479 u107 107),Z1121,Z1121⟩,⟨(R u7 Z1986 7),(R Z6566 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3055 121),Z7370,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z440,Z4984,Z440,Z440⟩,⟨Z1369,Z5638,Z1369,Z1369⟩,⟨Z2209,Z6823,Z2209,Z2209⟩,⟨Z3427,Z7629,Z3427,Z3427⟩⟩,⟨⟨Z686,(R Z5108 u84 84),Z686,Z686⟩,⟨Z1580,(R Z5810 u107 107),Z1580,Z1580⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6952,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z4084,Z7804,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4404,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R (R Z5281 u107 107) u117 117),Z940,Z940⟩,⟨(R Z1817 u107 107),Z6266,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2859 120),Z7204,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4671,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5511,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6674,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3207 126),Z7514,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z5017 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1392,(R Z5675 u107 107),Z1392,Z1392⟩,⟨(R Z2266 u12 12),Z6851,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3519,(R Z7691 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5131 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1602,(R Z5858 u117 117),Z1602,Z1602⟩,⟨(R u57 Z2525 57),Z6974,(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4463,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z5312,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨Z1848,Z6402,Z1848,Z1848⟩,⟨(R u57 Z2945 57),(R Z7254 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4720 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,(R Z5558 u107 107),Z1203,Z1203⟩,⟨(R u57 Z2086 57),Z6737,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7542,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5045,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1481,(R Z5754 u107 107),Z1481,Z1481⟩,⟨(R u109 Z2334 109),Z6884,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3661,(R Z7735 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u80 Z1644 80),Z6002,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2613,Z7001,Z2613,Z2613⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4315,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5217,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1718 38),Z6098,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7091,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4555 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5450 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1920 u102 102) u117 117),Z6510,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z3020 57),Z7326,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4936,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u90 90),Z5612,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2177,(R Z6796 u28 28),Z2177,Z2177⟩,⟨Z3378,Z7597,Z3378,Z3378⟩⟩,⟨⟨Z646,(R Z5089 u84 84),Z646,Z646⟩,⟨Z1556,Z5788,Z1556,Z1556⟩,⟨(R Z2427 u45 45),Z6916,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨(R Z3903 u84 84),(R Z7767 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4371,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5254 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,⟨(R u126 Z2816 126),Z7146,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4608 u107 107) u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1126,Z5492,Z1126,Z1126⟩,⟨(R u7 Z1993 7),Z6602,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z7491 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u26 Z460 26),Z4989,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1375,Z5645,Z1375,Z1375⟩,⟨Z2243,Z6835,Z2243,Z2243⟩,⟨Z3443,Z7639,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z693 80),(R Z5114 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1586,Z5838,Z1586,Z1586⟩,⟨Z2485,Z6956,Z2485,Z2485⟩,⟨Z4095,Z7823,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4416,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z956,Z5293,Z956,Z956⟩,⟨Z1822,Z6350,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7216,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4685,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5519,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u38 Z2032 38),Z6698,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3211,Z7518,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z520 76),(R Z5023 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u76 Z1430 76),Z5687,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2283 76),Z6856,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3545,Z7697,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z745 71),(R Z5136 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,(R Z5865 u117 117),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z6982 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4476,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z5425,Z1046,Z1046⟩,⟨(R u116 Z1852 116),Z6418,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z2949 121),Z7266,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4907 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1212 120),Z5572,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2117 121),Z6743,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z7557,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z587 76),Z5050,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1490,(R Z5759 u107 107),Z1490,Z1490⟩,⟨(R (R u109 Z2344 109) u125 125),Z6889,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3689,(R Z7741 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u80 Z800 80),(R Z5173 u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1659,Z6018,Z1659,Z1659⟩,⟨(R (R Z2634 u52 52) u179 179),Z7009,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4332,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,Z5225,Z864,Z864⟩,⟨(R u38 Z1729 38),Z6118,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u116 Z2700 116),Z7099,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4570,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,Z5467,Z1107,Z1107⟩,⟨(R u38 Z1937 38),Z6530,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3030 57),Z7335,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4960,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R Z5618 u107 107),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2186,Z6803,Z2186,Z2186⟩,⟨Z3386,Z7607,Z3386,Z3386⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5095 u84 84),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1560,(R Z5800 u107 107),Z1560,Z1560⟩,⟨Z2437,Z6925,Z2437,Z2437⟩,⟨(R Z4050 u84 84),Z7775,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),Z5271,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1787,Z6210,Z1787,Z1787⟩,⟨Z2842,Z7154,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z302 7),(R Z4619 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),Z5497,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z6626,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7497,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z479 76),Z4995,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1381,(R Z5663 u107 107),Z1381,Z1381⟩,⟨Z2248,(R Z6841 u28 28),Z2248,Z2248⟩,⟨Z3489,(R Z7651 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z705,(R Z5120 u84 84),Z705,Z705⟩,⟨Z1591,(R Z5843 u117 117),Z1591,Z1591⟩,⟨(R u80 Z2495 80),(R Z6961 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z4114,Z7829,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4429,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),Z5298,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1829,Z6366,Z1829,Z1829⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7224,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4695 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5530,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u56 56),Z6718,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7525 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z574 76),(R Z5028 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1461,Z5693,Z1461,Z1461⟩,⟨(R u76 Z2288 76),Z6865,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3611,Z7708,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R Z5151 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z5958,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6992 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z141,Z4488,Z141,Z141⟩,⟨Z1070,Z5433,Z1070,Z1070⟩,⟨(R u116 Z1856 116),Z6434,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2955 121),Z7275,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4912 u84 84) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1228 120),Z5580,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2136,Z6750,Z2136,Z2136⟩,⟨Z3324,(R Z7578 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z5058 u84 84),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R Z1498 u125 125),(R Z5770 u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6893,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3729,(R Z7745 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5179 u84 84) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1689 65),Z6038,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2643 116),Z7021,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4346,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z875 26),(R Z5238 u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1752,Z6138,Z1752,Z1752⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7103,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z247,Z4584,Z247,Z247⟩,⟨Z1114,Z5472,Z1114,Z1114⟩,⟨(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),(R Z6546 u28 28),(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3034 57),(R Z7355 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4965,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1361,(R Z5624 u107 107),Z1361,Z1361⟩,⟨Z2194,Z6814,Z2194,Z2194⟩,⟨Z3413,Z7615,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z680 80),(R Z5100 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1565,(R Z5805 u107 107),Z1565,Z1565⟩,⟨Z2454,Z6947,Z2454,Z2454⟩,⟨Z4074,Z7791,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4394,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z5276,Z926,Z926⟩,⟨(R Z1813 u107 107),Z6230,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2850 u56 56),Z7167,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4660 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),Z5502,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6650,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u128 128),Z7506,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z493,(R Z5012 u107 107),Z493,Z493⟩,⟨Z1388,(R Z5668 u117 117),Z1388,Z1388⟩,⟨Z2256,(R Z6845 u28 28),Z2256,Z2256⟩,⟨Z3503,Z7684,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R Z5125 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1597,(R Z5849 u117 117),Z1597,Z1597⟩,⟨(R u57 Z2509 57),Z6968,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4443,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,Z5305,Z976,Z976⟩,⟨(R (R Z1839 u52 52) u164 164),Z6382,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7248 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4706,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1177,Z5550,Z1177,Z1177⟩,⟨(R u120 Z2075 120),Z6722,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3256,(R Z7530 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5040,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5700,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u109 Z2325 109),Z6875,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3645,Z7724,Z3645,Z3645⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5156 u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1637,Z5978,Z1637,Z1637⟩,⟨(R u116 Z2598 116),(R Z6996 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4496,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1075 u117 117),(R Z5439 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u116 Z1860 116),(R Z6454 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2962 121),Z7291,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4919 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5589 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6756,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3351,(R Z7588 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z620,(R (R Z5064 u84 84) u107 107),Z620,Z620⟩,⟨(R u126 Z1536 126),(R Z5775 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2390 126),Z6897,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3818,(R Z7751 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R u1 Z817 1),(R Z5186 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z6058,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2648 116),Z7046,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4247,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z5212,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,Z6082,Z1706,Z1706⟩,⟨Z2658,(R Z7085 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u76 Z182 76),Z4510,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1088,Z5447,Z1088,Z1088⟩,⟨Z1871,Z6498,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7320,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4932,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R Z5608 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2167,Z6767,Z2167,Z2167⟩,⟨Z3359,(R Z7593 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u109 Z635 109),(R Z5071 u84 84),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1553,Z5782,Z1553,Z1553⟩,⟨Z2408,Z6909,Z2408,Z2408⟩,⟨Z3854,(R Z7762 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4366,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z887,Z5251,Z887,Z887⟩,⟨Z1762,Z6170,Z1762,Z1762⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7130 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z287,(R Z4596 u107 107),Z287,Z287⟩,⟨Z1123,(R Z5480 u107 107),Z1123,Z1123⟩,⟨(R u7 Z1987 7),Z6578,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3057 121),Z7379,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u26 Z446 26),Z4985,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1372,(R Z5639 u117 117),Z1372,Z1372⟩,⟨(R Z2210 u171 171),(R Z6829 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3428,(R Z7633 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z687,(R Z5109 u84 84),Z687,Z687⟩,⟨Z1581,(R (R Z5812 u107 107) u117 117),Z1581,Z1581⟩,⟨(R (R (R Z2479 u16 16) u64 64) u176 176),Z6953,(R (R (R Z2479 u16 16) u64 64) u176 176),(R (R (R Z2479 u16 16) u64 64) u176 176)⟩,⟨(R Z4086 u107 107),Z7808,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4407 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,(R Z5283 u107 107),Z941,Z941⟩,⟨Z1818,Z6270,Z1818,Z1818⟩,⟨(R u120 Z2860 120),(R Z7205 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4674,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5512 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z6678,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3208 126),Z7515,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z517 u12 12),Z5019,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1393,(R (R Z5676 u107 107) u117 117),Z1393,Z1393⟩,⟨(R Z2267 u12 12),Z6852,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3522,(R Z7692 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5132 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1603,(R Z5859 u117 117),Z1603,Z1603⟩,⟨(R u121 Z2541 121),Z6975,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4466,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z5419,Z1023,Z1023⟩,⟨Z1849,Z6406,Z1849,Z1849⟩,⟨(R u57 Z2946 57),Z7258,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,Z4730,Z334,Z334⟩,⟨(R Z1205 u56 56),Z5566,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2091 57),(R Z6738 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7547,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z5046,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1484,(R Z5755 u107 107),Z1484,Z1484⟩,⟨(R u109 Z2336 109),Z6885,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3663,(R Z7736 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5163 u84 84) u107 107),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u80 Z1646 80),Z6006,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2629,Z7002,Z2629,Z2629⟩,(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4316,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z5218 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1723 38),Z6102,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z2694 116),Z7094,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4556 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5452,Z1103,Z1103⟩,⟨(R u38 Z1925 38),Z6514,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z3021 57),Z7332,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4956,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z5613 u117 117),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2180,Z6799,Z2180,Z2180⟩,⟨Z3382,Z7600,Z3382,Z3382⟩⟩,⟨⟨Z652,(R Z5090 u84 84),Z652,Z652⟩,⟨Z1557,(R Z5796 u107 107),Z1557,Z1557⟩,⟨(R u109 Z2429 109),Z6918,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3915,Z7769,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4374,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5256,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1773,(R Z6194 u28 28),Z1773,Z1773⟩,⟨Z2825,Z7147,Z2825,Z2825⟩⟩,⟨⟨(R Z296 u102 102),(R Z4614 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1127,Z5493,Z1127,Z1127⟩,⟨(R u7 Z1995 7),Z6606,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7493,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z462 u12 12),Z4990,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1376,Z5646,Z1376,Z1376⟩,⟨Z2244,Z6836,Z2244,Z2244⟩,⟨Z3445,(R Z7644 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z695,(R Z5115 u84 84),Z695,Z695⟩,⟨Z1588,(R Z5839 u117 117),Z1588,Z1588⟩,⟨(R u80 Z2487 80),Z6958,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z4096,Z7824,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4419,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R Z5294 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,Z6354,Z1823,Z1823⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7217 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4686,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z5525,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,Z6706,Z2035,Z2035⟩,⟨Z3231,(R Z7522 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z522 76),(R Z5024 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1439 76),Z5688,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2284 76),Z6858,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3546,Z7698,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z746 71),(R Z5137 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5868,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2556 u117 117),Z6985,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1050,Z5426,Z1050,Z1050⟩,⟨Z1853,Z6422,Z1853,Z1853⟩,⟨(R u121 Z2951 121),Z7267,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4908 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1217 120),Z5575,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2119 121),Z6744,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z7561,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z588 76),(R Z5052 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1495 u125 125),(R Z5760 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6890,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3691,(R Z7742 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5176 u84 84),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u1 Z1663 1),Z6026,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7012,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4334 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z866 26),Z5229,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1740,Z6122,Z1740,Z1740⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7100,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4576 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z5468,Z1108,Z1108⟩,⟨(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),(R Z6534 u28 28),(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3031 57),Z7336,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4961,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5619 u107 107),Z1341,Z1341⟩,⟨Z2187,(R Z6808 u28 28),Z2187,Z2187⟩,⟨Z3388,Z7608,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5096 u84 84),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1562,(R Z5801 u107 107),Z1562,Z1562⟩,⟨(R u109 Z2441 109),Z6926,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨(R Z4052 u84 84),Z7777,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4386 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5272,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1788,Z6214,Z1788,Z1788⟩,⟨Z2843,Z7155,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z304 7),Z4650,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z5498,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z6634,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z3105 116),Z7501,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z481 76),Z4996,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1384,Z5665,Z1384,Z1384⟩,⟨Z2250,(R Z6842 u28 28),Z2250,Z2250⟩,⟨Z3498,Z7656,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),(R Z5121 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1592,Z5845,Z1592,Z1592⟩,⟨(R u80 Z2498 80),Z6962,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z4115,Z7843,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4434 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R Z5299 u117 117),Z969,Z969⟩,⟨Z1831,Z6370,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7228 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4701,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),Z5531,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2062 120),Z6719,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7526 u28 28),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z575 76),Z5036,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5694 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2289 u107 107),Z6866,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3613,Z7714,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5152 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z5962,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6993 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4165 u84 84)⟩⟩,⟨⟨⟨Z157,Z4490,Z157,Z157⟩,⟨(R Z1072 u117 117),(R Z5434 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1857,Z6438,Z1857,Z1857⟩,⟨(R u121 Z2956 121),Z7278,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4914 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1229 u84 84),(R Z5582 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2140,Z6751,Z2140,Z2140⟩,⟨Z3325,Z7580,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z592 76),(R Z5060 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1499 u125 125),Z5772,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6894,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3753,(R Z7747 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u80 Z808 80),(R Z5181 u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u65 Z1692 65),Z6046,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2645 116),Z7027,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4356 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z877,Z5241,Z877,Z877⟩,⟨Z1758,Z6142,Z1758,Z1758⟩,⟨Z2735,Z7107,Z2735,Z2735⟩⟩,⟨⟨Z261,Z4586,Z261,Z261⟩,⟨Z1116,(R Z5474 u107 107),Z1116,Z1116⟩,⟨Z1977,(R Z6550 u28 28),Z1977,Z1977⟩,⟨(R u121 Z3045 121),(R Z7356 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4975 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5632,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2196,Z6815,Z2196,Z2196⟩,⟨Z3422,Z7623,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z681 80),(R Z5101 u84 84),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1566,(R Z5806 u107 107),Z1566,Z1566⟩,⟨Z2459,Z6948,Z2459,Z2459⟩,⟨Z4075,Z7798,Z4075,Z4075⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4399,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z932,(R Z5278 u107 107),Z932,Z932⟩,⟨Z1814,Z6238,Z1814,Z1814⟩,⟨(R u120 Z2856 120),Z7176,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4666,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),(R Z5504 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z6654,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3204 126),Z7508,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z509,Z5014,Z509,Z509⟩,⟨Z1389,Z5670,Z1389,Z1389⟩,⟨Z2259,(R Z6847 u28 28),Z2259,Z2259⟩,⟨Z3505,(R Z7688 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),(R Z5126 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1598,Z5852,Z1598,Z1598⟩,⟨(R u57 Z2512 57),Z6970,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4450,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,Z5306,Z982,Z982⟩,⟨Z1845,Z6386,Z1845,Z1845⟩,⟨(R u57 Z2939 57),(R Z7250 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4713 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5552 u107 107),Z1182,Z1182⟩,⟨(R u120 Z2076 120),Z6731,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3257,Z7531,Z3257,Z3257⟩⟩,⟨⟨(R u76 Z580 76),Z5041,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1475,Z5701,Z1475,Z1475⟩,⟨(R u109 Z2326 109),Z6877,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3647,Z7727,Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5158 u84 84) u107 107),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u80 Z1638 80),Z5986,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 Z2599 116),(R Z6997 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4498 u117 117),Z164,Z164⟩,⟨Z1076,Z5441,Z1076,Z1076⟩,⟨(R u116 Z1861 116),Z6462,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2963 121),Z7308,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4920 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5591,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6757,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R Z7589 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z621 u45 45),(R Z5066 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u126 Z1541 126),Z5777,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2393 126),Z6898,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3821,(R Z7753 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5188 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),(R Z6062 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2649 116),Z7049,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4229⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4248,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5213 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6086,Z1712,Z1712⟩,⟨Z2659,Z7088,Z2659,Z2659⟩⟩,⟨⟨(R Z190 u84 84),Z4511,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5448,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1897 u45 45),Z6502,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3018,(R Z7322 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z387,(R Z4933 u117 117),Z387,Z387⟩,⟨(R u121 Z1279 121),Z5610,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,Z6794,Z2171,Z2171⟩,⟨Z3373,(R Z7594 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u109 Z641 109),(R Z5072 u84 84),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1554,(R Z5784 u117 117),Z1554,Z1554⟩,⟨Z2411,Z6911,Z2411,Z2411⟩,⟨Z3866,(R Z7763 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4367,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z5252,Z897,Z897⟩,⟨(R Z1763 u102 102),Z6178,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7132 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z290,(R Z4598 u107 107),Z290,Z290⟩,⟨Z1124,Z5488,Z1124,Z1124⟩,⟨(R u7 Z1990 7),Z6586,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),Z7388,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u26 Z450 26),Z4986,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1373,Z5641,Z1373,Z1373⟩,⟨(R Z2213 u171 171),Z6832,(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3430,Z7636,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5111 u84 84) u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1582,(R (R Z5813 u107 107) u117 117),Z1582,Z1582⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6954,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,⟨(R Z4087 u107 107),Z7812,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4414,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z942,(R Z5284 u107 107),Z942,Z942⟩,⟨Z1819,Z6274,Z1819,Z1819⟩,⟨Z2869,Z7211,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z318 71),Z4675,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),Z5515,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2024,Z6686,Z2024,Z2024⟩,⟨(R u126 Z3209 126),Z7516,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z518 u12 12),Z5020,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5678 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2280,Z6853,Z2280,Z2280⟩,⟨Z3524,(R Z7693 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5133 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1604,Z5862,Z1604,Z1604⟩,⟨(R u121 Z2542 121),Z6976,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4467,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z5421,Z1032,Z1032⟩,⟨(R u116 Z1850 116),(R Z6410 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2947 57),Z7262,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4904 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u56 56),Z5567,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2093 57),Z6740,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3317,Z7548,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5047 u117 117),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1485,(R Z5756 u107 107),Z1485,Z1485⟩,⟨(R u109 Z2339 109),Z6887,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3668,(R Z7737 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z5164 u84 84) u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u80 Z1649 80),Z6010,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2630,Z7003,Z2630,Z2630⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4319,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5220,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1724 38),Z6106,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7096,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4562,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,Z5453,Z1104,Z1104⟩,⟨(R u38 Z1928 38),Z6518,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3022 57),(R Z7333 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4957 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z5615,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2183,Z6800,Z2183,Z2183⟩,⟨Z3384,Z7602,Z3384,Z3384⟩⟩,⟨⟨Z657,(R Z5092 u84 84),Z657,Z657⟩,⟨Z1558,(R Z5797 u107 107),Z1558,Z1558⟩,⟨(R u109 Z2430 109),Z6919,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3918,Z7771,Z3918,Z3918⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4382,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R Z5268 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1779,Z6202,Z1779,Z1779⟩,⟨Z2836,Z7149,Z2836,Z2836⟩⟩,⟨⟨(R Z297 u102 102),(R Z4616 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1128,Z5494,Z1128,Z1128⟩,⟨(R u7 Z1996 7),Z6610,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7494,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z467 76),Z4992,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1378,(R Z5648 u117 117),Z1378,Z1378⟩,⟨Z2245,(R Z6839 u28 28),Z2245,Z2245⟩,⟨Z3446,(R Z7646 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z696,(R Z5117 u84 84),Z696,Z696⟩,⟨Z1589,Z5841,Z1589,Z1589⟩,⟨(R u80 Z2489 80),Z6959,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z4103,Z7826,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4422,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),Z5296,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,Z6358,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7222,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4687,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5526,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u38 Z2041 38),Z6713,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7523 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5025 u107 107) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5689 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u76 Z2286 76),Z6859,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3547,Z7702,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5148 u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5871 u117 117),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6986,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4480 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,Z5429,Z1051,Z1051⟩,⟨(R u116 Z1854 116),Z6426,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2952 121),Z7268,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4909 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1223 120),Z5576,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6745,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3322,Z7563,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5053 u117 117),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R Z1496 u125 125),Z5768,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6891 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3696,(R Z7743 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5177 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u1 Z1666 1),Z6030,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2637 u52 52) u179 179),Z7018,(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4336 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z869 26),Z5233,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1741,(R Z6130 u28 28),Z1741,Z1741⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7101,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4582,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,(R Z5469 u117 117),Z1112,Z1112⟩,⟨(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166),(R Z6538 u28 28),(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3032 57),Z7337,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4962 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R (R Z5621 u107 107) u117 117),Z1355,Z1355⟩,⟨Z2188,Z6811,Z2188,Z2188⟩,⟨Z3390,Z7613,Z3390,Z3390⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5097 u84 84),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1563,(R Z5802 u107 107),Z1563,Z1563⟩,⟨(R u109 Z2443 109),Z6931,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z4064,Z7778,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4387 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R Z5273 u117 117),Z917,Z917⟩,⟨Z1790,Z6218,Z1790,Z1790⟩,⟨(R Z2848 u56 56),Z7158,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),Z4654,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5499 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z6638,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z3106 116),(R Z7502 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z484,Z4997,Z484,Z484⟩,⟨Z1385,Z5666,Z1385,Z1385⟩,⟨Z2253,(R Z6843 u28 28),Z2253,Z2253⟩,⟨Z3500,Z7657,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),(R Z5122 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1594,Z5846,Z1594,Z1594⟩,⟨(R Z2501 u128 128),Z6964,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z4116,Z7845,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4435 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,Z5301,Z971,Z971⟩,⟨Z1833,Z6374,Z1833,Z1833⟩,⟨(R u120 Z2920 120),Z7244,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4702,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R Z5547 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2064 120),Z6720,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3254,(R Z7527 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5037,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5696,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u109 Z2322 109),Z6868,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3642,Z7715,Z3642,Z3642⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5153 u84 84) u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1634,Z5966,Z1634,Z1634⟩,⟨(R u116 Z2589 116),(R Z6994 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨Z160,Z4492,Z160,Z160⟩,⟨(R Z1073 u117 117),Z5437,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u116 Z1858 116),Z6446,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2957 121),Z7283,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4915 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z5586,Z1235,Z1235⟩,⟨Z2145,Z6753,Z2145,Z2145⟩,⟨Z3326,Z7581,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z596 76),(R Z5061 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1530 126),Z5773,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6895,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3756,(R Z7749 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z811,(R Z5182 u84 84),Z811,Z811⟩,⟨(R u65 Z1694 65),Z6050,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2646 116),Z7035,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4362,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z879 26),Z5245,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1759 u102 102),Z6146,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7121,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u38 Z265 38),Z4587,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1118,(R Z5475 u107 107),Z1118,Z1118⟩,⟨(R u7 Z1981 7),(R Z6554 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R Z7357 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4977,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5634 u117 117),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2198,Z6818,Z2198,Z2198⟩,⟨Z3424,Z7624,Z3424,Z3424⟩⟩,⟨⟨Z683,(R Z5102 u84 84),Z683,Z683⟩,⟨Z1572,(R (R Z5807 u107 107) u117 117),Z1572,Z1572⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6949 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z4076,Z7799,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4400,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z935,(R Z5279 u107 107),Z935,Z935⟩,⟨(R Z1815 u107 107),(R Z6254 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2857 120),Z7202,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4668,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),Z5508,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6658,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3205 126),(R Z7512 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z512,Z5015,Z512,Z512⟩,⟨Z1390,(R Z5673 u107 107),Z1390,Z1390⟩,⟨(R Z2264 u12 12),Z6848,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3506,(R Z7689 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z725 7),(R Z5128 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1600,Z5855,Z1600,Z1600⟩,⟨(R u57 Z2518 57),(R Z6972 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨Z87,(R Z4454 u117 117),Z87,Z87⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R Z5308 u117 117),(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨Z1846,Z6390,Z1846,Z1846⟩,⟨(R u57 Z2940 57),(R Z7252 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4715 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1193,(R Z5553 u107 107),Z1193,Z1193⟩,⟨(R Z2078 u102 102),Z6734,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7539,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z581 76),Z5042,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1476,(R Z5703 u117 117),Z1476,Z1476⟩,⟨(R u109 Z2330 109),Z6878,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3649,(R Z7733 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5159 u84 84) u107 107),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1640 80),(R Z5990 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2602 116),(R Z6998 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4500 u117 117),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1077,Z5442,Z1077,Z1077⟩,⟨(R u116 Z1863 116),Z6478,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7309,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4927,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),Z5592,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6759,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3353,(R Z7590 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z625 u45 45),(R Z5067 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u126 Z1542 126),Z5778,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,Z6900,Z2401,Z2401⟩,⟨Z3823,(R Z7754 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5189 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),Z6070,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z7082,Z2651,Z2651⟩,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4251,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5216,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1714,Z6090,Z1714,Z1714⟩,⟨Z2665,Z7090,Z2665,Z2665⟩⟩,⟨⟨Z194,(R Z4554 u107 107),Z194,Z194⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5449,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u109 Z1908 109),Z6506,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z3019 57),Z7324,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4935,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5611,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2173,Z6795,Z2173,Z2173⟩,⟨Z3375,(R Z7596 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u109 Z644 109),(R Z5088 u84 84),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1555,(R Z5785 u117 117),Z1555,Z1555⟩,⟨(R Z2423 u45 45),Z6912,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3868,(R Z7765 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4368,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,Z5253,Z909,Z909⟩,⟨(R Z1764 u102 102),Z6182,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7145,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z294,(R Z4602 u107 107),Z294,Z294⟩,⟨Z1125,(R Z5490 u117 117),Z1125,Z1125⟩,⟨(R u7 Z1992 7),Z6598,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3069 u107 107),Z7489,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4987 u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1374,Z5642,Z1374,Z1374⟩,⟨Z2242,Z6833,Z2242,Z2242⟩,⟨Z3441,Z7637,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z692 80),(R Z5113 u84 84),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1583,(R Z5816 u107 107),Z1583,Z1583⟩,⟨(R u80 Z2484 80),Z6955,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨(R Z4088 u107 107),Z7814,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4415,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,Z5292,Z943,Z943⟩,⟨Z1820,Z6278,Z1820,Z1820⟩,⟨(R Z2877 u117 117),Z7212,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4679 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z5516,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6690,Z2030,Z2030⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7517,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z519,(R Z5022 u107 107),Z519,Z519⟩,⟨Z1427,(R Z5679 u107 107),Z1427,Z1427⟩,⟨(R u76 Z2281 76),Z6855,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3525,(R Z7696 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5134 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1605,(R Z5864 u117 117),Z1605,Z1605⟩,⟨(R u121 Z2547 121),Z6978,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4474,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5422 u107 107),Z1044,Z1044⟩,⟨Z1851,Z6414,Z1851,Z1851⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7265,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4906 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u56 56),Z5570,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6741,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3318,Z7549,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z586 76),Z5049,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1487,(R (R Z5757 u107 107) u117 117),Z1487,Z1487⟩,⟨(R (R u109 Z2342 109) u125 125),Z6888,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3670,(R Z7740 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u80 Z799 80),(R Z5172 u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1654 u128 128),Z6014,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2632,Z7008,Z2632,Z2632⟩,(R Z4186 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4322,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,Z5221,Z859,Z859⟩,⟨Z1726,Z6114,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7097 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4564,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5464 u107 107),Z1105,Z1105⟩,⟨(R u38 Z1931 38),Z6522,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3029 57),Z7334,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4959,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z5616,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨Z2185,Z6802,Z2185,Z2185⟩,⟨Z3385,Z7605,Z3385,Z3385⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R Z5093 u84 84) u107 107),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1559,(R (R Z5798 u107 107) u117 117),Z1559,Z1559⟩,⟨Z2435,Z6920,Z2435,Z2435⟩,⟨(R Z3939 u107 107),Z7772,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4383,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5270,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1782,Z6206,Z1782,Z1782⟩,⟨Z2840,Z7153,Z2840,Z2840⟩⟩,⟨⟨(R Z298 u102 102),(R Z4618 u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1129,(R Z5495 u117 117),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6614,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7496,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4993 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1379,Z5652,Z1379,Z1379⟩,⟨Z2247,(R Z6840 u28 28),Z2247,Z2247⟩,⟨Z3447,(R Z7649 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z703,(R (R Z5118 u84 84) u107 107),Z703,Z703⟩,⟨Z1590,Z5842,Z1590,Z1590⟩,⟨(R u80 Z2493 80),Z6960,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨(R Z4107 u117 117),Z7827,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4424,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),Z5297,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,(R Z6362 u28 28),Z1827,Z1827⟩,⟨(R u120 Z2914 120),Z7223,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4688,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),Z5527,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u38 Z2045 38),Z6717,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7524 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5027 u107 107),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1447,Z5691,Z1447,Z1447⟩,⟨(R u76 Z2287 76),Z6864,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3550,Z7705,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),(R Z5150 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z5954,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6988,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4486,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,Z5431,Z1054,Z1054⟩,⟨Z1855,Z6430,Z1855,Z1855⟩,⟨(R u121 Z2953 121),Z7274,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4911 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1224 120),Z5579,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6747,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3323,(R Z7568 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5056,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R Z1497 u125 125),Z5769,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6892,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3725,(R Z7744 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5178 u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u1 Z1672 1),Z6034,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2642 116),Z7019,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4342,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z873 26),Z5237,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1746,Z6134,Z1746,Z1746⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7102,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4583,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,Z5471,Z1113,Z1113⟩,⟨(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),(R Z6542 u28 28),(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),Z7338,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4964,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5623 u107 107),Z1358,Z1358⟩,⟨Z2191,Z6813,Z2191,Z2191⟩,⟨Z3412,Z7614,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5098 u84 84) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1564,(R (R Z5803 u107 107) u117 117),Z1564,Z1564⟩,⟨(R Z2452 u107 107),Z6946,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z4067,Z7787,Z4067,Z4067⟩⟩⟩,⟨⟨⟨Z35,(R Z4388 u107 107),Z35,Z35⟩,⟨Z922,Z5275,Z922,Z922⟩,⟨Z1791,Z6222,Z1791,Z1791⟩,⟨(R Z2849 u56 56),Z7163,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4658 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z5501,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z6642,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z3117 116),Z7503,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z491 u90 90),Z5000,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1386,Z5667,Z1386,Z1386⟩,⟨Z2254,(R Z6844 u28 28),Z2254,Z2254⟩,⟨Z3501,Z7682,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5123 u84 84) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1595,(R Z5848 u117 117),Z1595,Z1595⟩,⟨Z2507,Z6965,Z2507,Z2507⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4442,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z973,Z5302,Z973,Z973⟩,⟨Z1836,Z6378,Z1836,Z1836⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7245,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4704,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),Z5549,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2073 120),(R Z6721 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3255,(R Z7528 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z5038 u117 117),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5697,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u109 Z2323 109),Z6874,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3644,Z7723,Z3644,Z3644⟩⟩,⟨⟨(R u80 Z788 80),(R Z5155 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u80 Z1635 80),Z5974,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2590 116),(R Z6995 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4494,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1074 u117 117),Z5438,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1859,Z6450,Z1859,Z1859⟩,⟨(R u121 Z2961 121),Z7287,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4917 u84 84) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5588,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2151,(R Z6754 u28 28),Z2151,Z2151⟩,⟨Z3328,Z7584,Z3328,Z3328⟩⟩,⟨⟨Z599,(R Z5063 u84 84),Z599,Z599⟩,⟨(R u126 Z1535 126),Z5774,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),Z6896,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3757,(R Z7750 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u1 Z814 1),(R Z5185 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z6054,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2647 116),Z7039,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4363,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z882 26),Z5248,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1760 u102 102),Z6150,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7124,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u38 Z267 38),Z4588,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1119,(R Z5476 u107 107),Z1119,Z1119⟩,⟨(R u7 Z1984 7),(R Z6558 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),Z7364,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,Z4978,Z436,Z436⟩,⟨Z1368,Z5636,Z1368,Z1368⟩,⟨Z2207,(R Z6819 u28 28),Z2207,Z2207⟩,⟨Z3425,Z7627,Z3425,Z3425⟩⟩,⟨⟨Z684,(R Z5103 u84 84),Z684,Z684⟩,⟨Z1574,(R Z5809 u107 107),Z1574,Z1574⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6950,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z4083,Z7800,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4403,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z938,(R Z5280 u107 107),Z938,Z938⟩,⟨(R Z1816 u107 107),Z6262,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2858 120),Z7203,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4670,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5509,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z6670,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3206 126),Z7513,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z514 u12 12),Z5016,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1391,(R Z5674 u107 107),Z1391,Z1391⟩,⟨(R Z2265 u12 12),Z6849,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3517,(R Z7690 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5129 u84 84) u107 107),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1601,Z5856,Z1601,Z1601⟩,⟨(R u57 Z2524 57),Z6973,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨Z88,Z4462,Z88,Z88⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R Z5309 u117 117),(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z994 u28 28) u52 52) u148 148)⟩,⟨(R u116 Z1847 116),Z6398,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2941 57),(R Z7253 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4716 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1196,(R Z5557 u107 107),Z1196,Z1196⟩,⟨Z2083,Z6735,Z2083,Z2083⟩,⟨(R (R Z3259 u125 125) u128 128),Z7541,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z582 76),(R Z5043 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1479,Z5707,Z1479,Z1479⟩,⟨(R u109 Z2332 109),Z6880,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3651,(R Z7734 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5160 u84 84) u107 107),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1643,Z5998,Z1643,Z1643⟩,⟨Z2611,(R Z7000 u28 28),Z2611,Z2611⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4506,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1079,Z5444,Z1079,Z1079⟩,⟨(R u116 Z1864 116),Z6490,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7310 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4928 u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1274 121),Z5596,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6760,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3355,(R Z7591 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u109 Z629 109),(R Z5068 u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u126 Z1546 126),(R Z5779 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2406,Z6904,Z2406,Z2406⟩,⟨Z3824,(R Z7759 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z843 65),(R Z5192 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z6074,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z7083,Z2655,Z2655⟩,Z4233⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35519 ok35519)
